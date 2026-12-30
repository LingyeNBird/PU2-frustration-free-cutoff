module

public import PU2.OneDUndecidableLift
public import PU2.OneDUndecidableDecision

@[expose] public section


/-!
# Uncomputable cutoffs and undecidable all-length open frustration-freeness

A fixed scanner suffices for all bounds. For each candidate bound one
successful computation beats it at all four dimensions used below.
This avoids any monotonicity hypothesis on the candidate. The decision
results concern dense integer matrices on the promised PSD domain.
-/
namespace PU2
open scoped ComplexOrder
noncomputable section

namespace Sim
open Register

/-- The same first halting time dominates the four proposed dimension
bounds. They correspond to the direct, seam, complete open and complete
periodic constructions. -/
structure Late (p : Stmt) (f : ℕ → ℕ) (e T : ℕ) : Prop where
  first : (machine p).First e T
  direct : f ((machine p).dimension e) < T
  seam : f (3*(machine p).dimension e+2) < T
  matched : f (32*(machine p).dimension e+16) < T
  ring : f (96*(machine p).dimension e+80) < T

variable {f : ℕ → ℕ}

lemma simultaneous {p : Stmt} (hp : Scans p) (hf : Computable f) :
    ∃ e T, Late p f e T := by
  let D := (machine p).dimension
  have hD : Primrec D := (machine p).dimension_prim
  have hc (k a : ℕ) : Computable fun e => f (k*D e+a) :=
    hf.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const k) hD) (.const a)).to_comp
  have hh : Computable (fun e =>
      f (D e) + f (3*D e+2) + f (32*D e+16) + f (96*D e+80)) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (hf.comp hD.to_comp) (hc 3 2)) (hc 32 16)) (hc 96 80)
  obtain ⟨e,T,h,he,hn⟩ := hp.late hh
  unfold D at h
  exact ⟨e,T,(machine_first _ _ _).mpr ⟨he,hn⟩,by omega,by omega,by omega,by omega⟩

theorem witness (hf : Computable f) : ∃ p e T, Late p f e T := by
  obtain ⟨p,hp⟩ := scanner
  exact ⟨p,simultaneous hp hf⟩

theorem fixed_family :
    ∃ p : Stmt, Scans p ∧ Primrec (machine p).matrixCode ∧
      (∀ e, Promise ((machine p).matrixCode e)) ∧
      (∀ e, InfiniteFF ((machine p).matrixCode e) ↔ ¬Halts p e) ∧
      ∀ f, Computable f → ∃ e T, Late p f e T := by
  obtain ⟨p,hp⟩ := scanner
  let A := machine p
  exact ⟨p,hp,A.prim_matrixCode,fun e => ⟨A.valid_matrixCode e,A.psd_matrixCode e⟩,
    fun e => (A.code_iff e).trans (machine_whole p e),fun _ hf => simultaneous hp hf⟩

end Sim

open Sim MatchLift

variable {f : ℕ → ℕ}

/-- The open cutoff already has no computable majorant among integer
PSD operators. All lengths below the displayed index survive. -/
theorem oneD_open_cutoff_uncomputable_integer (hf : Computable f) :
    ∃ d, 0 < d ∧ ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ p q, ∃ z : ℤ, h p q = (z : ℂ)) ∧
      ∃ M, 2 ≤ M ∧ f d < M ∧ ∀ L, IsFF1DOpenQ h L ↔ L < M := by
  obtain ⟨p,e,T,h⟩ := witness hf
  let A := machine p
  have hd : f (A.dimension e) < T := h.direct
  have := last_large T
  exact ⟨_,A.dim_pos e,A.interaction e,A.psd e,A.integer_entries e,
    last T+1,by omega,by omega,h.first.open_exact⟩

/-- No computable function of the local dimension bounds all finite
open-chain frustration cutoffs. -/
theorem oneD_open_cutoff_uncomputable (hf : Computable f) :
    ∃ d, ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      f d < M ∧ IsFF1DOpenQ h (M-1) ∧ ¬IsFF1DOpenQ h M := by
  obtain ⟨d,_,h,hp,_,m,hm,hf',he⟩ := oneD_open_cutoff_uncomputable_integer hf
  exact ⟨d,h,hp,m,hf',(he _).mpr (by omega),fun h => (lt_irrefl m) ((he m).mp h)⟩

theorem oneD_periodic_cutoff_uncomputable_exact (hf : Computable f) :
    ∃ d, ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      f d < M ∧ 3 ≤ M ∧ ∀ L ≥ 2, IsFF1DPeriodicQ h L ↔ L < M := by
  obtain ⟨p,e,T,h⟩ := witness hf
  have hs := h.seam
  have := last_large T
  exact ⟨_,(machine p).seam e,(machine p).seam_psd e,last T+2,by omega,by omega,
    fun _ hn => h.first.periodic_exact hn⟩

/-- Every smaller ring of length at least two survives. -/
theorem oneD_periodic_cutoff_uncomputable (hf : Computable f) :
    ∃ d, ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ, f d < M ∧
      (∀ L, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧ ¬IsFF1DPeriodicQ h M := by
  obtain ⟨d,h,hp,m,hf',hm,he⟩ := oneD_periodic_cutoff_uncomputable_exact hf
  exact ⟨d,h,hp,m,hf',fun L hL => (he L hL).mpr,
    fun h => lt_irrefl m ((he m (by omega)).mp h)⟩

/-- The same parent gives an open square of first zero M and a torus
of first zero M+1. The vertical interactions vanish identically. -/
theorem twoD_linked_cutoffs (hf : Computable f) :
    ∃ d, ∃ h : TwoQuditOp d, h.PosSemidef ∧ (seamLiftOp h).PosSemidef ∧
      ∃ M, 2 ≤ M ∧ f d < M ∧ f (3*d+2) < M+1 ∧
        (∀ L ≥ 1, IsFF2DOpenQ h 0 L ↔ L < M) ∧
        (∀ L ≥ 2, IsFF2DPeriodicQ (seamLiftOp h) 0 L ↔ L < M+1) := by
  obtain ⟨p,e,T,h⟩ := witness hf
  have hd := h.direct
  have hs := h.seam
  have := last_large T
  exact ⟨_,(machine p).interaction e,(machine p).psd e,(machine p).seam_psd e,
    last T+1,by omega,by omega,by omega,fun _ hn => h.first.grid_open hn,
    fun _ hn => h.first.grid_periodic hn⟩

theorem twoD_open_and_periodic_cutoff_uncomputable (hf : Computable f) :
    (∃ d, ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧
      ∃ M, f d < M ∧ IsFF2DOpenQ hH hV (M-1) ∧ ¬IsFF2DOpenQ hH hV M) ∧
    (∃ d, ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧
      ∃ M, f d < M ∧ (∀ L, 2 ≤ L → L < M → IsFF2DPeriodicQ hH hV L) ∧
        (∀ L, M ≤ L → ¬IsFF2DPeriodicQ hH hV L)) := by
  obtain ⟨d,h,hp,hs,m,hm,hd,hr,ho,ht⟩ := twoD_linked_cutoffs hf
  exact ⟨⟨_,h,0,hp,Matrix.PosSemidef.zero,m,hd,(ho _ (by omega)).mpr (by omega),
      fun h => lt_irrefl m ((ho m (by omega)).mp h)⟩,
    ⟨_,seamLiftOp h,0,hs,Matrix.PosSemidef.zero,m+1,hr,fun L hL => (ht L hL).mpr,
      fun L hL h => not_lt_of_ge hL ((ht L (by omega)).mp h)⟩⟩

/-- A quadratic algebra on d generators with every degree below M
nonzero and every degree starting at M zero. -/
theorem quadAlg_nilpotency_uncomputable_exact (hf : Computable f) :
    ∃ d, ∃ R : Submodule ℂ (TwoQudit d), ∃ M, 2 ≤ M ∧ f d < M ∧
      ∀ n, Module.finrank ℂ (QuadAlg R n) = 0 ↔ M ≤ n := by
  obtain ⟨p,e,T,h⟩ := witness hf
  have hd := h.direct
  have := last_large T
  exact ⟨_,rowSpaceQ ((machine p).interaction e),last T+1,by omega,by omega,h.first.quad_nil⟩

theorem quadAlg_nilpotency_uncomputable (hf : Computable f) :
    ∃ d, ∃ R : Submodule ℂ (TwoQudit d), ∃ M, f d < M ∧
      0 < Module.finrank ℂ (QuadAlg R (M-1)) ∧ Module.finrank ℂ (QuadAlg R M) = 0 := by
  obtain ⟨d,R,m,hm,hf',he⟩ := quadAlg_nilpotency_uncomputable_exact hf
  exact ⟨d,R,m,hf',Nat.pos_of_ne_zero (fun h => by have := (he _).mp h;omega),
    (he _).mpr le_rfl⟩

/-- Complete signed matchings have uncomputable cutoff in both
geometries. The two examples have the same exact first zero. -/
theorem zero_forbidden_bigram_1d_cutoff_uncomputable (hf : Computable f) :
    ∃ d e m, f d < m ∧ f e < m ∧
      (∃ H : TwoQuditOp d, MatchLift.Full H ∧ H.PosSemidef ∧ NoForbiddenBigram H ∧
        IsFF1DOpenQ H (m-1) ∧ ¬ IsFF1DOpenQ H m) ∧
      (∃ J : TwoQuditOp e, MatchLift.Full J ∧ J.PosSemidef ∧ NoForbiddenBigram J ∧
        (∀ L, 2 ≤ L → L < m → IsFF1DPeriodicQ J L) ∧ ¬ IsFF1DPeriodicQ J m) := by
  obtain ⟨p,e,T,h⟩ := witness hf
  obtain ⟨H,hH,hp,ho,_,_,hc⟩ := (machine p).complete_open e
  obtain ⟨J,hJ,jp,jo,_,_,jc⟩ := (machine p).complete_periodic e
  have hm := h.matched
  have hr := h.ring
  have := last_large T
  let m := 2*(last T+1)+2
  have h2 : 2 ≤ m := by unfold m;omega
  exact ⟨_,_,m,by unfold m;omega,by unfold m;omega,
    ⟨H,hH,hp,ho,(hc T h.first _).mpr (by unfold m;omega),
      fun h' => lt_irrefl m ((hc T h.first _).mp h')⟩,
    ⟨J,hJ,jp,jo,fun L hn => (jc T h.first L hn).mpr,
      fun h' => lt_irrefl m ((jc T h.first m h2).mp h')⟩⟩

/-- Undecidability on explicit dense integer PSD inputs. -/
theorem oneD_open_ff_undecidable : ¬ ComputablePred Sim.AllOpen :=
  fun hc => Sim.all_open_not_re hc.to_re

/-- Even a partial program required to decide only on valid PSD
instances is impossible. -/
theorem oneD_open_ff_undecidable_on_psd :
    ¬ ∃ F : Sim.Dense →. Bool, Partrec F ∧ ∀ x,
      x.Valid ∧ x.read.PosSemidef → (F x).Dom ∧ (true ∈ F x ↔ ∀ L, IsFF1DOpenQ x.read L) :=
  Sim.no_partial_decider

theorem oneD_open_ff_not_recognizable :
    ¬ REPred (fun x : Sim.Dense => x.Valid ∧ x.read.PosSemidef ∧ ∀ L, IsFF1DOpenQ x.read L) :=
  fun hr => Sim.all_open_not_re (hr.of_eq fun _ => and_assoc.symm)

end
end PU2
