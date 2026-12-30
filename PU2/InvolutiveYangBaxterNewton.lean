module

public import PU2.InvolutiveYangBaxterSplit
public import Mathlib.LinearAlgebra.Trace

@[expose] public section


/-!
# From the adjacent average to Newton's recurrence

Cyclicity absorbs every nonidentity coset term in the same way. The
identity term splits at the cut and contributes one new moment.
-/
namespace PU2.YB

open Finset
open scoped Matrix

noncomputable section

section Abstract

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ → Sq ι} {n : ℕ}

lemma Relations.drop_avg (h : Relations S n) {l : ℕ} (hl : l+1 ≤ n) (j : ℕ) :
    drop S l j * avg S (l+1) = avg S (l+1) :=
  drop_fixed _ (fun i hi => h.avg_left hl (by omega)) j

def F (S : ℕ → Sq ι) (k r : ℕ) : ℂ := (avg S (k+1) * rise S k r).trace

lemma Relations.peel_part (h : Relations S n) (k r : ℕ)
    (hn : k+1+r < n) (j : ℕ) (hj : j ≤ k) :
    (avg S (k+1) * drop S (k+1) j * rise S (k+1) r).trace = F S k (r+1) := by
  rw [drop_step S hj,mul_assoc,mul_assoc,
    h.drop_comm_rise (by omega : k < k+1) hn j,← mul_assoc,← mul_assoc,
    Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,h.drop_avg (by omega)]
  simp [F,rise,mul_assoc]

lemma Relations.peel (h : Relations S n) (k r : ℕ) (hn : k+1+r < n) :
    ((k:ℂ)+1+1) * F S (k+1) r =
    ((k:ℂ)+1) * F S k (r+1) + (avg S (k+1) * rise S (k+1) r).trace := by
  have he : (↑(k+1) : ℂ) = (k:ℂ)+1 := by simp
  unfold F
  conv_lhs =>
    rw [← he,← smul_eq_mul,← Matrix.trace_smul,← smul_mul_assoc,avg_succ_mul,
      Finset.sum_mul,Matrix.trace_sum,Finset.sum_range_succ,drop_self,mul_one]
  congr 1
  rw [Finset.sum_congr rfl (fun j hj => h.peel_part k r hn j (Nat.le_of_lt_succ (mem_range.mp hj))),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,he]
  rfl

end Abstract

variable {d : ℕ}

def dim (h : TwoQuditOp d) (k : ℕ) := Module.finrank ℂ (GroundSpace1DOpenQ h k)

/-- Formulation with arbitrary interaction having the prescribed kernel. -/
structure Model (Y h : TwoQuditOp d) : Prop where
  square : Y * Y = 1
  braid : Braid Y
  ker : opKerQ h = opKerQ (Y-1)

namespace Model

variable {Y h : TwoQuditOp d} (m : Model Y h)

include m

lemma rel (n : ℕ) : Relations (slots Y n) n := slot_relations Y m.square m.braid n

lemma fixed {n : ℕ} (v : Word d n → ℂ) :
    avg (slots Y n) n *ᵥ v = v ↔ v ∈ GroundSpace1DOpenQ h n := by
  rw [(m.rel n).avg_fixed_iff le_rfl]
  have eq (i : ℕ) (hi : i+1 < n) :
      slots Y n i *ᵥ v = v ↔ applyTwoSiteQ h ⟨i,by omega⟩ ⟨i+1,hi⟩ v = 0 := by
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,hi⟩
    have hab : a ≠ b := by simp [a,b,Fin.ext_iff]
    have he : applyTwoSiteQ (Y-1) a b v = applyTwoSiteQ Y a b v - v := by
      funext w
      simp [applyTwoSiteQ,sub_mul,Finset.sum_sub_distrib,Matrix.one_apply,setTwoQ_self]
    rw [slot_apply Y i hi,← sub_eq_zero,← he,applyTwoSiteQ_eq_zero_iff _ hab,
      applyTwoSiteQ_eq_zero_iff h hab,m.ker]
  exact ⟨fun hv i hi => (eq i.val hi).mp (hv _ hi),
    fun hv i hi => (eq i hi).mpr (hv ⟨i,by omega⟩ hi)⟩

lemma range_avg (n : ℕ) :
    LinearMap.range (avg (slots Y n) n).mulVecLin = GroundSpace1DOpenQ h n := by
  ext v
  rw [← m.fixed]
  constructor
  · rintro ⟨w,rfl⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,(m.rel n).avg_idem le_rfl]
  · exact fun he => ⟨v,he⟩

lemma trace_avg (n : ℕ) : (avg (slots Y n) n).trace = (dim h n : ℂ) := by
  have hp : LinearMap.IsProj (GroundSpace1DOpenQ h n) (avg (slots Y n) n).mulVecLin := by
    constructor
    · intro x
      exact (m.range_avg n).le (LinearMap.mem_range_self _ x)
    · intro x hx
      exact (m.fixed _).mpr hx
  exact (Matrix.trace_mulVecLin_eq _).symm.trans hp.trace

lemma unroll (k r n : ℕ) (hn : n = k+(r+1)) :
    ((k:ℂ)+1) * F (slots Y n) k r =
      ∑ i ∈ range (k+1), (dim h i : ℂ) * moment Y (n-1-i) := by
  induction k generalizing r with
  | zero =>
    rw [Nat.zero_add] at hn
    subst n
    simp [F,avg_one,dim,finrank_groundSpace1DOpenQ_zero,moment]
  | succ k ih =>
    rw [Nat.cast_succ,(m.rel n).peel k r (by omega),
      ih (r+1) (by omega)]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    rw [show n-1-(k+1) = r by omega]
    subst n
    rw [split_trace,m.trace_avg]

/-- Newton convolution with zero-based moments. -/
theorem newton (k : ℕ) :
    ((k:ℂ)+1) * dim h (k+1) =
      ∑ i ∈ range (k+1), (dim h i : ℂ) * moment Y (k-i) := by
  simpa only [F,rise,mul_one,m.trace_avg,Nat.add_sub_cancel] using m.unroll k 0 (k+1) rfl

end Model

end

end PU2.YB
