module

public import PU2.QutritRank3G10PlateauCoupling

@[expose] public section


/-!
# Comparing boundary dimensions at a singular step

An injective last-letter map on the first quotients equates the two
successive fixed last-boundary dimensions. At a singular step the
last kernel projects into a two-space. If the next boundary is zero,
there are two possibilities. Either the restricted word is determined
up to scalar and starts on a ray, or the whole transition vanishes.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

def endDim (h : TwoQuditOp 3) (n : ℕ) (w : V) := finrank ℂ (LinearMap.ker (rightCut h n w))

lemma end_lift_eq (hn : 1 ≤ n) (hz : D h (n+1) z = ⊥)
    (hi : Function.Injective ((rho h z n).eval w)) :
    endDim h n w = endDim h (n+1) w := by
  let S := LinearMap.ker (rightCut h (n+1) w)
  have he : LinearMap.ker (rightCut h n w) = S.map (cut h (n+1) z) := by
    apply le_antisymm
    · intro Φ hΦ
      obtain ⟨Ψ,hΨ,e⟩ := lift_kernel hz hi (LinearMap.mem_ker.mp hΦ)
      exact ⟨Ψ,LinearMap.mem_ker.mpr hΨ,e⟩
    · rintro _ ⟨Ψ,hΨ,rfl⟩
      exact LinearMap.mem_ker.mpr
        (by rw [← cuts_commute,LinearMap.mem_ker.mp (show Ψ ∈ LinearMap.ker (rightCut h (n+1) w)
          from hΨ),map_zero])
  rw [endDim,he]
  exact (S.equivMapOfInjective _ (LinearMap.ker_eq_bot.mp
    (D_vanish_step h (by omega) hz))).finrank_eq.symm

lemma ker_le (hz : D h (n+1) z = ⊥)
    (hs : Function.Injective (rightCut h (n+1) w)) :
    endDim h n w ≤ finrank ℂ (LinearMap.ker ((rho h z n).eval w)) := by
  let S := LinearMap.ker (rightCut h n w)
  let M := (project h (n+1) z).comp S.subtype
  have hm : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro Φ hΦ
    obtain ⟨Ψ,hΨ⟩ := (project_zero _ _ _ _).mp
      (show project h (n+1) z Φ.val = 0 from hΦ)
    have he : rightCut h n w Φ.val = 0 := LinearMap.mem_ker.mp Φ.property
    rw [← hΨ,← cuts_commute] at he
    have hh := (LinearMap.ker_eq_bot.mp hz) (he.trans (map_zero (cut h n z)).symm)
    have h₀ := hs (hh.trans (map_zero _).symm)
    exact Subtype.ext (hΨ.symm.trans (by rw [h₀,map_zero]; rfl))
  have hl : LinearMap.range M ≤ LinearMap.ker ((rho h z n).eval w) := by
    rintro _ ⟨Φ,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (rho h z n).eval w (project _ _ _ Φ.val) = 0
    rw [eval_project,LinearMap.mem_ker.mp Φ.property,map_zero]
  exact (LinearMap.finrank_range_of_inj hm).ge.trans (Submodule.finrank_mono hl)

lemma last_alternative (hp : NoPred h) (hn : 1 ≤ n)
    (hz : D h (n+1) z = ⊥) (hg : diff h (n+2) = 2)
    (hi : Function.Injective ((rho h z n).eval w))
    (hs : ¬ Function.Injective ((rho h z (n+1)).eval w))
    (ht : GenericLeft h w (n+1) z)
    (hk : Function.Injective (rightCut h (n+2) w)) :
    endDim h n w = endDim h (n+1) w ∧
    (endDim h (n+1) w = 1 ∨
      (endDim h (n+1) w = 2 ∧ (rho h z (n+1)).eval w = 0)) := by
  have hz' := D_vanish_step h (by omega) hz
  obtain ⟨Ψ,hΨ,h₀⟩ := end_nonzero hp hn hz hg hi hs ht
  have hl : 1 ≤ endDim h (n+1) w := Submodule.one_le_finrank_iff.mpr
    (fun he => hΨ (by rwa [← LinearMap.mem_ker,he,Submodule.mem_bot] at h₀))
  have hh := ker_le hz' hk
  have hr := LinearMap.finrank_range_add_finrank_ker ((rho h z (n+1)).eval w)
  rw [← diff_eq (by omega) hz',hg] at hr
  refine ⟨end_lift_eq hn hz hi,?_⟩
  by_cases he : endDim h (n+1) w = 1
  · exact Or.inl he
  exact Or.inr ⟨by omega,LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))⟩

lemma fixed_end {Φ : GS h (n+2)} (he : rightCut h (n+1) w Φ = 0) :
    fronts Φ ≤ LinearMap.ker (rightCut h n w) := by
  rintro _ ⟨r,rfl⟩
  rw [LinearMap.mem_ker,head_val,← cuts_commute,he,map_zero]

lemma line_start {Φ : GS h (n+2)} (he : rightCut h (n+1) w Φ = 0)
    (hr : endDim h n w ≤ 1) : finrank ℂ (fronts Φ) ≤ 1 :=
  (Submodule.finrank_mono (fixed_end he)).trans hr


lemma two_planes {r s : V} (hi : LinearIndependent ℂ ![r,s])
    (hx : ev r x = 0) (hy : ev s x = 0) (hn : x ≠ 0)
    (hv : ev r v = 0) (hw : ev s v = 0) : v ∈ ray x :=
  two_cuts_line hn hx hy hi hv hw

variable {r s : V}

lemma tail_line {Φ : GS h (n+1)} (hi : LinearIndependent ℂ ![r,s])
    (hr : rightCut h n r Φ = 0) (hs : rightCut h n s Φ = 0) :
    finrank ℂ (backs Φ) ≤ 1 := by
  have ha := LinearMap.finrank_range_add_finrank_ker (tailCut Φ)
  rw [finrank_fin_fun] at ha
  have ht : 2 ≤ finrank ℂ (LinearMap.ker (tailCut Φ)) := rank_of_pair hi (S := LinearMap.ker (tailCut Φ))
    (LinearMap.mem_ker.mpr hr) (LinearMap.mem_ker.mpr hs)
  unfold backs
  exact Nat.le_of_add_le_add_right (b := 2) (by have h₂ := Nat.add_le_add_left (show 2 ≤ finrank ℂ (LinearMap.ker (tailCut Φ)) from ht) (finrank ℂ (LinearMap.range (tailCut Φ))); exact h₂.trans ha.le)

lemma two_end_tests (hp : NoPred h) (hn : NoPath h (n+1)) (hf : IsFF1DOpenQ h (n+1))
    (hi : LinearIndependent ℂ ![r,s]) (hr : endDim h n r = hilb h (n+1))
    (hs : endDim h n s = hilb h (n+1)) : False := by
  obtain ⟨ψ,hψ,hm⟩ := hf
  let Φ : GS h (n+1) := ⟨ψ,hm⟩
  have hu (w : V) (hw : endDim h n w = hilb h (n+1)) : rightCut h n w Φ = 0 := by
    apply LinearMap.mem_ker.mp
    have he : LinearMap.ker (rightCut h n w) = ⊤ :=
      Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top]; exact hw)
    rw [he]
    trivial
  have h₁ := tail_two hp hn (show Φ ≠ 0 from fun hh => hψ (congrArg Subtype.val hh))
  exact (by decide : ¬ 2 ≤ 1) (h₁.trans (tail_line hi (hu r hr) (hu s hs)))

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
open Module
namespace Band
variable {P : Band E F} {Q : Band F G} {a : E} {b : F} {c : G}

omit [FiniteDimensional ℂ F] in
lemma fixed_letter (P : Band E F) (hi : LinearIndependent ℂ ![r,s])
    (hr : P.eval r = 0) (hs : P.eval s = 0)
    (hx : ev r x = 0) (hy : ev s x = 0) (hn : x ≠ 0)
    (hw : ev w x = 1) (b : F) (i : Fin 3) :
    P.s i b = x i • P.eval w b := by
  apply dual_detect
  intro f
  have hu : P.col f b ∈ ray x := two_cuts_line hn hx hy hi
    (by rw [← P.col_eval,hr,LinearMap.zero_apply,map_zero])
    (by rw [← P.col_eval,hs,LinearMap.zero_apply,map_zero])
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hu
  change P.col f b i = f (x i • P.eval w b)
  rw [map_smul,P.col_eval,← hk,map_smul,hw]
  simp [mul_comm]

lemma single_support (H : Join h P Q) (hd : P.Detect) (hrg : P.RegularAt h)
    (ha : Q.Active) (hF : finrank ℂ F = 2) (hG : finrank ℂ G = 1)
    (hi : LinearIndependent ℂ ![r,s]) (hr : P.eval r = 0) (hs : P.eval s = 0) : False := by
  let p := normal r s
  have hn : p ≠ 0 := normal_ne hi
  obtain ⟨w,hw⟩ := ev_surjective hn 1
  have hh := P.fixed_letter hi hr hs ((ev_comm _ _).trans (normal_left _ _))
    ((ev_comm _ _).trans (normal_right _ _)) hn ((ev_comm _ _).trans hw)
  have hin : Function.Injective (P.eval w) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact hd _ fun i => by rw [hh,hb,smul_zero]
  obtain ⟨D⟩ := Duo.exists_of_rank hF
  have hx : P.Pure D.a p (P.eval w D.a) :=
    ⟨fun he => D.na (hin (he.trans (map_zero _).symm)),hn,hh _⟩
  have hpair (f : Dual ℂ E) (c : G) : Q.col (f.comp (P.eval w)) c ∈ succ h p := by
    have he : tensorVecQ p (Q.col (f.comp (P.eval w)) c) =
        fun a => f (P.s a.1 (Q.s a.2 c)) := by
      funext a
      rw [hh,map_smul]
      rfl
    rw [mem_succ,he]
    exact H f c
  obtain ⟨J,hJ⟩ := (P.eval w).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
  obtain ⟨g⟩ := exists_coordinate _ hG
  let c := g.symm 1
  have hcol (f : Dual ℂ F) : Q.col f c ∈ succ h p := by
    have ht := hpair (f.comp J) c
    rwa [LinearMap.comp_assoc,hJ,LinearMap.comp_id] at ht
  have hu : Function.Injective (Q.row c) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply ha
    intro i d
    have he : d = g d • c := by
      apply g.injective
      rw [map_smul,show g c = 1 from g.apply_symm_apply _,smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul,show f (Q.s i c) = 0 from congrFun hf i,smul_zero]
  have ht : LinearMap.range (Q.row c) ≤ succ h p := by
    rintro _ ⟨f,rfl⟩
    exact hcol f
  have hx' := (Submodule.finrank_mono ht).trans (hrg _ _ _ hx)
  rw [LinearMap.finrank_range_of_inj hu,Subspace.dual_finrank_eq,hF] at hx'
  omega

end Band

end
end G10
end QR3
end PU2
