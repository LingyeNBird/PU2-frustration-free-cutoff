module

public import PU2.QutritRank3G10PlateauRegular

@[expose] public section


/-!
# Coupling the first and last quotient maps

The two cuts commute. If a last contraction is injective on the
first quotients, first contraction lifts every element of the last
kernel. It also gives an injection on the last quotients. Changing
the order of these two arguments at the next site gives the common
kernel obstruction at a singular transition.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

def mirror (h : TwoQuditOp 3) (n : ℕ) : GS h n ≃ₗ[ℂ] GS (revOp h) n where
  toFun Φ := ⟨reverseWord Φ.val,rev_mem_gs_b4 Φ.property⟩
  invFun Φ := ⟨reverseWord Φ.val,reverseWord_ground Φ.property⟩
  left_inv _ := Subtype.ext (reverseWord_twice _)
  right_inv _ := Subtype.ext (reverseWord_twice _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma mirror_head (Φ : GS h (n+1)) (z : V) :
    mirror h n (cut h n z Φ) = rightCut (revOp h) n z (mirror h (n+1) Φ) := by
  apply Subtype.ext
  funext s
  rw [rightCut_eval]
  change (cut h n z Φ).val (fun i => s i.rev) =
    ∑ i, z i * reverseWord Φ.val (Fin.snoc s i)
  simp only [cut_apply,reverseWord,rev_snoc]

lemma mirror_tail (Φ : GS h (n+1)) (r : V) :
    mirror h n (rightCut h n r Φ) = cut (revOp h) n r (mirror h (n+1) Φ) := by
  apply (mirror h n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  funext s
  rw [rightCut_eval]
  change (∑ i, r i * Φ.val (Fin.snoc s i)) =
    (cut (revOp h) n r (mirror h (n+1) Φ)).val (fun i => s i.rev)
  rw [cut_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun c : ℂ => r i * c)
  change Φ.val (Fin.snoc s i) = reverseWord Φ.val (Fin.cons i (fun j => s j.rev))
  rw [← rev_snoc]
  simp [reverseWord]

lemma right_injective :
    Function.Injective (rightCut h n z) ↔ D (revOp h) (n+1) z = ⊥ := by
  rw [D_succ,LinearMap.ker_eq_bot]
  constructor
  · intro hi u v
    obtain ⟨a,rfl⟩ := (mirror h _).surjective u
    obtain ⟨b,rfl⟩ := (mirror h _).surjective v
    rw [← mirror_tail,← mirror_tail]
    exact fun he => congrArg _ (hi ((mirror h _).injective he))
  intro hi u v he
  apply (mirror h _).injective
  exact hi (by rw [← mirror_tail,← mirror_tail,he])

lemma right_vanish (hn : 1 ≤ n) (hz : Function.Injective (rightCut h n z)) :
    Function.Injective (rightCut h (n+1) z) :=
  right_injective.mpr (D_vanish_step _ (by omega) (right_injective.mp hz))

lemma eval_project (Φ : GS h (n+1)) (z r : V) :
    (rho h z n).eval r (project h (n+1) z Φ) = project h n z (rightCut h n r Φ) := by
  simp only [Band.eval,rightCut,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  rfl

lemma step_mono :
    Function.Injective ((rho h z n).eval w) ↔
      ∀ Φ : GS h (n+1), rightCut h n w Φ ∈ LinearMap.range (cut h n z) →
        Φ ∈ LinearMap.range (cut h (n+1) z) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hi Φ hΦ
    rw [← project_zero]
    exact hi _ (by rw [eval_project,project_zero]; exact hΦ)
  intro hi u hu
  obtain ⟨Φ,rfl⟩ := project_surj _ _ _ u
  rw [project_zero]
  apply hi
  rwa [eval_project,project_zero] at hu

lemma mirror_range {Φ : GS h n} :
    mirror h n Φ ∈ LinearMap.range (cut (revOp h) n w) ↔
      Φ ∈ LinearMap.range (rightCut h n w) := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨a,rfl⟩ := (mirror h _).surjective u
    exact ⟨a,(mirror h n).injective ((mirror_tail _ _).trans hu)⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,(mirror_tail _ _).symm⟩

lemma reversed_mono :
    Function.Injective ((rho (revOp h) w n).eval z) ↔
      ∀ Φ : GS h (n+1), cut h n z Φ ∈ LinearMap.range (rightCut h n w) →
        Φ ∈ LinearMap.range (rightCut h (n+1) w) := by
  rw [step_mono]
  constructor
  · intro hi Φ hΦ
    apply mirror_range.mp
    apply hi
    rwa [← mirror_head,mirror_range]
  intro hi u hu
  obtain ⟨a,rfl⟩ := (mirror h _).surjective u
  rw [← mirror_head,mirror_range] at hu
  exact mirror_range.mpr (hi a hu)


lemma reflect_inj (hz : D h (n+1) z = ⊥) (hi : Function.Injective ((rho h z n).eval w)) :
    Function.Injective ((rho (revOp h) w n).eval z) := by
  rw [reversed_mono]
  rintro Φ ⟨Ψ,hΨ⟩
  obtain ⟨T,rfl⟩ := step_mono.mp hi Ψ ⟨_,hΨ.symm⟩
  exact ⟨T,(LinearMap.ker_eq_bot.mp hz) ((cuts_commute T z w).trans hΨ)⟩

lemma reflect_back (hw : Function.Injective (rightCut h n w))
    (hi : Function.Injective ((rho (revOp h) w n).eval z)) :
    Function.Injective ((rho h z n).eval w) := by
  rw [step_mono]
  rintro Φ ⟨Ψ,hΨ⟩
  obtain ⟨T,rfl⟩ := reversed_mono.mp hi Ψ ⟨_,hΨ.symm⟩
  exact ⟨T,hw ((cuts_commute T z w).symm.trans hΨ)⟩

lemma lift_kernel (hz : D h (n+1) z = ⊥) (hi : Function.Injective ((rho h z n).eval w))
    {Φ : GS h (n+1)} (hΦ : rightCut h n w Φ = 0) :
    ∃ Ψ : GS h (n+2), rightCut h (n+1) w Ψ = 0 ∧ cut h (n+1) z Ψ = Φ := by
  obtain ⟨Ψ,rfl⟩ := step_mono.mp hi Φ (hΦ.symm ▸ Submodule.zero_mem _)
  exact ⟨Ψ,(LinearMap.ker_eq_bot.mp hz) (by rw [cuts_commute,hΦ,map_zero]),rfl⟩


/-- Maximize the rank of the reversed step if there exists any
first covector making it injective. -/
def GenericLeft (h : TwoQuditOp 3) (w : V) (n : ℕ) (z : V) : Prop :=
  (∃ t, Function.Injective ((rho (revOp h) w n).eval t)) →
    Function.Injective ((rho (revOp h) w n).eval z)

lemma generic_left (h : TwoQuditOp 3) (w : V) (n : ℕ) : Often (GenericLeft h w n) := by
  by_cases he : ∃ t, Function.Injective ((rho (revOp h) w n).eval t)
  · exact (Often.of_good (Band.inj_open _ he)).mono fun _ ht _ => ht
  exact Often.all fun _ ht => (he ht).elim

lemma detects_of_injective {z w : V} (hi : Function.Injective ((rho h z n).eval w)) :
    (rho h z n).Detect := by
  intro b hb
  apply hi
  rw [map_zero,Band.eval,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.smul_apply,hb,smul_zero]

/-- If the preceding step is injective and this step singular, the
opposite boundary has a nonzero restricted word in the lower degree.
The transposed pencil is tested at the same first covector z. -/
theorem regular_for_edge (hp : NoPred h) (hn : 1 ≤ n)
    (hz : D h (n+1) z = ⊥) (hg : diff h (n+2) = 2)
    (hi : Function.Injective ((rho h z n).eval w))
    (hs : ¬ Function.Injective ((rho h z (n+1)).eval w))
    (ht : GenericLeft h w (n+1) z) :
    ¬ Function.Injective (rightCut h n w) := by
  intro hw
  have he := right_injective.mp hw
  have hd := D_vanish_step _ (by omega) he
  have hm : finrank ℂ (W (revOp h) (n+2) w) = 2 := by
    rw [← diff_eq (by omega) hd,diff_reverse,hg]
  have hf := (rho_join (revOp h) w n).invertible ((noSucc_rev h).mpr hp)
    (detects_of_injective (reflect_inj hz hi)) (rho_detect (by omega) he le_rfl) hm
  exact hs (reflect_back (right_vanish hn hw) (ht hf))

lemma end_nonzero (hp : NoPred h) (hn : 1 ≤ n)
    (hz : D h (n+1) z = ⊥) (hg : diff h (n+2) = 2)
    (hi : Function.Injective ((rho h z n).eval w))
    (hs : ¬ Function.Injective ((rho h z (n+1)).eval w))
    (ht : GenericLeft h w (n+1) z) :
    ∃ Ψ : GS h (n+2), Ψ ≠ 0 ∧ rightCut h (n+1) w Ψ = 0 := by
  have hh := regular_for_edge hp hn hz hg hi hs ht
  rw [← LinearMap.ker_eq_bot] at hh
  obtain ⟨Φ,hΦ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  obtain ⟨Ψ,hΨ,rfl⟩ := lift_kernel hz hi (LinearMap.mem_ker.mp hΦ)
  exact ⟨Ψ,fun he => hne (by rw [he,map_zero]),hΨ⟩

end
end G10
end QR3
end PU2
