module

public import PU2.QutritRank3G10TransitionTrim

@[expose] public section


/-!
# Two ends of a top word

If the first slice span lies in the last and has dimension below
three, every bond is in a single first-plane pencil. Its dimension
is at most four. The rank-four test rules this out at length eight.
Thus after excluding long product words the penultimate dimension
is at least three. The argument works with a successor branch.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QEnd

def headCut (Φ : GS h (n+1)) : V →ₗ[ℂ] GS h n where
  toFun z := cut h n z Φ
  map_add' := cut_add Φ
  map_smul' := QSkew.cut_smul Φ

def tailCut (Φ : GS h (n+1)) : V →ₗ[ℂ] GS h n where
  toFun z := rightCut h n z Φ
  map_add' v w := by
    apply Subtype.ext
    funext t
    simp [rightCut_eval,add_mul,Finset.sum_add_distrib]
  map_smul' c v := by
    apply Subtype.ext
    funext t
    simp [rightCut_eval,mul_assoc,Finset.mul_sum]

lemma head_val (Φ : GS h (n+1)) (z : V) : headCut Φ z = cut h n z Φ := rfl
lemma tail_val (Φ : GS h (n+1)) (z : V) : tailCut Φ z = rightCut h n z Φ := rfl

lemma head_at (Φ : GS h (n+1)) (i : Fin 3) :
    (headCut Φ (unitV i)).val = front Φ.val i := by
  funext s
  simp [head_val,cut_apply,unitV,Pi.single_apply,front]

lemma tail_at (Φ : GS h (n+1)) (i : Fin 3) :
    tailCut Φ (unitV i) = dropLast h n i Φ := by
  apply Subtype.ext
  funext s
  simp [tail_val,rightCut_eval,unitV,Pi.single_apply,dropLast]

lemma head_linear (Φ : GS h (n+1)) (z : V) :
    (headCut Φ z).val = ∑ i, z i • front Φ.val i := by
  funext s
  simp only [head_val,cut_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,front]

lemma tail_linear (Φ : GS h (n+1)) (z : V) :
    (tailCut Φ z).val = ∑ i, z i • back Φ.val i := by
  funext s
  simp only [tail_val,rightCut_eval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,back]

def fronts (Φ : GS h (n+1)) := LinearMap.range (headCut Φ)
def backs (Φ : GS h (n+1)) := LinearMap.range (tailCut Φ)

lemma head_space (Φ : GS h (n+1)) :
    (fronts Φ).map (GroundSpace1DOpenQ h n).subtype = QEnd.F Φ.val := by
  apply le_antisymm
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    change (headCut Φ z).val ∈ _
    rw [head_linear]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  rw [QEnd.F,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨unitV i,rfl⟩,head_at Φ i⟩

lemma tail_space (Φ : GS h (n+1)) :
    (backs Φ).map (GroundSpace1DOpenQ h n).subtype = B Φ.val := by
  apply le_antisymm
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    change (tailCut Φ z).val ∈ _
    rw [tail_linear]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  rw [B,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨unitV i,rfl⟩,congrArg Subtype.val (tail_at Φ i)⟩

lemma head_rank (Φ : GS h (n+1)) : finrank ℂ (fronts Φ) = finrank ℂ (QEnd.F Φ.val) := by
  rw [← head_space]
  exact ((fronts Φ).equivMapOfInjective _ (GroundSpace1DOpenQ h n).subtype_injective).finrank_eq

lemma tail_rank (Φ : GS h (n+1)) : finrank ℂ (backs Φ) = finrank ℂ (B Φ.val) := by
  rw [← tail_space]
  exact ((backs Φ).equivMapOfInjective _ (GroundSpace1DOpenQ h n).subtype_injective).finrank_eq

lemma head_nested {Φ : GS h (n+1)} (he : fronts Φ ≤ backs Φ) : QEnd.F Φ.val ≤ B Φ.val := by
  rw [← head_space,← tail_space]
  exact Submodule.map_mono he

lemma tail_nested {Φ : GS h (n+1)} (he : backs Φ ≤ fronts Φ) : B Φ.val ≤ QEnd.F Φ.val := by
  rw [← head_space,← tail_space]
  exact Submodule.map_mono he

lemma thin_head {Φ : GS h (n+1)} (hd : finrank ℂ (fronts Φ) ≤ 2) :
    ∃ z, z ≠ 0 ∧ Φ ∈ D h (n+1) z := by
  have hr := LinearMap.finrank_range_add_finrank_ker (headCut Φ)
  rw [finrank_fin_fun] at hr
  unfold fronts at hd
  obtain ⟨z,hz,hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank ℂ (LinearMap.ker (headCut Φ))))
  exact ⟨z,hz',LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hz)⟩

lemma nested_small (A : FinCase h) (hl : 6 ≤ n) {Φ : GS h (n+2)} (hn : Φ ≠ 0)
    (he : fronts Φ ≤ backs Φ) (hd : finrank ℂ (fronts Φ) ≤ 2) : False := by
  obtain ⟨z,hz,hz'⟩ := thin_head hd
  have hf : support Φ.val 0 ≤ pencil h z := by
    rw [QEnd.support,Submodule.span_le]
    rintro _ ⟨s,rfl⟩
    change atPair 0 s Φ.val ∈ _
    rw [← firstPair_eq]
    exact D_first_pair hz' _
  let g := opOfSubspace (pencil h z)
  have hk : opKerQ g = pencil h z := opKerQ_opOfSubspace _
  have hg : opKerQ g ≤ opKerQ h := by rw [hk,pencil_eq_first]; exact inf_le_left
  have hs : IsFF1DOpenQ g (n+2) := by
    refine ⟨Φ.val,fun h₀ => hn (Subtype.ext h₀),gs_of_support ?_⟩
    intro j hj
    rw [hk]
    exact (nested_first (head_nested he) j (by omega)).trans hf
  have hk' : finrank ℂ (opKerQ g) ≤ 4 := by
    rw [hk,← pencil_finrank]
    exact A.pair_upper hz
  have hh := finrank_opKerQ_add_rowSpaceQ g
  have hr : 4 ≤ finrank ℂ (rowSpaceQ g) := by omega
  have hall := qutrit_rank_ge_four_1d_open_cutoff_upper g hr (isFF1DOpenQ_mono (by omega) hs)
  exact A.finite fun L => isFF1DOpenQ_of_opKerQ_le hg (hall L)

lemma tail_two (hp : NoPred h) (H : NoPath h (n+1)) {Φ : GS h (n+1)} (hn : Φ ≠ 0) :
    2 ≤ finrank ℂ (backs Φ) := by
  rw [tail_rank]
  obtain ⟨s,hs⟩ := exists_nonzero_config (show Φ.val ≠ 0 from fun he => hn (Subtype.ext he))
  exact le_of_not_gt fun he => H (pathOfSplit hp Φ.property hs (by omega))

lemma head_two (hs : NoSucc h) (H : NoPath (revOp h) (n+1)) {Φ : GS h (n+1)} (hn : Φ ≠ 0) :
    2 ≤ finrank ℂ (fronts Φ) := by
  rw [head_rank]
  obtain ⟨s,h₀⟩ := exists_nonzero_config (reverseWord_ne (show Φ.val ≠ 0 from
    fun he => hn (Subtype.ext he)))
  exact le_of_not_gt fun he => H (pathOfSplit ((noPred_rev h).mpr hs) (rev_mem_gs_b4 Φ.property)
    h₀ ((rank_back_rev Φ.val).trans (by omega)))

theorem last_three (A : FinCase h) (hp : NoPred h) (hl : 14 ≤ n+2)
    (hf : IsFF1DOpenQ h (n+2)) : 3 ≤ hilb h (n+1) := by
  obtain ⟨ψ,hψ,hm⟩ := hf
  let Φ : GS h (n+2) := ⟨ψ,hm⟩
  have hn : Φ ≠ 0 := fun he => hψ (congrArg Subtype.val he)
  have ht := tail_two hp ((A.no_path_fourteen hp).later hl) hn
  by_contra! he
  have hs : backs Φ = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top]
    exact le_antisymm (Submodule.finrank_le _) ((Nat.le_of_lt_succ he).trans ht)
  exact nested_small A (by omega) hn (by rw [hs]; exact le_top)
    ((Submodule.finrank_le _).trans (Nat.le_of_lt_succ he))


lemma last_three_sub (A : FinCase h) (hp : NoPred h) (hl : 14 ≤ n)
    (hf : IsFF1DOpenQ h n) : 3 ≤ hilb h (n-1) := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  exact last_three A hp hl hf

theorem terminal_planes (A : FinCase h) (hp : NoPred h) (hl : 14 ≤ n+2)
    {Φ : GS h (n+2)} (hn : Φ ≠ 0) (hd : hilb h (n+1) = 3) (he : hilb h n ≤ 5) :
    finrank ℂ (backs Φ) = 2 ∧ ¬ fronts Φ ≤ backs Φ ∧ ¬ backs Φ ≤ fronts Φ ∧
    finrank ℂ (fronts Φ) ≤ 2 := by
  have hx := tail_two hp ((A.no_path_fourteen hp).later hl) hn
  have hi : ¬ (QEnd.F Φ.val ≤ B Φ.val ∨ B Φ.val ≤ QEnd.F Φ.val) :=
    fun ht => A.finite (ff_nested_five Φ.property (fun hh => hn (Subtype.ext hh)) ht (by omega) he)
  have h₁ : ¬ fronts Φ ≤ backs Φ := fun hh => hi (Or.inl (head_nested hh))
  have h₂ : ¬ backs Φ ≤ fronts Φ := fun hh => hi (Or.inr (tail_nested hh))
  have h₃ := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (show backs Φ ≠ ⊤ from fun hh => h₁ (by rw [hh]; exact le_top)))
  have h₄ := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (show fronts Φ ≠ ⊤ from fun hh => h₂ (by rw [hh]; exact le_top)))
  change finrank ℂ (GS h (n+1)) = 3 at hd
  rw [finrank_top,hd] at h₃ h₄
  exact ⟨by omega,h₁,h₂,by omega⟩

end
end G10
end QR3
end PU2
