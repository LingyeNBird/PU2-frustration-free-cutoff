module

public import PU2.QutritRank3BranchHeight

@[expose] public section


/-!
# The extremal tail profiles in the nine stratum

A common line of sources has an image line. If that line contains
only finitely many internal points, it cannot itself be a line of
sources. This sharpens the one-line estimate by two. The resulting
twelve-site path exclusion makes the equality case of the tail count
available in both orientations. It determines both endpoint planes
up to their incidence inside the three-dimensional penultimate space.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

lemma Sends.image_not_sources (S : Sends h z w) (hp : NoPred h)
    (hb : Bound (fun v => ev w v = 0 ∧ Mid h v) n) : ¬ SourcesOn h w := by
  intro hs
  apply (Plane.mk _ (plane_dim S.nz)).not_few
  apply (hb.from_targets hp).few.mono
  intro u hu hm
  have hz := LinearMap.mem_ker.mp hm
  obtain ⟨v,hv,he⟩ := S.sources _ hz
  have hw := S.send u v hu hz he
  exact ⟨v,hv,⟨hw,hs v hw,u,hu,he⟩,he⟩

theorem OneLine.no_path_eleven (L : OneLine h z) (F : FinCase h) (H : NoProducts h)
    (hp : NoPred h) : NoPath h 11 := by
  obtain ⟨hz,hs,hb⟩ := L
  obtain ⟨w,S⟩ := H.line_image F hp hz hs
  have hi := Bound.intersection (li_of_ne_ray hz S.nw (S.distinct F))
  have hn : ¬ SourcesOn h w := by
    apply S.image_not_sources hp (n := 5)
    apply (hi.union hb).mono
    rintro v _ ⟨hw,hv⟩
    by_cases he : ev z v = 0
    · exact Or.inl ⟨he,hw⟩
    exact Or.inr ⟨hv,he⟩
  have hh : Bound (fun v => ev w v = 0 ∧ Mid h v) 3 :=
    (F.source_line S.nw hn).mono fun _ _ hv => ⟨hv.1,hv.2.1⟩
  apply bounded_one F (m := 7)
  apply ((S.pull hp hh).union hb).mono
  intro v _ hv
  by_cases he : ev z v = 0
  · exact Or.inl ⟨he,hv⟩
  exact Or.inr ⟨hv.1,he⟩

theorem Nine.no_path_twelve (F : Nine h) (hp : NoPred h) : NoPath h 12 := by
  by_cases hs : NoSucc h
  · by_cases he : ∃ a b, Factor h a b
    · obtain ⟨_,_,H⟩ := he
      exact (H.no_path_ten F hp).later (by decide)
    have H := F.toFinCase.no_products he
    rcases H.middle_cases F.toFinCase hp hs with hb | ⟨_,L⟩ | ⟨_,_,L⟩
    · exact path_middle_bound F.toFinCase hb
    · exact (L.no_path_eleven F.toFinCase H hp).later (by decide)
    · exact L.no_path F.toFinCase H hp
  exact (F.branched_no_path hp hs).later (by decide)

lemma Nine.guard_twelve (F : Nine h) (hp : NoPred h) (hl : IsFF1DOpenQ h 12) :
    EndGuard h 12 := by
  intro h₂
  by_contra! h₅
  obtain ⟨p⟩ := path_of_small_tail hp F.finite (by decide) hl h₂ (by omega)
  exact F.no_path_twelve hp p

theorem Nine.test_twelve (F : Nine h) (hs : NoSucc h)
    (hm : 2 ≤ m) (hd : dim h m = 0) (hle : m+3 ≤ 12)
    (ht : hilb h m < 2 * (12-m) ∨ hilb h (m+1) ≤ 2 * (12-m) - 2) :
    ¬ IsFF1DOpenQ h 12 :=
  cutoff_test F.toFinCase hs hm hd hle (by decide)
    (F.reverse.no_path_twelve ((noPred_rev h).mpr hs)) ht

lemma Nine.twelve_tail (F : Nine h) (hp : NoPred h) (hs : NoSucc h)
    (hf : IsFF1DOpenQ h 12) :
    ∀ i, 6 < i → i ≤ 12 → hilb h i = 2 * (12-i) + 1 := by
  have H : Last h 12 := ⟨hf,F.thirteen hp hs⟩
  have T := F.count hp H (F.guard_twelve hp hf) le_rfl (by decide)
    (no_later_of_no_succ hs (by decide) (F.bounds hp).d6)
  exact (F.equal_cost hp T (by decide)).2.2

theorem Nine.profile_thirteen (F : Nine h) (hp : NoPred h) (hs : NoSucc h)
    (hf : IsFF1DOpenQ h 12) :
    hilb h 4 = 11 ∧ hilb h 5 = 12 ∧ hilb h 6 = 12 ∧
    dim h 4 = 2 ∧ dim h 5 = 1 ∧ dim h 6 = 0 ∧
    dim (revOp h) 4 = 2 ∧ dim (revOp h) 5 = 1 ∧ dim (revOp h) 6 = 0 ∧
    diff h 6 = 1 ∧ (∀ i, 7 ≤ i → i ≤ 11 → diff h i = 2) ∧ diff h 12 = 1 := by
  have H : Last h 12 := ⟨hf,F.thirteen hp hs⟩
  have G := F.guard_twelve hp hf
  obtain ⟨u,v,w,a,b,c,ht⟩ := F.last_twelve hp hs H G
  obtain ⟨_,_,_,d,e,f,_⟩ := F.reverse.last_twelve ((noPred_rev h).mpr hs)
    ((noSucc_rev h).mpr hp) H.reverse (guard_reverse.mpr G)
  exact ⟨u,v,w,a,b,c,d,e,f,ht⟩

theorem Nine.profile_sixteen (F : Nine h) (hp : NoPred h) (hf : IsFF1DOpenQ h 15) :
    hilb h 4 = 11 ∧ hilb h 5 = 12 ∧ hilb h 6 = 12 ∧
    dim h 4 = 2 ∧ dim h 5 = 1 ∧
    (∀ i, 6 ≤ i → i ≤ 12 → diff h i = 1) ∧
    diff h 13 = 2 ∧ diff h 14 = 2 ∧ diff h 15 = 1 ∧
    ∃ a : V, a ≠ 0 ∧ Branches h a ∧ Starts (revOp h) 5 a := by
  have H : Last h 15 := ⟨hf,F.sixteen hp⟩
  exact F.last_fifteen hp (F.height hp) H (F.guard hp H (by decide))

open QEnd

lemma back_reverse (ψ : QState 3 (Fin (n+1))) (i : Fin 3) :
    back (reverseWord ψ) i = reverseWord (front ψ i) := by
  funext s
  simp only [back,front,reverseWord,rev_snoc]

lemma rank_back_rev (ψ : QState 3 (Fin (n+1))) :
    Module.finrank ℂ (B (reverseWord ψ)) ≤ Module.finrank ℂ (QEnd.F ψ) := by
  let T : QState 3 (Fin n) →ₗ[ℂ] QState 3 (Fin n) :=
    { toFun := reverseWord
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : B (reverseWord ψ) ≤ (QEnd.F ψ).map T := by
    rw [B,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Submodule.subset_span ⟨i,rfl⟩,(back_reverse ψ i).symm⟩
  exact (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le _ _)

/-- The end spans of every nonzero last tensor in the unbranched
thirteen profile are two distinct planes in the same three-space. -/
theorem Nine.end_planes (F : Nine h) (hp : NoPred h) (hs : NoSucc h)
    {ψ : QState 3 (Fin 12)} (hψ : ψ ∈ GroundSpace1DOpenQ h 12) (hne : ψ ≠ 0) :
    Module.finrank ℂ (QEnd.F ψ) = 2 ∧ Module.finrank ℂ (B ψ) = 2 ∧
    QEnd.F ψ ≠ B ψ ∧ QEnd.F ψ ⊔ B ψ = GroundSpace1DOpenQ h 11 ∧
    Module.finrank ℂ ↥(QEnd.F ψ ⊓ B ψ) = 1 := by
  have hh := F.twelve_tail hp hs ⟨ψ,hne,hψ⟩
  have hu : Module.finrank ℂ (GroundSpace1DOpenQ h 11) = 3 := hh 11 (by decide) (by decide)
  have ha : ¬ (QEnd.F ψ ≤ B ψ ∨ B ψ ≤ QEnd.F ψ) :=
    fun he => F.finite (ff_nested_five hψ hne he (by decide) (hh 10 (by decide) (by decide)).le)
  have h₁ : QEnd.F ψ < GroundSpace1DOpenQ h 11 :=
    lt_of_le_of_ne (F_le hψ) (fun he => ha (Or.inr (he.symm ▸ B_le hψ)))
  have h₂ : B ψ < GroundSpace1DOpenQ h 11 :=
    lt_of_le_of_ne (B_le hψ) (fun he => ha (Or.inl (he.symm ▸ F_le hψ)))
  have h₃ := Submodule.finrank_lt_finrank_of_lt h₁
  have h₄ := Submodule.finrank_lt_finrank_of_lt h₂
  have h₅ : ¬ Module.finrank ℂ (B ψ) ≤ 1 := by
    obtain ⟨s,h₀⟩ := exists_nonzero_config hne
    exact fun hd => F.no_path_twelve hp (pathOfSplit hp hψ h₀ hd)
  have h₆ : ¬ Module.finrank ℂ (QEnd.F ψ) ≤ 1 := by
    have hp' := (noPred_rev h).mpr hs
    obtain ⟨s,h₀⟩ := exists_nonzero_config (reverseWord_ne hne)
    exact fun hd => F.reverse.no_path_twelve hp'
      (pathOfSplit hp' (rev_mem_gs_b4 hψ) h₀ ((rank_back_rev ψ).trans hd))
  have hlt : QEnd.F ψ < QEnd.F ψ ⊔ B ψ :=
    lt_of_le_of_ne le_sup_left (fun he => ha (Or.inr (he.symm ▸ le_sup_right)))
  have hn := Submodule.finrank_lt_finrank_of_lt hlt
  have hsup : QEnd.F ψ ⊔ B ψ = GroundSpace1DOpenQ h 11 := by
    have he := sup_le (F_le hψ) (B_le hψ)
    have hl := Submodule.finrank_mono he
    exact Submodule.eq_of_le_of_finrank_eq he (by omega)
  have hi := Submodule.finrank_sup_add_finrank_inf_eq (QEnd.F ψ) (B ψ)
  rw [hsup] at hi
  exact ⟨by omega,by omega,fun he => ha (Or.inl he.le),hsup,by omega⟩

end
end QR3
end PU2
