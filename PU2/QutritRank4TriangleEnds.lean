module

public import PU2.QutritRank4TriangleChoice

@[expose] public section


/-!
# Two-sided tests at an incident triangle

If both fourth boundaries survived, the two end paths would give three
independent pairs on the plane spanned by a and b. For the cubic
dimension, count the first, middle and last rows successively. When
the first-column image differs from Y, the contributions at a and t
are at most two and one. An additional full projection then bounds
the total by five.
-/

namespace PU2
namespace QBranch
namespace Balanced
open QFront QBoundary
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3}

lemma no_small_ends (D : Balanced h) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h)
    (P : Plane) (ha : D.a ∈ P.space) (hb : D.b ∈ P.space)
    (h₁ : u ∈ P.space) (h₂ : v ∈ P.space) : False := by
  let S := opKerQ h ⊓ tensorSubspace P.space P.space
  have h₁' : tensorVecQ u D.a ∈ S := ⟨he,tensor_mem h₁ ha⟩
  have h₂' : tensorVecQ D.a D.b ∈ S := ⟨D.e_ab,tensor_mem ha hb⟩
  have h₃' : tensorVecQ D.b v ∈ S := ⟨hf,tensor_mem hb h₂⟩
  have hl := triple_products (D.before_li hu he) D.basis3.ac D.basis3.ac hv
  exact (by decide : ¬ 3 ≤ 2) ((rank_of_triple hl h₁' h₂' h₃').trans
    (binary_kernel_bound D.hn _ P.rank))

theorem boundary_either (D : Balanced h) : EitherZero h 4 := by
  by_cases h₁ : dim h 4 = 0
  · exact Or.inl h₁
  by_cases h₂ : dim (revOp h) 4 = 0
  · exact Or.inr h₂
  obtain ⟨v,w,hv,hw,hf,hg⟩ := D.path_of_nonzero h₁
  obtain ⟨u,r,hu,hr,he,hh⟩ := D.reverse_path h₂
  let P := Plane.through D.basis3.ac
  exact (D.no_small_ends hu hv he hf P (Plane.through_left D.basis3.ac)
    (Plane.through_right D.basis3.ac) (D.in_ab_of_tau_zero (D.long_start_zero hu hv hr he hf hh))
    (D.in_ab_of_tau_zero (D.long_end_zero hu hv hw he hf hg))).elim

lemma cubic_of_eight (D : Balanced h) (hf : IsFF1DOpenQ h 8) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 :=
  (cubic_six_of_either h D.hk D.boundary_either hf D.hn).1

lemma fourth_of_eight (D : Balanced h) (hf : IsFF1DOpenQ h 8) :
    5 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4) :=
  (cubic_six_of_either h D.hk D.boundary_either hf D.hn).2.1

lemma no_seven_four (D : Balanced h)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4) :
    ¬ IsFF1DOpenQ h 7 := fun hf => D.hn (four_of_either h hg D.boundary_either hf)

lemma alpha_image (D : Balanced h) (he : D.A ≠ D.Y) :
    QFront.image h D.α = ⊤ := by
  have ha : ev D.α D.a ≠ 0 := by rw [D.αa]; exact one_ne_zero
  rcases pair_image_or_full D.T.P ha with hs|hs
  · exfalso
    apply he
    have hle : D.A ≤ D.Y := by
      rintro _ ⟨M,hm,rfl⟩
      change lastEval D.α M ∈ D.Y
      rw [← D.zeroA,ev_swap_pair,D.zeroA]
      change QFront.image h D.α = D.Y at hs
      exact (show firstEval D.α M ∈ D.Y from hs ▸ image_contains h D.α hm)
    exact Submodule.eq_of_le_of_finrank_eq hle (D.a_rank.trans D.y_rank.symm)
  · exact hs

lemma Y_pairs (D : Balanced h) (he : D.A ≠ D.Y) :
    Module.finrank ℂ (restrictFirst h 2 D.Y) = 2 := by
  have h₁ := D.alpha_image he
  have hr := left_plus_image h D.α
  unfold QFront.image at h₁
  rw [h₁,finrank_top,Module.finrank_fin_fun,D.hk] at hr
  rw [D.y_ker,restrict_dim_two]
  exact (show ∀ i : ℕ, 3+i = 5 → i = 2 by omega) _ hr

lemma beta_tau_li (D : Balanced h) : LinearIndependent ℂ ![D.β,D.τ] := by
  have hh : D.β ≠ 0 := D.S.β_ne
  apply li_of_not_smul hh
  intro c hc
  have h₁ := D.τt
  rw [← hc,ev_comm,map_smul,ev_comm D.t D.β,D.βt,smul_zero] at h₁
  exact zero_ne_one h₁

lemma middle_image (D : Balanced h) {M : Pair} (hm : M ∈ inLeft h D.β) :
    firstEval D.τ M ∈ ray D.b := by
  have hh : M ∈ D.strictPart := D.first_kernel.symm ▸ hm
  apply D.axis_b
  · rw [← ev_swap_pair,D.zero_right hh,map_zero]
  · exact D.zero_mid hh

lemma middle_cut (D : Balanced h) {n : ℕ} {Φ : GroundSpace1DOpenQ h (n+2)}
    (he : Φ ∈ QBoundary.D h (n+2) D.β) :
    cut h (n+1) D.τ Φ ∈ fiber h (n+1) D.b := by
  apply mem_first.mpr
  intro t
  rw [cut_letter]
  apply D.middle_image
  have hh := D_first_pair he t
  rw [pencil_eq_first] at hh
  exact hh

lemma first_cost (D : Balanced h) (n : ℕ) :
    Module.finrank ℂ (QBoundary.D h (n+2) D.β) ≤
      Module.finrank ℂ (fiber h (n+1) D.b) +
      Module.finrank ℂ (fiber h (n+2) D.a) := by
  let U := QBoundary.D h (n+2) D.β
  have h₁ : U.map (cut h (n+1) D.τ) ≤ fiber h (n+1) D.b := by
    rintro _ ⟨Φ,hΦ,rfl⟩
    exact D.middle_cut hΦ
  have h₂ := joint_le_fiber D.ha D.βa D.τa D.beta_tau_li h (n+2)
  rw [← restricted_rank h (n+1) D.β D.τ]
  exact Nat.add_le_add (Submodule.finrank_mono h₁) (Submodule.finrank_mono h₂)

lemma fiber_a (D : Balanced h) (n : ℕ) :
    Module.finrank ℂ (fiber h (n+2) D.a) =
      Module.finrank ℂ (restrictFirst h (n+1) D.Y) := fiber_rank _ _ D.ha

lemma fiber_b_two (D : Balanced h) : Module.finrank ℂ (fiber h 2 D.b) ≤ 1 :=
  ((fiber_rank h 0 D.hb).trans (restrict_one _ _)).le.trans D.b_small

lemma kernel_beta_le_three (D : Balanced h) (ha : D.A ≠ D.Y) :
    Module.finrank ℂ (QBoundary.D h 3 D.β) ≤ 3 := by
  have hh := D.first_cost 1
  rw [D.fiber_a 1,D.Y_pairs ha] at hh
  exact hh.trans (Nat.add_le_add D.fiber_b_two le_rfl)

lemma kernel_beta_le_two (D : Balanced h) (ha : D.A ≠ D.Y) (hb : D.B = D.X) :
    Module.finrank ℂ (QBoundary.D h 3 D.β) ≤ 2 := by
  have hh := D.first_cost 1
  rw [D.fiber_a 1,D.Y_pairs ha,fiber_terminal h D.hb (D.b_terminal hb) 0,finrank_bot,
    zero_add] at hh
  exact hh

theorem mixed_cubic (D : Balanced h) (ha : D.A ≠ D.Y) (hb : D.B = D.X) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5 := by
  have he := cut_growth h 1 D.β
  change _ ≤ Module.finrank ℂ (restrictFirst h 2 D.B) + _ at he
  rw [hb,D.x_ker,restrict_dim_two] at he
  exact he.trans (Nat.add_le_add (D.S.B_two D.rb).le (D.kernel_beta_le_two ha hb))

theorem mixed_cubic_rev (D : Balanced h) (ha : D.A = D.Y) (hb : D.B ≠ D.X) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5 := by
  have hr : D.reverse.A ≠ D.reverse.Y := by rwa [D.reverse_A,D.reverse_Y]
  have hr' : D.reverse.B = D.reverse.X := by rwa [D.reverse_B,D.reverse_X]
  exact (finrank_gs_revOp_b4 h 3).ge.trans (D.reverse.mixed_cubic hr hr')

lemma not_mixed (D : Balanced h) (hg : 6 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    D.A = D.Y ↔ D.B = D.X := by
  constructor
  · intro ha
    by_contra hb
    exact (by decide : ¬ 6 ≤ 5) (hg.trans (D.mixed_cubic_rev ha hb))
  · intro hb
    by_contra ha
    exact (by decide : ¬ 6 ≤ 5) (hg.trans (D.mixed_cubic ha hb))

lemma full_off_B (D : Balanced h) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h)
    (hb : D.b ∉ D.B) (ho : u ∉ D.B) :
    Module.finrank ℂ (restrictFirst h 2 D.B) = 2 := by
  let P : Plane := ⟨D.B,D.b_rank⟩
  obtain ⟨z,_,heq⟩ := P.equation
  change D.B = _ at heq
  have ht : D.t ∉ D.B := by
    intro hh
    have hle : D.X ≤ D.B := by
      intro x hx
      obtain ⟨c,d,rfl⟩ := D.T.X_decomp D.hn hx
      exact D.B.add_mem (D.B.smul_mem _ (D.a_in_B ⟨u,hu,he⟩)) (D.B.smul_mem _ hh)
    have hh' := Submodule.eq_of_le_of_finrank_eq hle (D.x_rank.trans D.b_rank.symm)
    exact (D.after_b hv hf).2.1 (by rw [hh']; exact (D.after_b hv hf).1)
  have hnx : ev z D.t ≠ 0 := fun h0 => ht (heq.symm ▸ LinearMap.mem_ker.mpr h0)
  have hnb : ev z D.b ≠ 0 := fun h0 => hb (heq.symm ▸ LinearMap.mem_ker.mpr h0)
  have hnu : ev z u ≠ 0 := fun h0 => ho (heq.symm ▸ LinearMap.mem_ker.mpr h0)
  have hsub : D.B ≤ QFront.image h z := by
    intro y hy
    obtain ⟨c,d,rfl⟩ := D.ends_B hu hv he hf hy
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (first_eval_image hf hnb))
      (Submodule.smul_mem _ _ (first_eval_image he hnu))
  have hfull := full_of_outside D.b_rank hsub (first_eval_image D.e_tb hnx) hb
  have hr := left_plus_image h z
  unfold QFront.image at hfull
  rw [hfull,finrank_top,Module.finrank_fin_fun,D.hk] at hr
  rw [heq,restrict_dim_two]
  exact (show ∀ i : ℕ, 3+i = 5 → i = 2 by omega) _ hr


lemma overlap_B (D : Balanced h) (hg : 6 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (ha : D.A ≠ D.Y) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h) :
    D.b ∈ D.B ∨ u ∈ D.B := by
  by_contra! hh
  have h₁ := cut_growth h 1 D.β
  change _ ≤ Module.finrank ℂ (restrictFirst h 2 D.B) + _ at h₁
  have h₂ := D.full_off_B hu hv he hf hh.1 hh.2
  exact (by decide : ¬ 6 ≤ 2+3) (hg.trans (h₁.trans
    (Nat.add_le_add h₂.le (D.kernel_beta_le_three ha))))

lemma overlap_A (D : Balanced h) (hg : 6 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (hb : D.B ≠ D.X) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h) :
    D.a ∈ D.A ∨ v ∈ D.A := by
  have hr : D.reverse.A ≠ D.reverse.Y := by rwa [D.reverse_A,D.reverse_Y]
  have hh := D.reverse.overlap_B (hg.trans_eq (finrank_gs_revOp_b4 h 3).symm)
    hr hv hu ((edge_rev h _ _).mpr hf) ((edge_rev h _ _).mpr he)
  rw [D.reverse_B,D.rev_b] at hh
  exact hh

lemma ends_force_equal (D : Balanced h) (hg : 6 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (ha : D.A ≠ D.Y) (hb : D.B ≠ D.X)
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h) :
    D.A = D.B := by
  let P := Plane.mk D.A D.a_rank
  let Q := Plane.mk D.B D.b_rank
  have hua := (D.before_a hu he).1
  have hvb := (D.after_b hv hf).1
  have hab := D.a_in_B ⟨_,hu,he⟩
  have hba := D.b_in_A ⟨_,hv,hf⟩
  rcases D.overlap_B hg ha hu hv he hf with h₁|h₁ <;>
    rcases D.overlap_A hg hb hu hv he hf with h₂|h₂
  · exact P.eq_of_points Q D.basis3.ac h₂ hba hab h₁
  · exact P.eq_of_points Q (edge_li D.hn D.hb hv hf) hba h₂ h₁ hvb
  · exact P.eq_of_points Q (edge_li D.hn hu D.ha he) hua h₂ h₁ hab
  · exact P.eq_of_points Q (D.end_li hu hv he hf) hua h₂ h₁ hvb

/-- Neither mixed image ranks nor edges at both ends can occur at
cubic dimension six. -/
theorem images_six (D : Balanced h) (hg : 6 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    D.A = D.Y ∧ D.B = D.X := by
  by_cases ha : D.A = D.Y
  · exact ⟨ha,(D.not_mixed hg).mp ha⟩
  have hb : D.B ≠ D.X := mt (D.not_mixed hg).mpr ha
  obtain ⟨v,hv,hf⟩ := (D.fresh_or_edge hg).resolve_left hb
  obtain ⟨u,hu,he⟩ := (D.fresh_or_edge_rev hg).resolve_left ha
  have hsame := D.ends_force_equal hg ha hb hu hv he hf
  let P := Plane.mk D.A D.a_rank
  have h₁ : D.a ∈ D.A := hsame.symm ▸ D.a_in_B ⟨_,hu,he⟩
  have h₂ : v ∈ D.A := hsame.symm ▸ (D.after_b hv hf).1
  exact (D.no_small_ends hu hv he hf P h₁ (D.b_in_A ⟨_,hv,hf⟩) (D.before_a hu he).1 h₂).elim

lemma A_of_eight (D : Balanced h) (hf : IsFF1DOpenQ h 8) : D.A = D.Y :=
  (D.images_six (D.cubic_of_eight hf).ge).1

lemma B_of_eight (D : Balanced h) (hf : IsFF1DOpenQ h 8) : D.B = D.X :=
  (D.images_six (D.cubic_of_eight hf).ge).2

lemma no_eight_mixed (D : Balanced h) (ho : D.A ≠ D.Y ∨ D.B ≠ D.X) :
    ¬ IsFF1DOpenQ h 8 := fun hf => ho.elim (fun ha => ha (D.A_of_eight hf))
      (fun hb => hb (D.B_of_eight hf))

lemma no_eight_cubic_le_five (D : Balanced h)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5) : ¬ IsFF1DOpenQ h 8 :=
  fun hf => (by decide : ¬ 6 ≤ 5) ((D.cubic_of_eight hf).ge.trans hg)


lemma alpha_square (D : Balanced h) (he : D.A = D.Y) : Vanishes h D.α D.α := by
  intro M hm
  exact (D.zeroA _).mpr (he ▸ D.column_in hm)

lemma beta_square (D : Balanced h) (he : D.B = D.X) : Vanishes h D.β D.β := by
  intro M hm
  rw [ev_swap_pair]
  exact (D.zeroB _).mpr (he ▸ D.row_in hm)

lemma Y_count (D : Balanced h) (he : D.A = D.Y) (n : ℕ) :
    Module.finrank ℂ (QBoundary.D h (n+1) D.α) + Module.finrank ℂ (QBoundary.D h (n+2) D.α) =
      Module.finrank ℂ (GroundSpace1DOpenQ h (n+2)) :=
  plane_exact D.αa D.y_ker.ge (D.alpha_square he) n

lemma Y_cubic_count (D : Balanced h) (he : D.A = D.Y) :
    3 + Module.finrank ℂ (QBoundary.D h 3 D.α) =
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) :=
  D_three D.αa D.y_ker.ge (D.alpha_square he) D.hk

lemma Y_cubic_le (D : Balanced h) (he : D.A = D.Y) :
    Module.finrank ℂ (QBoundary.D h 3 D.α) ≤ 3 :=
  D_three_le D.αa D.y_ker.ge (D.alpha_square he) D.hk D.hn

end
end Balanced
end QBranch

theorem qutrit_dimK_five_g3_le_four_cutoff_seven (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  obtain ⟨D⟩ := QBranch.Balanced.of_seven hk hn hg hf
  exact D.no_seven_four hg hf

theorem qutrit_dimK_five_g3_le_five_cutoff_eight (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5)
    (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  obtain ⟨D⟩ := QBranch.Balanced.of_eight hk hn hf
  exact D.no_eight_cubic_le_five hg hf

end PU2
