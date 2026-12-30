module

public import PU2.QutritRank4TheoryPart3

@[expose] public section


/-!
# Edge ranks and the high cubic stratum for a five-dimensional qutrit kernel

For a product edge from u to v, the first contraction of a dual cubic
at u has zero left evaluation at v. Evaluation at the other end of the
cubic commutes with this contraction. Rank-nullity now compares the two
outgoing ranks. The argument up to the qutrit application works for all d.
-/

namespace PU2

open scoped BigOperators Matrix

noncomputable section

namespace EdgeRank

variable {d : ℕ}

/-- Evaluation of the first factor of a relation, with bilinear pairing. -/
def left (R : Submodule ℂ (TwoQudit d)) (u : Qudit d) : R →ₗ[ℂ] Qudit d where
  toFun M b := ∑ a : Fin d, u a * M.val (a,b)
  map_add' M N := by
    ext b
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r M := by
    ext b
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

/-- Evaluation of the second factor of a relation. -/
def right (R : Submodule ℂ (TwoQudit d)) (v : Qudit d) : R →ₗ[ℂ] Qudit d where
  toFun M a := ∑ b : Fin d, M.val (a,b) * v b
  map_add' M N := by
    ext a
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r M := by
    ext a
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

lemma left_apply (R : Submodule ℂ (TwoQudit d)) (u : Qudit d) (M : R) (b : Fin d) :
    left R u M b = ∑ a : Fin d, u a * M.val (a,b) := rfl

lemma right_apply (R : Submodule ℂ (TwoQudit d)) (v : Qudit d) (M : R) (a : Fin d) :
    right R v M a = ∑ b : Fin d, M.val (a,b) * v b := rfl

lemma pair_left (R : Submodule ℂ (TwoQudit d)) (u v : Qudit d) (M : R) :
    v ⬝ᵥ left R u M = M.val ⬝ᵥ tensorVecQ u v := by
  simp only [dotProduct, left_apply, tensorVecQ, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma pair_right (R : Submodule ℂ (TwoQudit d)) (u v : Qudit d) (M : R) :
    u ⬝ᵥ right R v M = M.val ⬝ᵥ tensorVecQ u v := by
  simp only [dotProduct, right_apply, tensorVecQ, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A vector annihilating an entire subspace in the bilinear pairing. -/
lemma exists_annihilator (S : Submodule ℂ (Qudit d)) (hS : Module.finrank ℂ S < d) :
    ∃ v : Qudit d, v ≠ 0 ∧ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  let ev : Qudit d →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
    { toFun := fun v =>
        { toFun := fun w => v ⬝ᵥ w.val
          map_add' := fun _ _ => dotProduct_add _ _ _
          map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_dotProduct]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_dotProduct] }
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker ev) := by
    have e := LinearMap.finrank_range_add_finrank_ker ev
    have f := Submodule.finrank_le (LinearMap.range ev)
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at f
    have g : Module.finrank ℂ (Qudit d) = d := Module.finrank_fin_fun ℂ
    rw [g] at e
    omega
  rw [Module.finrank_pos_iff] at hpos
  obtain ⟨⟨v,hv⟩,hn⟩ := exists_ne (0 : LinearMap.ker ev)
  exact ⟨v, fun he => hn (Subtype.ext he), fun w hw => LinearMap.congr_fun hv ⟨w,hw⟩⟩

/-- A deficient outgoing evaluation gives a successor. -/
lemma exists_successor (h : TwoQuditOp d) (u : Qudit d)
    (hlt : Module.finrank ℂ (LinearMap.range (left (rowSpaceQ h) u)) < d) :
    ∃ v : Qudit d, v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h := by
  obtain ⟨v,hv,hann⟩ := exists_annihilator _ hlt
  refine ⟨v,hv,(mem_opKerQ_iff_forall_rowSpaceQ h _).mpr ?_⟩
  intro M hM
  rw [← pair_left (rowSpaceQ h) u v ⟨M,hM⟩]
  exact hann _ (LinearMap.mem_range_self _ _)

/-- A deficient incoming evaluation gives a predecessor. -/
lemma exists_predecessor (h : TwoQuditOp d) (v : Qudit d)
    (hlt : Module.finrank ℂ (LinearMap.range (right (rowSpaceQ h) v)) < d) :
    ∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h := by
  obtain ⟨u,hu,hann⟩ := exists_annihilator _ hlt
  refine ⟨u,hu,(mem_opKerQ_iff_forall_rowSpaceQ h _).mpr ?_⟩
  intro M hM
  rw [← pair_right (rowSpaceQ h) u v ⟨M,hM⟩]
  exact hann _ (LinearMap.mem_range_self _ _)

/-- The first contraction of a dual cubic, retaining the last two sites. -/
def first (h : TwoQuditOp d) (u : Qudit d) :
    GroundSpace1DOpenQ (koszulDualOp h) 3 →ₗ[ℂ] rowSpaceQ h where
  toFun Φ := ⟨fun p => ∑ a : Fin d, u a * Φ.val ![a,p.1,p.2], by
    have hf : (fun p : Fin d × Fin d => ∑ a : Fin d, u a * Φ.val ![a,p.1,p.2]) =
        ∑ a : Fin d, u a • (fun p : Fin d × Fin d => Φ.val ![a,p.1,p.2]) := by
      ext p
      simp [Finset.sum_apply]
    rw [hf, ← opKerQ_koszulDualOp]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (sliceSpanR3_le_opKerQ _ (Submodule.subset_span ⟨Φ.val, Φ.2, a, rfl⟩))⟩
  map_add' _ _ := Subtype.ext (by ext p; simp [mul_add, Finset.sum_add_distrib])
  map_smul' r _ := Subtype.ext (by
    ext p
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring)

/-- The last contraction of a dual cubic, retaining the first two sites. -/
def last (h : TwoQuditOp d) (z : Qudit d) :
    GroundSpace1DOpenQ (koszulDualOp h) 3 →ₗ[ℂ] rowSpaceQ h where
  toFun Φ := ⟨fun p => ∑ c : Fin d, z c * Φ.val ![p.1,p.2,c], by
    have hf : (fun p : Fin d × Fin d => ∑ c : Fin d, z c * Φ.val ![p.1,p.2,c]) =
        ∑ c : Fin d, z c • (fun p : Fin d × Fin d => Φ.val ![p.1,p.2,c]) := by
      ext p
      simp [Finset.sum_apply]
    rw [hf, ← opKerQ_koszulDualOp]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _
      (sliceSpanL3_le_opKerQ _ (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩))⟩
  map_add' _ _ := Subtype.ext (by ext p; simp [mul_add, Finset.sum_add_distrib])
  map_smul' r _ := Subtype.ext (by
    ext p
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring)

lemma first_apply (h : TwoQuditOp d) (u : Qudit d)
    (Φ : GroundSpace1DOpenQ (koszulDualOp h) 3) (p : Fin d × Fin d) :
    (first h u Φ).val p = ∑ a : Fin d, u a * Φ.val ![a,p.1,p.2] := rfl

lemma last_apply (h : TwoQuditOp d) (z : Qudit d)
    (Φ : GroundSpace1DOpenQ (koszulDualOp h) 3) (p : Fin d × Fin d) :
    (last h z Φ).val p = ∑ c : Fin d, z c * Φ.val ![p.1,p.2,c] := rfl

lemma commute (h : TwoQuditOp d) (u z : Qudit d)
    (Φ : GroundSpace1DOpenQ (koszulDualOp h) 3) :
    left (rowSpaceQ h) u (last h z Φ) = right (rowSpaceQ h) z (first h u Φ) := by
  ext b
  simp only [left_apply, right_apply, first_apply, last_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

/-- The edge inclusion before making any surjectivity assumption. -/
theorem first_range_le (h : TwoQuditOp d) {u v : Qudit d}
    (huv : tensorVecQ u v ∈ opKerQ h) :
    LinearMap.range (first h u) ≤ LinearMap.ker (left (rowSpaceQ h) v) := by
  rintro _ ⟨Φ,rfl⟩
  rw [LinearMap.mem_ker]
  ext c
  let M : TwoQudit d := fun p => Φ.val ![p.1,p.2,c]
  have hM : M ∈ rowSpaceQ h := by
    rw [← opKerQ_koszulDualOp]
    exact sliceSpanL3_le_opKerQ _ (Submodule.subset_span ⟨Φ.val,Φ.2,c,rfl⟩)
  have eq := (mem_opKerQ_iff_forall_rowSpaceQ h _).mp huv M hM
  rw [← pair_left (rowSpaceQ h) u v ⟨M,hM⟩] at eq
  simpa only [dotProduct, left_apply, first_apply, M, Pi.zero_apply] using eq

/-- The reverse inclusion, in the sense of reversing the chain. -/
theorem last_range_le (h : TwoQuditOp d) {u v : Qudit d}
    (huv : tensorVecQ u v ∈ opKerQ h) :
    LinearMap.range (last h v) ≤ LinearMap.ker (right (rowSpaceQ h) u) := by
  rintro _ ⟨Φ,rfl⟩
  rw [LinearMap.mem_ker]
  ext a
  let M : TwoQudit d := fun p => Φ.val ![a,p.1,p.2]
  have hM : M ∈ rowSpaceQ h := by
    rw [← opKerQ_koszulDualOp]
    exact sliceSpanR3_le_opKerQ _ (Submodule.subset_span ⟨Φ.val,Φ.2,a,rfl⟩)
  have eq := (mem_opKerQ_iff_forall_rowSpaceQ h _).mp huv M hM
  rw [← pair_right (rowSpaceQ h) u v ⟨M,hM⟩] at eq
  simp only [dotProduct, right_apply, M] at eq
  simpa only [right_apply, last_apply, Pi.zero_apply, mul_comm] using eq

/-- On every product edge the two outgoing ranks add up to at most the
relation dimension if some last contraction of the dual cubic is onto. -/
theorem edge_inequality (h : TwoQuditOp d) {z u v : Qudit d}
    (hs : Function.Surjective (last h z)) (huv : tensorVecQ u v ∈ opKerQ h) :
    Module.finrank ℂ (LinearMap.range (left (rowSpaceQ h) u)) +
      Module.finrank ℂ (LinearMap.range (left (rowSpaceQ h) v)) ≤
        Module.finrank ℂ (rowSpaceQ h) := by
  let F := first h u
  let G := right (rowSpaceQ h) z
  have hle : LinearMap.range (left (rowSpaceQ h) u) ≤
      LinearMap.range (G.comp (LinearMap.range F).subtype) := by
    rintro _ ⟨M,rfl⟩
    obtain ⟨Φ,rfl⟩ := hs M
    exact ⟨⟨F Φ, LinearMap.mem_range_self _ _⟩, (commute h u z Φ).symm⟩
  have h₁ := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le _)
  have h₂ := Submodule.finrank_mono (first_range_le h huv)
  have h₃ := LinearMap.finrank_range_add_finrank_ker (left (rowSpaceQ h) v)
  change Module.finrank ℂ (LinearMap.range (left (rowSpaceQ h) u)) ≤
    Module.finrank ℂ (LinearMap.range (first h u)) at h₁
  omega

/-- The reversed inequality requires a first contraction instead. -/
theorem edge_inequality_rev (h : TwoQuditOp d) {z u v : Qudit d}
    (hs : Function.Surjective (first h z)) (huv : tensorVecQ u v ∈ opKerQ h) :
    Module.finrank ℂ (LinearMap.range (right (rowSpaceQ h) u)) +
      Module.finrank ℂ (LinearMap.range (right (rowSpaceQ h) v)) ≤
        Module.finrank ℂ (rowSpaceQ h) := by
  let F := last h v
  let G := left (rowSpaceQ h) z
  have hle : LinearMap.range (right (rowSpaceQ h) v) ≤
      LinearMap.range (G.comp (LinearMap.range F).subtype) := by
    rintro _ ⟨M,rfl⟩
    obtain ⟨Φ,rfl⟩ := hs M
    exact ⟨⟨F Φ, LinearMap.mem_range_self _ _⟩, commute h z v Φ⟩
  have h₁ := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le _)
  have h₂ := Submodule.finrank_mono (last_range_le h huv)
  have h₃ := LinearMap.finrank_range_add_finrank_ker (right (rowSpaceQ h) u)
  change Module.finrank ℂ (LinearMap.range (right (rowSpaceQ h) v)) ≤
    Module.finrank ℂ (LinearMap.range (last h v)) at h₁
  omega

/-- A uniform lower bound on the first rank propagates any one edge
provided the relation dimension is small enough. -/
theorem ff_of_last_surjective (h : TwoQuditOp d) (k : ℕ)
    (hedge : ∃ u v : Qudit d, u ≠ 0 ∧ v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h)
    (hlow : ∀ u : Qudit d, u ≠ 0 →
        k ≤ Module.finrank ℂ (LinearMap.range (left (rowSpaceQ h) u)))
    (hdim : Module.finrank ℂ (rowSpaceQ h) < k + d)
    {z : Qudit d} (hs : Function.Surjective (last h z)) :
    ∀ L, IsFF1DOpenQ h L := by
  let S : Set (Qudit d × Qudit d) :=
    {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ tensorVecQ p.1 p.2 ∈ opKerQ h}
  obtain ⟨u,v,hu,hv,hk⟩ := hedge
  refine segre_self_proj_ff h S ⟨(u,v),hu,hv,hk⟩ (fun _ hp => ⟨hp.1,hp.2.1⟩)
    (fun _ hp => hp.2.2) ?_
  rintro ⟨a,b⟩ ⟨ha,hb,hab⟩
  have h₁ := hlow a ha
  have h₂ := edge_inequality h hs (u := a) (v := b) hab
  obtain ⟨c,hc,hbc⟩ := exists_successor h b (by omega)
  exact ⟨c,hb,hc,hbc⟩

lemma surjective_last_of_not_rightSing3 (h : TwoQuditOp 3)
    (hr : ¬ RightSing3 (koszulDualOp h))
    (hdim : Module.finrank ℂ (rowSpaceQ h) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3)) :
    ∃ z, Function.Surjective (last h z) := by
  simp only [RightSing3, not_forall, not_exists, not_and] at hr
  obtain ⟨z,hz⟩ := hr
  have hinj : Function.Injective (last h z) := by
    rw [injective_iff_map_eq_zero]
    intro Φ he
    by_contra hn
    exact hz Φ.val Φ.2 (fun h0 => hn (Subtype.ext h0)) (congr_arg Subtype.val he)
  refine ⟨z,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj hinj]
  exact le_antisymm (by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_le _) hdim

end EdgeRank

/-- For rank four in local dimension three, every cubic dimension
at least seven forces open-chain frustration freeness at all lengths. -/
theorem qutrit_dimK_five_g3_ge_seven_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hg3 : 7 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    ∀ L, IsFF1DOpenQ h L := by
  have hsum := finrank_opKerQ_add_rowSpaceQ h
  have hd := finrank_g3_eq_three_add_dual h hdimK
  by_cases hs : RightSing3 (koszulDualOp h)
  · obtain ⟨u,v,hu,hv,h₁,h₂⟩ :=
      qutrit_dimK_five_g3_ge_seven_oneSing_period2 h hdimK hg3 (Or.inr hs)
    exact (checkerboard_1d_ff hu hv h₁ h₂).1
  obtain ⟨z,hz⟩ := EdgeRank.surjective_last_of_not_rightSing3 h hs (by omega)
  by_contra hn
  apply hn
  refine EdgeRank.ff_of_last_surjective h 2
    (exists_rankOne_of_dimKer_gt (by decide) h (by omega)) ?_ (by omega) hz
  intro u hu
  change 2 ≤ Module.finrank ℂ (leftSliceSubspace (rowSpaceQ h) u)
  by_contra! hsmall
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ :=
    qutrit_dimK_five_g3_ge_seven_minrc_le_one_period2 h hdimK hg3
      ⟨u,hu,Or.inr (by omega)⟩
  exact hn (checkerboard_1d_ff ha hb h₁ h₂).1

/-- After the verified low-degree closures and the edge argument, the only
possible finite obstruction surviving six sites has cubic dimension 4, 5 or 6. -/
theorem qutrit_rank_four_cubic_window (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hff : IsFF1DOpenQ h 6) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3) ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 6 := by
  have hle := (qutrit_rank_four_cutoff_reduction h hdimK hff hn).1.1
  refine ⟨hle, ?_⟩
  by_contra! hgt
  exact hn (qutrit_dimK_five_g3_ge_seven_ff h hdimK (by omega))

end

end PU2
