module

public import PU2.QutritRank5PeriodicAlternating

@[expose] public section


/-!
# The invertible alternating family

In the presence of the cubic obstruction the twist must preserve a square
quadratic form. The resulting two-dimensional Clifford realization is
diagonal. In particular a single diagonal component is already a product.
-/
namespace PU2.PeriodicFive

noncomputable section

variable {h : Op}

structure Twist (h : Op) where
  σ : V3 ≃ₗ[ℂ] V3
  l : V3 →ₗ[ℂ] Mat
  inj : Function.Injective l
  sub : ∀ z, l z ∈ opKerQ h
  det : ∀ z x y, pairForm (l z) x (σ y) = vol z x y

def twisted (M : Mat) (σ : V3 ≃ₗ[ℂ] V3) : Form V3 where
  toFun x := (pairForm M x).comp σ.toLinearMap
  map_add' x y := by apply LinearMap.ext; intro z; simp
  map_smul' a y := by apply LinearMap.ext; intro z; simp

namespace Twist

lemma two_directions (T : Twist h) {x : V3} (hx : x ≠ 0) :
    2 ≤ Module.finrank ℂ (LinearMap.range (evalL h x)) := by
  let f : V3 →ₗ[ℂ] V3 :=
    { toFun := fun w i => dot (T.σ (unit3 i)) w
      map_add' := by intro a b; ext i; simp
      map_smul' := by intro c a; ext i; simp }
  have he : LinearMap.range (cross x) ≤ (LinearMap.range (evalL h x)).map f := by
    rintro _ ⟨w,rfl⟩
    let M : PairSpace h := ⟨T.l (-w),T.sub _⟩
    refine ⟨evalL h x M,⟨M,rfl⟩,?_⟩
    funext i
    change pairForm (T.l (-w)) x (T.σ (unit3 i)) = cross x w i
    rw [T.det, ← dot_unit3 (cross x w), cross_dot, vol_swap (-w)]
    simp [vol]
    ring
  exact (cross_rank x hx).trans ((Submodule.finrank_mono he).trans (Submodule.finrank_map_le _ _))

lemma diagonal_array (T : Twist h) (reg : Regular h) :
    ∃ M ∈ opKerQ h, ∀ A ∈ opKerQ h, ∃ c : ℂ, ∀ x,
      pairForm A x (T.σ x) = c * pairForm M x (T.σ x) := by
  let R := LinearMap.range T.l
  have hs : R ≤ opKerQ h := by rintro _ ⟨z,rfl⟩; exact T.sub z
  have hr : Module.finrank ℂ R = 3 := by
    unfold R
    rw [LinearMap.finrank_range_of_inj T.inj]
    exact Module.finrank_fin_fun ℂ
  obtain ⟨M,hM,hout⟩ : ∃ M ∈ opKerQ h, M ∉ R := by
    by_contra! h0
    have hle : opKerQ h ≤ R := fun _ hm => h0 _ hm
    have := Submodule.finrank_mono hle
    rw [hr, reg.pairs] at this
    omega
  have hsup : R ⊔ Submodule.span ℂ {M} = opKerQ h := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le hs (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM))
    · have hlt : R < R ⊔ Submodule.span ℂ {M} := by
        apply lt_of_le_not_ge le_sup_left
        intro h
        exact hout (h (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
      have he := Submodule.finrank_lt_finrank_of_lt hlt
      rw [hr] at he
      rw [reg.pairs]
      exact he
  refine ⟨M,hM,fun A hA => ?_⟩
  rw [← hsup,Submodule.mem_sup] at hA
  obtain ⟨_,⟨z,rfl⟩,w,hw,rfl⟩ := hA
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  refine ⟨c,fun x => ?_⟩
  rw [pairForm_add,T.det,vol_cyc,vol_diag,zero_add,pairForm_mul]

lemma square_diag (T : Twist h) (reg : Regular h) (dl : DoubleLine h) :
    ∃ u : V3, ∃ μ : V3 →ₗ[ℂ] ℂ, μ u = 1 ∧
      (∃ M ∈ opKerQ h, pairForm M u (T.σ u) ≠ 0) ∧
      ∀ A ∈ opKerQ h, ∀ x, pairForm A x (T.σ x) = pairForm A u (T.σ u) * μ x ^ 2 := by
  obtain ⟨M,hM,hall⟩ := T.diagonal_array reg
  let q := twisted M T.σ
  have hz (z) (he : q z z = 0) : Module.finrank ℂ (LinearMap.range (first h z)) ≤ 2 := by
    by_cases h0 : z = 0
    · subst z
      have hfirst : first h 0 = 0 := by
        apply LinearMap.ext
        intro Φ
        apply Subtype.ext
        funext p
        simp [first_apply]
      rw [hfirst, LinearMap.range_zero, finrank_bot]
      decide
    refine rank_loss reg.pairs z (T.σ z) ?_ (T.two_directions (by simpa using h0))
    intro A
    obtain ⟨c,hc⟩ := hall _ A.2
    rw [hc]
    exact mul_eq_zero_of_right c he
  obtain ⟨u,hu,hq⟩ := dl q hz
  refine ⟨u,polarAt q u,polarAt_self q hu,⟨M,hM,hu⟩,fun A hA x => ?_⟩
  obtain ⟨c,hc⟩ := hall A hA
  rw [hc,hc,mul_assoc]
  exact congrArg (c * ·) (hq x)

set_option maxHeartbeats 550000 in
/-- Every twisted alternating matrix already lies in the three-plane. -/
lemma of_alt (T : Twist h) (M : Mat) (ha : ∀ x, pairForm M x (T.σ x) = 0) :
    M ∈ opKerQ h := by
  let B := twisted M T.σ
  have h0 (x) : B x x = 0 := ha x
  have hsk (x y) : B y x = -B x y := by
    have he := h0 (x+y)
    simp only [map_add,LinearMap.add_apply,h0] at he
    linear_combination he
  let p : V3 := ![B (unit3 1) (unit3 2),B (unit3 2) (unit3 0),B (unit3 0) (unit3 1)]
  have hv (x y : V3) : B x y = vol p x y := by
    conv_lhs => rw [vec_decomp x,vec_decomp y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,h0]
    rw [hsk (unit3 0) (unit3 1),hsk (unit3 1) (unit3 2),hsk (unit3 2) (unit3 0)]
    simp [vol,p]
    ring
  have he : M = T.l p := by
    funext ⟨i,j⟩
    have ht : pairForm M (unit3 i) (T.σ (T.σ.symm (unit3 j))) =
        pairForm (T.l p) (unit3 i) (T.σ (T.σ.symm (unit3 j))) :=
      (hv (unit3 i) (T.σ.symm (unit3 j))).trans (T.det p (unit3 i) (T.σ.symm (unit3 j))).symm
    simpa using ht
  rw [he]
  exact T.sub p

end Twist

lemma chain_three (x y z : V3) (Φ : TripleSpace h) :
    pairForm (last h z Φ).val x y = pairForm (first h x Φ).val y z := by
  simp only [pairForm_eq, last_apply, first_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma squares_proportional (p q r s : V3 →ₗ[ℂ] ℂ)
    (he : ∀ v, r v * p v ^ 2 = s v * q v ^ 2) (w : V3) (hw : r w ≠ 0)
    (v : V3) (hv : q v = 0) : p v = 0 := by
  by_contra hp
  have hr : r v = 0 := by
    apply (mul_eq_zero.mp (show r v * p v^2 = 0 from by rw [he,hv];ring)).resolve_right
    exact pow_ne_zero _ hp
  have h1 := he (w+v)
  have h2 := he (w-v)
  rw [map_add, map_add, map_add, map_add, hr, hv] at h1
  rw [map_sub, map_sub, map_sub, map_sub, hr, hv] at h2
  apply mul_ne_zero hw (pow_ne_zero 2 hp)
  linear_combination (h1+h2)/2 - he w

def firstLin (h : Op) : V3 →ₗ[ℂ] (TripleSpace h →ₗ[ℂ] PairSpace h) where
  toFun := first h
  map_add' x y := by
    apply LinearMap.ext
    intro Φ
    apply Subtype.ext
    funext p
    simp [first_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    apply LinearMap.ext
    intro Φ
    apply Subtype.ext
    funext p
    simp [first_apply,Finset.mul_sum,mul_assoc]

def lastLin (h : Op) : V3 →ₗ[ℂ] (TripleSpace h →ₗ[ℂ] PairSpace h) where
  toFun := last h
  map_add' x y := by
    apply LinearMap.ext
    intro Φ
    apply Subtype.ext
    funext p
    simp [last_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    apply LinearMap.ext
    intro Φ
    apply Subtype.ext
    funext p
    simp [last_apply,Finset.mul_sum,mul_assoc]

def testPair (h : Op) (x y : V3) : PairSpace h →ₗ[ℂ] ℂ where
  toFun A := pairForm A.val x y
  map_add' A B := pairForm_add A.val B.val _ _
  map_smul' a A := pairForm_mul a A.val _ _

lemma Twist.proportional (T : Twist h) (reg : Regular h)
    (u : V3) (μ : V3 →ₗ[ℂ] ℂ) (hμ : μ u = 1)
    (hu : ∃ M ∈ opKerQ h, pairForm M u (T.σ u) ≠ 0)
    (hg : ∀ A ∈ opKerQ h, ∀ x, pairForm A x (T.σ x) = pairForm A u (T.σ u) * μ x ^ 2) :
    ∀ x, μ (T.σ x) = μ (T.σ u) * μ x := by
  obtain ⟨M,hM,hm⟩ := hu
  obtain ⟨z,_,hl⟩ := reg.reg
  obtain ⟨Φ,hΦ⟩ := hl.2 ⟨M,hM⟩
  let f := testPair h u (T.σ u)
  let g := T.σ.toLinearMap
  let ν := μ.comp g
  let r := f.comp (((lastLin h).flip Φ).comp (g.comp g))
  let s := f.comp ((firstLin h).flip Φ)
  have he (v : V3) : r v * μ v ^ 2 = s v * ν v ^ 2 := by
    have hh := chain_three v (T.σ v) (T.σ (T.σ v)) Φ
    rw [hg _ (last h _ Φ).2 v,hg _ (first h v Φ).2 (T.σ v)] at hh
    exact hh
  obtain ⟨v,hv⟩ := T.σ.surjective z
  obtain ⟨w,hw⟩ := T.σ.surjective v
  have hr : r w ≠ 0 := by
    change f (last h (T.σ (T.σ w)) Φ) ≠ 0
    rw [hw,hv,hΦ]
    exact hm
  intro x
  have hz : ν (ν u • x - ν x • u) = 0 := by
    simp only [map_sub,map_smul,smul_eq_mul]; ring
  have hh := squares_proportional μ ν r s he w hr _ hz
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hμ,mul_one,sub_eq_zero] at hh
  exact hh.symm

lemma Twist.product (T : Twist h) (reg : Regular h) (dl : DoubleLine h) :
    ∃ m : V3, m ≠ 0 ∧ tensorVecQ m m ∈ opKerQ h := by
  obtain ⟨u,μ,hμ,hn,hg⟩ := T.square_diag reg dl
  have hσ := T.proportional reg u μ hμ hn hg
  let m : V3 := fun i => μ (unit3 i)
  have hd (v : V3) : dot v m = μ v := by
    rw [functional_ext μ v]
    simp only [m,dot_apply,Fin.sum_univ_three]
  have hm : m ≠ 0 := by
    intro he
    have hh := hd u
    rw [he,map_zero,hμ] at hh
    exact zero_ne_one hh
  obtain ⟨M,hM,hq⟩ := hn
  let c := μ (T.σ u) / pairForm M u (T.σ u)
  have ha : tensorVecQ m m + (-c) • M ∈ opKerQ h := by
    apply T.of_alt
    intro x
    rw [pairForm_add,pairForm_mul,pair_tensor,hd,hd,hσ,hg M hM]
    unfold c
    field_simp
    ring
  refine ⟨m,hm,?_⟩
  simpa using (opKerQ h).sub_mem ha ((opKerQ h).smul_mem (-c) hM)

theorem not_twist (reg : Regular h) (dl : DoubleLine h) : ¬ HasTwist h := by
  rintro ⟨σ,l,hi,hs,hd⟩
  let T : Twist h := ⟨σ,l,hi,hs,hd⟩
  obtain ⟨m,hm,hh⟩ := T.product reg dl
  exact reg.dead (isFF1DOpenQ_of_tensorSelf_mem hm hh 6)

end

end PU2.PeriodicFive
