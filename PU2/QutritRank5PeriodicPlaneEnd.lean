module

public import PU2.QutritRank5PeriodicPlane
public import PU2.QutritRank5PeriodicJordan
public import PU2.QutritRank5PeriodicTwist

@[expose] public section


/-!
# End of the two-plane case

The normalized determinant gives a simultaneous flag. An actual triple,
sliced at the eigenvector of the flag, forces a nonzero constant product.
-/
namespace PU2.PeriodicFive

noncomputable section

namespace Plane

variable {h : Op}

/-- A covector zero on ker(n) is proportional to n. -/
lemma proportional_to_n (D : Plane h) (y : V3) (hy : ∀ z : D.H, dot z.val y = 0) :
    y ∈ Submodule.span ℂ {D.n} := by
  obtain ⟨i,hi⟩ : ∃ i, D.n i ≠ 0 := Function.ne_iff.mp D.nz
  let e : V3 := (D.n i)⁻¹ • unit3 i
  have he : dot D.n e = 1 := by
    unfold e
    rw [map_smul,smul_eq_mul,dot_unit3,inv_mul_cancel₀ hi]
  rw [Submodule.mem_span_singleton]
  refine ⟨dot y e,?_⟩
  funext j
  let z := unit3 j - D.n j • e
  have hz : z ∈ D.H := by
    rw [H,LinearMap.mem_ker]
    unfold z
    rw [map_sub,map_smul,smul_eq_mul,he,mul_one,dot_unit3,sub_self]
  have ha : dot z y = 0 := hy ⟨z,hz⟩
  rw [dot_swap] at ha
  unfold z at ha
  rw [map_sub,map_smul,smul_eq_mul,dot_unit3,sub_eq_zero] at ha
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,← ha]

lemma nonzero_J (D : Plane h) (a : D.H) (ha : a ≠ 0) : D.J a.val ≠ 0 := by
  intro he
  have hs : LinearMap.range (evalL h a.val) ≤ Submodule.span ℂ {D.n} := by
    rintro _ ⟨M,rfl⟩
    apply D.proportional_to_n
    intro z
    have hv := D.J_at a.val z M
    rw [he] at hv
    exact hv.symm
  have hr := (D.rank_two a.val (fun e => ha (Subtype.ext e)) a.property).trans
    (Submodule.finrank_mono hs)
  rw [finrank_span_singleton D.nz] at hr
  omega

lemma get_flag (D : Plane h) (dl : DoubleLine h)
    (u : V3) (hu : Function.Surjective (first h u)) :
    ∃ (b : Frame D.H) (μ ν : V3 →ₗ[ℂ] ℂ), μ u = 1 ∧
      ∀ x, D.J x b.e = μ x • D.J u b.e ∧
        D.J x b.f = μ x • D.J u b.f + ν x • D.J u b.e := by
  let j := LinearEquiv.ofBijective (D.J u) (D.J_regular u hu)
  let T : V3 →ₗ[ℂ] Module.End ℂ D.H :=
    { toFun := fun x => j.symm.toLinearMap.comp (D.J x)
      map_add' := by intro x y; apply LinearMap.ext; intro z; simp
      map_smul' := by intro c x; apply LinearMap.ext; intro z; simp }
  have norm (x) : T u x = x := j.symm_apply_apply x
  have ident (x v) : j (T x v) = D.J x v := j.apply_symm_apply _
  let A := chartOfDim T D.hdim
  have loss (x) (hx : A.quad x x = 0) :
      Module.finrank ℂ (LinearMap.range (first h x)) ≤ 2 := by
    obtain ⟨y,hy,hy0⟩ := A.singular x hx
    refine rank_loss D.reg.pairs x y.val ?_ (D.rank_two y.val (fun e => hy (Subtype.ext e)) y.2)
    intro M
    have hj : j 0 = 0 := map_zero (D.J u)
    rw [← D.J_at,← ident,hy0,hj]
    rfl
  obtain ⟨z,hz,hq⟩ := dl A.quad loss
  let m := polarAt A.quad z
  have one : A.quad u u = 1 := by
    obtain ⟨ha,hb,hc,hd⟩ := A.at_one u norm
    rw [A.determinant,ha,hb,hc,hd]; ring
  have eq : A.quad z z * m u ^ 2 = 1 := (hq u).symm.trans one
  have hm : m u ≠ 0 := fun he => by rw [he] at eq; norm_num at eq
  let μ := (m u)⁻¹ • m
  have hμ : μ u = 1 := inv_mul_cancel₀ hm
  have hdet (x) : A.quad x x = μ x ^ 2 := by
    rw [hq x]
    change A.quad z z * m x ^ 2 = ((m u)⁻¹ * m x)^2
    field_simp
    linear_combination m x ^ 2 * eq
  obtain ⟨b,ν,hb⟩ := A.simultaneous u norm μ hμ hdet
  refine ⟨b,μ,ν,hμ,fun x => ?_⟩
  have h1 := congrArg j (hb x).1
  have h2 := congrArg j (hb x).2
  rw [ident,map_smul] at h1
  rw [ident,map_add,map_smul,map_smul] at h2
  exact ⟨h1,h2⟩

lemma flag_product (D : Plane h) (u : V3) (hu : Function.Surjective (first h u))
    (b : Frame D.H) (μ ν : V3 →ₗ[ℂ] ℂ) (hμ : μ u = 1)
    (hf : ∀ x, D.J x b.e = μ x • D.J u b.e ∧
        D.J x b.f = μ x • D.J u b.f + ν x • D.J u b.e) :
    ∃ m : V3, m ≠ 0 ∧ tensorVecQ m m ∈ opKerQ h := by
  have pair1 (M : PairSpace h) (x : V3) :
      pairForm M.val x b.e.val = μ x * pairForm M.val u b.e.val :=
    LinearMap.congr_fun (congrArg Subtype.val (hf x).1) M
  have pair2 (M : PairSpace h) (x : V3) :
      pairForm M.val x b.f.val = μ x * pairForm M.val u b.f.val +
        ν x * pairForm M.val u b.e.val :=
    LinearMap.congr_fun (congrArg Subtype.val (hf x).2) M
  have hn : μ b.e.val ≠ 0 ∨ μ b.f.val ≠ 0 := by
    by_contra! he
    have hH (x : D.H) : μ x.val = 0 := by
      obtain ⟨c,d,rfl⟩ := b.covers x
      simp [he.1,he.2]
    let f := ν.comp D.H.subtype
    have hk : 0 < Module.finrank ℂ (LinearMap.ker f) := by
      have hr := f.finrank_range_add_finrank_ker
      have hw := Submodule.finrank_le (LinearMap.range f)
      rw [Module.finrank_self] at hw
      rw [D.hdim] at hr
      omega
    have : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos hk
    obtain ⟨⟨a,ha⟩,hne⟩ := exists_ne (0 : LinearMap.ker f)
    have hν : ν a.val = 0 := ha
    apply D.nonzero_J a (fun e => hne (Subtype.ext e))
    apply LinearMap.ext
    intro y
    obtain ⟨c,d,rfl⟩ := b.covers y
    rw [map_add,map_smul,map_smul,(hf _).1,(hf _).2,hH,hν]
    simp
  have hne : D.J u b.e ≠ 0 := fun he =>
    b.left_ne ((D.J_regular u hu).1 (he.trans (map_zero _).symm))
  obtain ⟨M,hM⟩ : ∃ M : PairSpace h, pairForm M.val u b.e.val ≠ 0 := by
    by_contra! he
    exact hne (Subtype.ext (LinearMap.ext (fun M => he M)))
  obtain ⟨Φ,rfl⟩ := hu M
  let B := last h b.e.val Φ
  let α := fun x => pairForm (first h x Φ).val u b.e.val
  have ha (x y) : pairForm B.val x y = α x * μ y := by
    unfold B α
    rw [chain_three,pair1,mul_comm]
  have hp : ∃ c : ℂ, ∀ x, α x = c * μ x := by
    by_cases h0 : μ b.e.val = 0
    · have h1 := hn.resolve_left (not_ne_iff.mpr h0)
      have h2 : pairForm B.val u b.e.val = 0 := by rw [ha,h0,mul_zero]
      refine ⟨pairForm B.val u b.f.val / μ b.f.val,fun x => ?_⟩
      have h3 := pair2 B x
      rw [ha x,h2,mul_zero,add_zero] at h3
      field_simp
      linear_combination h3
    · refine ⟨pairForm B.val u b.e.val / μ b.e.val,fun x => ?_⟩
      have h1 := pair1 B x
      rw [ha x] at h1
      field_simp
      linear_combination h1
  obtain ⟨c,hc⟩ := hp
  have hc0 : c ≠ 0 := by
    intro hz
    apply hM
    change α u = 0
    rw [hc,hz,zero_mul]
  let m : V3 := fun i => μ (unit3 i)
  have hm : m ≠ 0 := by
    intro hz
    have hh : dot m u = μ u := covector_repr μ u
    rw [hz,dot_swap,map_zero,hμ] at hh
    exact zero_ne_one hh
  refine ⟨m,hm,?_⟩
  have hB : B.val = c • tensorVecQ m m := by
    funext ⟨i,j⟩
    rw [← pair_units B.val i j,ha,hc,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rfl
  rw [← inv_smul_smul₀ hc0 (tensorVecQ m m),← hB]
  exact (opKerQ h).smul_mem _ B.property

end Plane

theorem not_plane {h : Op} (reg : Regular h) (dl : DoubleLine h) : ¬ HasPlane h := by
  rintro ⟨P,hP,n,hn,hsub⟩
  let D : Plane h := ⟨reg,P,hP,n,hn,hsub⟩
  obtain ⟨u,hu,_⟩ := reg.reg
  obtain ⟨b,μ,ν,hμ,hf⟩ := D.get_flag dl u hu.2
  obtain ⟨m,hm,hk⟩ := D.flag_product u hu.2 b μ ν hμ hf
  exact reg.dead (isFF1DOpenQ_of_tensorSelf_mem hm hk 6)

end

end PU2.PeriodicFive
