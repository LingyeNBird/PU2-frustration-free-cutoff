module

public import PU2.QutritRank5PeriodicContractions

@[expose] public section


/-!
# Linear annihilators and alternating forms

A linear family of first-slot relations gives an alternating trilinear
expression in its first two arguments. In three dimensions its coefficients
are a single linear map C. We use explicit minors to handle its degeneracies.
-/
namespace PU2.PeriodicFive

noncomputable section

def vol (x y z : V3) : ℂ :=
  (x 1*y 2 - x 2*y 1)*z 0 +
  (x 2*y 0 - x 0*y 2)*z 1 +
  (x 0*y 1 - x 1*y 0)*z 2

lemma vol_same (x y : V3) : vol x y x = 0 := by unfold vol; ring

lemma vol_diag (x z : V3) : vol x x z = 0 := by unfold vol; ring

lemma vol_cyc (x y z : V3) : vol x y z = vol y z x := by unfold vol; ring

lemma vol_swap (x y z : V3) : vol x y z = -vol y x z := by unfold vol; ring

lemma vol_add (x y z w : V3) : vol (x+y) z w = vol x z w + vol y z w := by
  simp only [vol,Pi.add_apply]
  ring

lemma vol_smul (a : ℂ) (x y z : V3) : vol (a•x) y z = a * vol x y z := by
  simp only [vol,Pi.smul_apply,smul_eq_mul]
  ring

lemma vec_decomp (x : V3) :
    x = x 0 • unit3 0 + x 1 • unit3 1 + x 2 • unit3 2 := by
  ext i
  fin_cases i <;> simp [unit3]

lemma functional_ext (f : V3 →ₗ[ℂ] ℂ) (x : V3) :
    f x = x 0*f (unit3 0) + x 1*f (unit3 1) + x 2*f (unit3 2) := by
  conv_lhs => rw [vec_decomp x]
  simp

def detMap (l : V3 →ₗ[ℂ] Mat) : V3 →ₗ[ℂ] V3 where
  toFun z := ![pairForm (l (unit3 1)) (unit3 2) z,
    pairForm (l (unit3 2)) (unit3 0) z, pairForm (l (unit3 0)) (unit3 1) z]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' a x := by ext i; fin_cases i <;> simp

lemma pairForm_add (A B : Mat) (x y : V3) :
    pairForm (A+B) x y = pairForm A x y + pairForm B x y := by
  simp only [pairForm_eq,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma pairForm_mul (a : ℂ) (A : Mat) (x y : V3) :
    pairForm (a•A) x y = a * pairForm A x y := by
  simp only [pairForm_eq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma det_formula (l : V3 →ₗ[ℂ] Mat) (hl : ∀ z, leftKill z (l z))
    (x y z : V3) :
    pairForm (l x) y z = vol x y (detMap l z) := by
  have h0 (a : V3) : pairForm (l a) a z = 0 := by
    rw [pairForm_eq]
    exact Finset.sum_eq_zero fun j _ => by rw [hl a j,mul_zero]
  have hsk (a b : V3) : pairForm (l b) a z = -pairForm (l a) b z := by
    have he := h0 (a+b)
    rw [map_add l,pairForm_add,map_add,map_add,LinearMap.add_apply,
      LinearMap.add_apply,h0,h0] at he
    linear_combination he
  conv_lhs =>
    rw [vec_decomp x,vec_decomp y]
  simp only [map_add, map_smul, pairForm_add, pairForm_mul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, h0]
  rw [hsk (unit3 1) (unit3 2), hsk (unit3 2) (unit3 0), hsk (unit3 0) (unit3 1)]
  simp [detMap,vol]
  ring

/-- Cross product in coordinates with a bilinear dot product. -/
def cross (v : V3) : V3 →ₗ[ℂ] V3 where
  toFun w := ![v 1*w 2-v 2*w 1, v 2*w 0-v 0*w 2, v 0*w 1-v 1*w 0]
  map_add' w z := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a w := by ext i; fin_cases i <;> simp <;> ring

lemma cross_dot (v w z : V3) : dot (cross v w) z = vol v w z := by
  simp [dot_apply, cross, Fin.sum_univ_three, vol]

lemma cross_ker_le (v : V3) (hv : v ≠ 0) :
    LinearMap.ker (cross v) ≤ Submodule.span ℂ {v} := by
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h2 := congrFun hw 2
  simp [cross] at h0 h1 h2
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  rw [Submodule.mem_span_singleton]
  refine ⟨w i / v i, ?_⟩
  ext j
  rw [Pi.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ hi
  rw [← mul_assoc,mul_div_cancel₀ _ hi]
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue,Fin.reduceFinMk] <;>
    first | ring1 | linear_combination h0 | linear_combination -h0 |
      linear_combination h1 | linear_combination -h1 |
      linear_combination h2 | linear_combination -h2

lemma cross_rank (v : V3) (hv : v ≠ 0) :
    2 ≤ Module.finrank ℂ (LinearMap.range (cross v)) := by
  have he := (cross v).finrank_range_add_finrank_ker
  have hl := Submodule.finrank_mono (cross_ker_le v hv)
  rw [finrank_span_singleton hv] at hl
  rw [show Module.finrank ℂ V3 = 3 from Module.finrank_fin_fun ℂ] at he
  omega

lemma vol_plane {p x y z : V3} (hp : p ≠ 0)
    (hx : dot p x = 0) (hy : dot p y = 0) (hz : dot p z = 0) :
    vol x y z = 0 := by
  have h : vol x y z • p = dot p x • cross y z + dot p y • cross z x + dot p z • cross x y := by
    ext i
    fin_cases i <;> simp [cross,vol,dot_apply,Fin.sum_univ_three] <;> ring
  rw [hx,hy,hz,zero_smul,zero_smul,zero_smul,add_zero,add_zero] at h
  exact (smul_eq_zero.mp h).resolve_right hp

def HasPlane (h : Op) : Prop :=
  ∃ P : Submodule ℂ V3, 2 ≤ Module.finrank ℂ P ∧
    ∃ n : V3, n ≠ 0 ∧ ∀ p ∈ P, tensorVecQ p n ∈ opKerQ h

def HasTwist (h : Op) : Prop :=
  ∃ σ : V3 ≃ₗ[ℂ] V3, ∃ l : V3 →ₗ[ℂ] Mat, Function.Injective l ∧
    (∀ z, l z ∈ opKerQ h) ∧ ∀ z x y, pairForm (l z) x (σ y) = vol z x y

variable {h : Op} {l : V3 →ₗ[ℂ] Mat}

lemma plane_of_kernel (hl : ∀ x, l x ∈ opKerQ h ∧ leftKill x (l x))
    (hn : l ≠ 0) (hni : ¬ Function.Injective l) : HasPlane h := by
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨p,hp,hp0⟩ := hni
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp0
  have hf := det_formula l (fun x => (hl x).2)
  have hh (v : V3) : cross p (detMap l v) = 0 := by
    funext j
    rw [← dot_unit3 (cross p (detMap l v)) j,cross_dot,vol_swap,vol_cyc,← hf,hp]
    simp [pairForm_eq]
  let n : V3 := fun j => (detMap l (unit3 j)) i / p i
  have hc (j : I3) : detMap l (unit3 j) = n j • p := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (cross_ker_le p hp0 (show detMap l (unit3 j) ∈ LinearMap.ker (cross p) from hh _))
    have ha' := congrFun ha i
    rw [Pi.smul_apply,smul_eq_mul] at ha'
    unfold n
    rw [← ha',mul_div_cancel_right₀ _ hi]
    exact ha.symm
  have hl' (x : V3) : l x = tensorVecQ (cross p x) n := by
    funext ⟨a,b⟩
    rw [← pair_units (l x) a b, hf, hc, vol_cyc,vol_cyc,vol_smul,← cross_dot,dot_unit3]
    exact mul_comm _ _
  refine ⟨LinearMap.range (cross p),cross_rank p hp0,n,?_,?_⟩
  · intro he
    apply hn
    apply LinearMap.ext
    intro x
    rw [hl',he]
    funext i
    simp [tensorVecQ]
  · rintro _ ⟨x,rfl⟩
    rw [← hl']
    exact (hl x).1

set_option maxHeartbeats 450000 in
lemma plane_of_singular (hl : ∀ x, l x ∈ opKerQ h ∧ leftKill x (l x))
    (hi : Function.Injective l) (hni : ¬ Function.Injective (detMap l)) :
    HasPlane (revOp h) := by
  have hdim : Module.finrank ℂ (LinearMap.range (detMap l)) < 3 := by
    rw [← LinearMap.ker_eq_bot] at hni
    have hk : 0 < Module.finrank ℂ (LinearMap.ker (detMap l)) := by
      obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hni
      exact Module.finrank_pos_iff.mpr ⟨⟨⟨x,hx⟩,0,fun e => hne (congrArg Subtype.val e)⟩⟩
    have he := (detMap l).finrank_range_add_finrank_ker
    rw [show Module.finrank ℂ V3 = 3 from Module.finrank_fin_fun ℂ] at he
    omega
  obtain ⟨p,hp,hperp⟩ := annihilator _ hdim
  obtain ⟨i,hpi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
  let T := LinearMap.ker (dot p)
  let e : V3 := (p i)⁻¹ • unit3 i
  have he : dot p e = 1 := by
    unfold e
    rw [map_smul,smul_eq_mul,dot_unit3,inv_mul_cancel₀ hpi]
  let μ : T →ₗ[ℂ] V3 := (firstPair e).comp (l.comp T.subtype)
  have eq (x : T) : l x.val = tensorVecQ p (μ x) := by
    funext ⟨a,b⟩
    let v := unit3 a - p a • e
    have hv : dot p v = 0 := by
      unfold v
      rw [map_sub,map_smul,smul_eq_mul,dot_unit3,he,mul_one,sub_self]
    have h0 := vol_plane hp (show dot p x.val = 0 from x.2) hv
      (hperp (detMap l (unit3 b)) ⟨_,rfl⟩)
    rw [← det_formula l (fun x => (hl x).2)] at h0
    unfold v at h0
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      pair_units,sub_eq_zero] at h0
    have hu : pairForm (l x.val) e (unit3 b) = μ x b :=
      unit3_dot (firstPair e (l x.val)) b
    exact h0.trans (congrArg (p a * ·) hu)
  have hinj : Function.Injective μ := by
    intro x y hxy
    apply Subtype.ext
    apply hi
    rw [eq,eq,hxy]
  refine ⟨LinearMap.range μ,?_,p,hp,?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj]
    exact (dot_kernel hp).ge
  · rintro _ ⟨x,rfl⟩
    rw [mem_opKerQ_revOp_iff]
    have hh : (fun a : II => tensorVecQ (μ x) p (a.2,a.1)) = l x.val := by
      rw [eq]
      funext y
      exact mul_comm _ _
    rw [hh]
    exact (hl _).1

theorem classify_linear (ha : HasLinear h) :
    HasPlane h ∨ HasPlane (revOp h) ∨ HasTwist h := by
  obtain ⟨l,hn,hl⟩ := ha
  by_cases hi : Function.Injective l
  · right
    by_cases hd : Function.Injective (detMap l)
    · right
      let e := LinearEquiv.ofBijective (detMap l)
        ⟨hd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hd⟩
      refine ⟨e.symm,l,hi,fun x => (hl x).1,fun x y z => ?_⟩
      rw [det_formula l (fun x => (hl x).2)]
      exact congrArg (vol x y) (e.apply_symm_apply z)
    · exact Or.inl (plane_of_singular hl hi hd)
  · exact Or.inl (plane_of_kernel hl hn hi)

end

end PU2.PeriodicFive
