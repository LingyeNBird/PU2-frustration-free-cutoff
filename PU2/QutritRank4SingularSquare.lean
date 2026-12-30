module

public import PU2.QutritRank4SkewProbes

@[expose] public section


/-!
# The singular square is impossible

Two target planes for quartic functionals give two scalar equations.
They produce a two-dimensional representation in the original
coefficients, without further changes of basis. The regular letter has
a unipotent matrix, giving nonzero words at every length.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QWord
open scoped Matrix BigOperators
noncomputable section

variable {E : Type*} [Ring E] [Algebra ℂ E] {x y z : E}
    {h : TwoQuditOp 3} {e : Frame} {m : Lin} {p q : Quad}
    {a b A B P Q s t u : ℂ}

def target (s t u : ℂ) : Qudit 6 := ![s,0,t,0,u,0]

lemma SquareRules.probe (R : SquareRules x y z a b A B P Q)
    (f : E →ₗ[ℂ] ℂ) (hf : ∀ i, f (quarticList x y z x i) = target s t u i) :
    QProbe f x y z s t u := by
  have h₁ (V : E) : f (x*(y*V)) = f (y*(x*V)) := congrArg f (move R.comm V).symm
  have h₂ (V : E) : f (y*(y*V)) = 0 := by rw [← mul_assoc,R.sq,zero_mul,map_zero]
  constructor
  · exact ⟨hf 0,(h₁ _).trans (hf 1),hf 2,(h₁ _).trans (hf 3),hf 4,(h₁ _).trans (hf 5)⟩
  · exact ⟨hf 1,h₂ _,hf 3,h₂ _,hf 5,h₂ _⟩

lemma Forced.targets (H : Forced h) {x y z : WAlg h} (R : SquareRules x y z a b A B P Q)
    (hc : Covers h 4 (quarticList x y z x)) (s t u v j k : ℂ) :
    ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ ∃ f : WAlg h →ₗ[ℂ] ℂ,
      QProbe f x y z (α*s+β*v) (α*t+β*j) (α*u+β*k) := by
  obtain ⟨α,β,hn,f,hf⟩ := H.probes hc (target s t u) (target v j k)
  refine ⟨α,β,hn,f,R.probe f ?_⟩
  intro i
  rw [hf]
  fin_cases i <;> simp [target]

lemma Forced.xz_coeff (H : Forced h) {x y z : WAlg h} (R : SquareRules x y z a b A B P Q)
    (hc : Covers h 4 (quarticList x y z x)) :
    -A*P+P*a-Q*b = 0 := by
  obtain ⟨s,u,hn,f,hf⟩ := H.targets R hc 1 0 0 0 0 1
  simp only [mul_one,mul_zero,zero_add,add_zero] at hf
  have h₁ := hf.relation1 R
  have h₂ := hf.relation2 R
  rw [add_zero] at h₁
  rw [mul_zero,add_zero] at h₂
  have hs : s ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_sub,neg_eq_zero] at h₁
    exact hn.elim (fun h => h he) (fun h => h h₁)
  apply mul_right_cancel₀ hs
  have ha := R.nA
  field_simp at h₁ h₂
  apply mul_left_cancel₀ ha
  linear_combination h₂ - P * h₁

lemma Forced.yz_coeff (H : Forced h) {x y z : WAlg h} (R : SquareRules x y z a b A B P Q)
    (hc : Covers h 4 (quarticList x y z x)) :
    A^2 - A*a + 2*B*b = 0 := by
  obtain ⟨t,u,hn,f,hf⟩ := H.targets R hc 0 1 0 0 0 1
  simp only [mul_one,mul_zero,zero_add,add_zero] at hf
  have h₁ := hf.relation1 R
  have h₂ := hf.relation2 R
  rw [mul_zero,zero_add,sub_eq_zero] at h₁
  subst u
  have ht := hn.elim id id
  have he := H.xz_coeff R hc
  have hd : (P*a-Q*b)/A = P := by
    rw [div_eq_iff R.nA]
    linear_combination he
  rw [mul_zero,zero_add,hd] at h₂
  apply mul_right_cancel₀ ht
  linear_combination -h₂

def sqUnit (v : ℂ) : Mat := !![1,v;0,1]
def sqNil : Mat := !![0,1;0,0]
def sqThird (A b P : ℂ) : Mat := !![A,P/b;b,0]

lemma solve_shift (hb : b ≠ 0) (h₁ : -A*P+P*a-Q*b = 0)
    (h₂ : A^2-A*a+2*B*b = 0) :
    ∃ v : ℂ, a+2*b*v = A ∧ A*v+B = 0 ∧ 2*P*v+Q = 0 := by
  refine ⟨(A-a)/(2*b),?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination h₂
  · field_simp
    linear_combination -h₁

set_option maxHeartbeats 1000000 in
lemma square_model {v : ℂ} (hb : p.c ≠ 0)
    (h₁ : p.b + 2*p.c*v = m.b)
    (h₂ : m.b*v + m.a = 0) (h₃ : 2*q.c*v+q.b = 0) :
    Model sqNil (sqUnit v) (sqThird m.b p.c q.c) sqX ⟨-1,0⟩ m p q := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sqNil,sqUnit,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sqX,Quad.val,sqNil]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sqNil,sqUnit,sqThird,Lin.val,Quad.val,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination -h₁
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sqNil,sqUnit,sqThird,Lin.val,Quad.val,Matrix.mul_apply,Fin.sum_univ_two,
        div_mul_cancel₀ _ hb,mul_div_cancel₀ _ hb]
    all_goals first | ring1 | exact Or.inl ((add_comm _ _).trans h₂) | linear_combination h₃

theorem no_singular_square (H : Forced h) (D : Table h e sqX ⟨-1,0⟩ m p q)
    (hA : m.b ≠ 0) (hb : p.c ≠ 0) : False := by
  have R := D.model.square_rules hb hA
  have hc := D.square_four rfl hb
  obtain ⟨v,h₁,h₂,h₃⟩ := solve_shift hb (H.xz_coeff R hc) (H.yz_coeff R hc)
  exact D.forbid_y (square_model hb h₁ h₂ h₃) rfl rfl

theorem no_singular : ¬ SingularCase := by
  intro hs
  obtain ⟨_,_,_,_,_,H,D,hA,hb⟩ := singular_reduction hs
  exact no_singular_square H D hA hb


/-! ### Normalization of the last split case -/

/-- Both products xy and yx vanish and the equation zx=yz moves a
letter through z. The two extreme coefficients cannot vanish. -/
structure SplitRules (x y z : E) (A B C P Q : ℂ) : Prop where
  xy : x*y = 0
  yx : y*x = 0
  zx : z*x = y*z
  zz : z*z = A • (x*z) + B • (y*z) + C • (z*y) + P • (x*x) + Q • (y*y)
  nP : P ≠ 0
  nQ : Q ≠ 0

lemma Exhaust.unsmuly {n : ℕ} {U : E} {d : ℂ} (hd : d ≠ 0)
    (hu : Exhaust x (d • y) z n U) : Exhaust x y z n U := by
  induction n generalizing U with
  | zero => exact hu
  | succ n ih =>
    rw [Exhaust] at hu ⊢
    have hw := (ih hu.2.1).smul d⁻¹
    rw [smul_mul_assoc,inv_smul_smul₀ hd] at hw
    exact ⟨ih hu.1,hw,ih hu.2.2⟩

lemma split_change {k : ℂ} (hxy : x*y = 0) (hyx : y*x = 0)
    (hzx : z*x = y*z + a • (x*x) + k • (y*y))
    (hzz : z*z = A • (x*z) + B • (y*z) + P • (x*x) + Q • (y*y))
    (hp : A*a + P-a^2 ≠ 0) (hq : Q-B*k-k^2 ≠ 0) :
    SplitRules x y (z-(Lin.mk a (-k)).val x y)
      (A-a) (B+k-a) k (A*a+P-a^2) (Q-B*k-k^2) := by
  refine ⟨hxy,hyx,?_,?_,hp,hq⟩
  · simp only [Lin.val,sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      hzx,hyx,smul_zero]
    module
  · simp only [Lin.val,sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      hzx,hzz,hxy,hyx,smul_zero]
    module

variable {l : Lin}

lemma Model.split_scaled (D : Model x y z xy l m p q) (hl : l.a = 0) (hb : l.b ≠ 0) :
    let Y := l.b • y
    let k := p.c / l.b^2
    let B := m.b / l.b
    let Q := q.c / l.b^2
    x*Y = 0 ∧ Y*x = 0 ∧ z*x = Y*z + p.a • (x*x) + k • (Y*Y) ∧
      z*z = m.a • (x*z) + B • (Y*z) + q.a • (x*x) + Q • (Y*Y) := by
  have h₀ := D.comm.symm.trans D.split
  have h₁ (d : ℂ) : (d / l.b^2) • ((l.b • y)*(l.b • y)) = d • (y*y) := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul l.b,← sq,smul_smul,div_mul_cancel₀ _ (pow_ne_zero _ hb)]
  have h₂ : (m.b/l.b) • ((l.b • y)*z) = m.b • (y*z) := by
    rw [smul_mul_assoc,smul_smul,div_mul_cancel₀ _ hb]
  dsimp only
  rw [mul_smul_comm,smul_mul_assoc,D.split,h₀,smul_zero,h₁,h₁,h₂]
  simp only [D.zx,D.zz,Lin.val,Quad.val,hl,D.split,zero_smul,zero_add,smul_zero,
    add_zero,add_mul,smul_mul_assoc,add_assoc,and_self]

lemma Table.split_coeffs (D : Table h e xy l m p q) (hl : l.a = 0) (hb : l.b ≠ 0) :
    m.a*p.a + q.a - p.a^2 ≠ 0 ∧ q.c/l.b^2 - (m.b/l.b)*(p.c/l.b^2) - (p.c/l.b^2)^2 ≠ 0 := by
  constructor
  · intro he
    apply D.excludes 1 0 p.a (Or.inl one_ne_zero)
    · simp [xy,Quad.atPair]
    · simp [Lin.atPair,Quad.atPair,hl]
    · simp only [Lin.atPair,Quad.atPair]
      linear_combination -he
  · intro he
    apply D.excludes 0 1 (-p.c/l.b) (Or.inr one_ne_zero)
    · simp [xy,Quad.atPair]
    · simp [Lin.atPair,Quad.atPair,mul_div_cancel₀ _ hb]
    · simp only [Lin.atPair,Quad.atPair]
      field_simp at he ⊢
      linear_combination -he

theorem split_reduction (hs : SplitCase) :
    ∃ (h : TwoQuditOp 3) (e : Frame) (d A B C P Q : ℂ) (l : Lin),
      Bad h e ∧ d ≠ 0 ∧ SplitRules (gen h e.a) (d • gen h e.b)
        (gen h e.c - l.val (gen h e.a) (d • gen h e.b)) A B C P Q := by
  obtain ⟨h,e,l,m,p,q,D,hl,hb⟩ := hs
  obtain ⟨hxy,hyx,hzx,hzz⟩ := D.model.split_scaled hl hb
  obtain ⟨hp,hq⟩ := D.split_coeffs hl hb
  exact ⟨h,e,l.b,_,_,_,_,_,_,D.bad,hb,
    split_change (a := p.a) (k := p.c/l.b^2) (A := m.a) (B := m.b/l.b)
      (P := q.a) (Q := q.c/l.b^2) hxy hyx hzx hzz hp hq⟩

end
end QSkew
end PU2
