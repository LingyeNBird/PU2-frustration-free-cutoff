module

public import PU2.QutritRank4BinaryForms

@[expose] public section


/-!
# Scalar elimination for the two-row case

For l z = p, m z = q and z² = L z + r, the compatibility condition
l q = m p already suffices for a nontrivial scalar solution if l or
m is nonzero. A homogeneous quartic handles the case where the first
quadratic does not vanish on the line. At a shared root we divide by
the linear form instead. All arguments include roots at infinity.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
noncomputable section

lemma quartic_root (a b c d e : ℂ) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧
      a*x^4 + b*x^3*y + c*x^2*y^2 + d*x*y^3 + e*y^4 = 0 := by
  by_cases he : e = 0
  · exact ⟨0,1,Or.inr one_ne_zero,by simp [he]⟩
  let P : Polynomial ℂ := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X^2 + Polynomial.C d * Polynomial.X^3 +
      Polynomial.C e * Polynomial.X^4
  have hdeg : P.degree ≠ 0 := by
    have hh : P.coeff 4 = e := by simp [P]
    have hl : 4 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hh]; exact he)
    intro hz
    have hh' : P.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hz
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨1,t,Or.inl one_ne_zero,?_⟩
  simpa [Polynomial.IsRoot.def,P] using ht

lemma difference_root (p q r s : Quad) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ p.atPair x y * q.atPair x y = r.atPair x y * s.atPair x y := by
  obtain ⟨x,y,hn,he⟩ := quartic_root (p.a*q.a-r.a*s.a)
    (p.a*q.b+p.b*q.a-r.a*s.b-r.b*s.a)
    (p.a*q.c+p.b*q.b+p.c*q.a-r.a*s.c-r.b*s.b-r.c*s.a)
    (p.b*q.c+p.c*q.b-r.b*s.c-r.c*s.b) (p.c*q.c-r.c*s.c)
  refine ⟨x,y,hn,?_⟩
  unfold Quad.atPair
  linear_combination he

lemma Quad.minus_pair (p q : Quad) (a b : ℂ) :
    (p.minus q).atPair a b = p.atPair a b - q.atPair a b := by
  simp only [Quad.minus,Quad.atPair]
  ring

lemma Quad.scale (p : Quad) (x y t : ℂ) : p.atPair (t*x) (t*y) = t^2 * p.atPair x y := by
  unfold Quad.atPair
  ring

lemma Lin.scale (l : Lin) (x y t : ℂ) : l.atPair (t*x) (t*y) = t * l.atPair x y := by
  unfold Lin.atPair
  ring

lemma Lin.zero_unique {l : Lin} (hl : l.nz) {x y : ℂ} (he : l.atPair x y = 0) :
    ∃ t : ℂ, x = t * (-l.b) ∧ y = t * l.a := by
  unfold Lin.atPair at he
  rcases hl with ha | hb
  · refine ⟨y/l.a,?_,div_mul_cancel₀ _ ha |>.symm⟩
    field_simp
    linear_combination he
  · refine ⟨-(x/l.b),?_,?_⟩
    · field_simp
    · field_simp
      linear_combination he

lemma Quad.root_line {p : Quad} {l : Lin} (hl : l.nz)
    {x y : ℂ} (hn : x ≠ 0 ∨ y ≠ 0) (he : l.atPair x y = 0) (hp : p.atPair x y = 0) :
    p.atPair (-l.b) l.a = 0 := by
  obtain ⟨t,rfl,rfl⟩ := Lin.zero_unique hl he
  have ht : t ≠ 0 := by
    intro hz
    simp [hz] at hn
  rw [Quad.scale] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ ht)

lemma Quad.divide {l : Lin} {p : Quad} (hl : l.nz)
    (hp : p.atPair (-l.b) l.a = 0) : ∃ u, p = l.times u := by
  unfold Quad.atPair at hp
  rcases hl with ha | hb
  · refine ⟨⟨p.a/l.a,(p.b-l.b*(p.a/l.a))/l.a⟩,?_⟩
    cases p
    simp only [Lin.times,mk.injEq] at *
    refine ⟨?_,?_,?_⟩
    · field_simp
    · field_simp
      ring
    · field_simp
      linear_combination hp
  · refine ⟨⟨(p.b-l.a*(p.c/l.b))/l.b,p.c/l.b⟩,?_⟩
    cases p
    simp only [Lin.times,mk.injEq] at *
    refine ⟨?_,?_,?_⟩
    · field_simp
      linear_combination hp
    · field_simp
      ring
    · field_simp

lemma Lin.cancel_quad {l : Lin} {p q : Quad} (hl : l.nz)
    (he : l.byQuad p = l.byQuad q) : p = q := by
  cases p
  cases q
  simp only [byQuad,Cub.mk.injEq,Quad.mk.injEq] at *
  obtain ⟨h₀,h₁,h₂,h₃⟩ := he
  rcases hl with ha | hb
  · have he₀ := mul_left_cancel₀ ha h₀
    rw [he₀] at h₁
    have he₁ := mul_left_cancel₀ ha (add_right_cancel h₁)
    rw [he₁] at h₂
    exact ⟨he₀,he₁,mul_left_cancel₀ ha (add_right_cancel h₂)⟩
  · have he₃ := mul_left_cancel₀ hb h₃
    rw [he₃] at h₂
    have he₂ := mul_left_cancel₀ hb (add_left_cancel h₂)
    rw [he₂] at h₁
    exact ⟨mul_left_cancel₀ hb (add_left_cancel h₁),he₂,he₃⟩

lemma Lin.exchange (l m u : Lin) : l.byQuad (m.times u) = m.byQuad (l.times u) := by
  simp only [byQuad,times,Cub.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

lemma scalar_square (a b : ℂ) : ∃ z : ℂ, z*z = a*z+b := by
  obtain ⟨z,hz⟩ := quad_root (a := -b) (b := -a) (c := 1) one_ne_zero
  exact ⟨z,by linear_combination hz⟩

/-- Scalar equations obtained from the three reduction rules. -/
def Solves (l m L : Lin) (p q r : Quad) (x y z : ℂ) : Prop :=
  l.atPair x y * z = p.atPair x y ∧ m.atPair x y * z = q.atPair x y ∧
    z*z = L.atPair x y * z + r.atPair x y

def Excludes (l m L : Lin) (p q r : Quad) : Prop :=
  ∀ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0) → ¬ Solves l m L p q r x y z

variable {p q r : Quad} {l m L : Lin}

lemma Excludes.symm (he : Excludes l m L p q r) : Excludes m l L q p r :=
  fun x y z hn hs => he x y z hn ⟨hs.2.1,hs.1,hs.2.2⟩

lemma Excludes.no_common_factor (he : Excludes l m L p q r)
    {u : Lin} (hp : p = l.times u) (hq : q = m.times u) : False := by
  obtain ⟨x,y,hn,hz⟩ := (((u.times u).minus (L.times u)).minus r).root
  rw [Quad.minus_pair,Quad.minus_pair,Lin.times_pair,Lin.times_pair] at hz
  apply he x y (u.atPair x y) hn
  exact ⟨by rw [hp,Lin.times_pair],by rw [hq,Lin.times_pair],by linear_combination hz⟩

lemma Excludes.shared (he : Excludes l m L p q r) (hc : l.byQuad q = m.byQuad p)
    (hl : l.nz) : p.atPair (-l.b) l.a = 0 := by
  obtain ⟨x,y,hn,hw⟩ := difference_root p (p.minus (L.times l)) (l.times l) r
  rw [Quad.minus_pair,Lin.times_pair,Lin.times_pair] at hw
  by_cases hz : l.atPair x y = 0
  · rw [hz,mul_zero,sub_zero,zero_mul,zero_mul] at hw
    exact Quad.root_line hl hn hz (mul_self_eq_zero.mp hw)
  have hcomp := congrArg (fun F : Cub => F.atPair x y) hc
  simp only [Lin.byQuad_pair] at hcomp
  exfalso
  apply he x y (p.atPair x y / l.atPair x y) hn
  refine ⟨mul_div_cancel₀ _ hz,?_,?_⟩
  · field_simp
    linear_combination -hcomp
  · field_simp
    linear_combination hw

theorem Excludes.trivial (he : Excludes l m L p q r) (hc : l.byQuad q = m.byQuad p) :
    ¬ l.nz := by
  intro hl
  obtain ⟨u,hu⟩ := Quad.divide hl (he.shared hc hl)
  apply he.no_common_factor hu
  apply Lin.cancel_quad hl
  rw [hc,hu,Lin.exchange]

lemma Lin.eq_zero {l : Lin} (he : ¬ l.nz) : l = ⟨0,0⟩ := by
  cases l
  simpa [Lin.nz] using he

theorem Excludes.zero (he : Excludes l m L p q r) (hc : l.byQuad q = m.byQuad p) :
    l = ⟨0,0⟩ ∧ m = ⟨0,0⟩ ∧ RootFree p q := by
  have hl := Lin.eq_zero (he.trivial hc)
  have hm := Lin.eq_zero (he.symm.trivial hc.symm)
  refine ⟨hl,hm,?_⟩
  intro x y hn hp hq
  obtain ⟨z,hz⟩ := scalar_square (L.atPair x y) (r.atPair x y)
  exact he x y z hn ⟨by simp [hl,Lin.atPair,hp],by simp [hm,Lin.atPair,hq],hz⟩


section Ring
variable {A : Type*} [Ring A] [Algebra ℂ A] {x y z : A}

lemma Lin.commute_l (hc : x*y = y*x) (u : Lin) : u.val x y * x = x * u.val x y := by
  simp only [Lin.val,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,← hc]

lemma Lin.commute_r (hc : x*y = y*x) (u : Lin) : u.val x y * y = y * u.val x y := by
  simp only [Lin.val,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,← hc]

lemma Lin.commute (hc : x*y = y*x) (u v : Lin) :
    u.val x y * v.val x y = v.val x y * u.val x y := by
  simp only [Lin.val,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,← hc]
  module

lemma compatibility (hc : x*y = y*x) (hf : FreeCubic x y)
    (hx : z*x = (x-l.val x y)*z + p.val x y)
    (hy : z*y = (y-m.val x y)*z + q.val x y) :
    l.byQuad q = m.byQuad p := by
  apply hf.eq
  rw [Lin.byQuad_val hc,Lin.byQuad_val hc]
  have hs : (x-l.val x y) * (y-m.val x y) = (y-m.val x y) * (x-l.val x y) := by
    simp only [mul_sub,sub_mul,← hc,l.commute_r hc,m.commute_l hc,l.commute hc m]
    abel
  have ht : z*(x*y) = z*(y*x) := congrArg (z * ·) hc
  rw [← mul_assoc,← mul_assoc,hx,hy,add_mul,add_mul,mul_assoc,mul_assoc,hx,hy,
    mul_add,mul_add,← mul_assoc,← mul_assoc,hs,p.commute_r hc,q.commute_l hc] at ht
  simp only [sub_mul] at ht
  apply sub_eq_zero.mp
  have he := sub_eq_zero.mpr ht.symm
  symm
  rw [← he]
  abel

omit [Algebra ℂ A] in
lemma commutator_square {P U R : A} (hx : z*x = x*z + P) (hz : z*z = U*z + R)
    (hu : U*x = x*U) (hr : R*x = x*R) : z*P + P*z = U*P := by
  calc
    _ = z*(z*x-x*z) + (z*x-x*z)*z := by rw [hx,add_sub_cancel_left]
    _ = z*z*x - x*(z*z) := by
      simp only [mul_sub,sub_mul,mul_assoc]
      abel
    _ = U*P := by
      rw [hz,add_mul,mul_add,hr,mul_assoc,hx,mul_add,← mul_assoc U x,hu,mul_assoc]
      abel

lemma commutator_twice {P Q U : A} (he : z*P + P*z = U*P)
    (hy : z*y = y*z+Q) (hp : P*y = y*P) (hu : U*y = y*U)
    (hq : Q*P = P*Q) : P*Q = 0 := by
  have ht : (z*P + P*z)*y = y*(z*P + P*z) := by
    rw [he,mul_assoc,hp,← mul_assoc,hu,mul_assoc]
  rw [add_mul,mul_assoc,hp,← mul_assoc,hy,add_mul,mul_assoc P z y,hy,mul_add P,
    hq,← mul_assoc P y,hp] at ht
  simp only [mul_add,mul_assoc] at ht
  have hz : (2 : ℂ) • (P*Q) = 0 := by
    rw [two_smul]
    have hd := sub_eq_zero.mpr ht
    symm
    rw [← hd]
    abel
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem two_row_products (hc : x*y = y*x) (hf : FreeCubic x y)
    (hx : z*x = (x-l.val x y)*z + p.val x y)
    (hy : z*y = (y-m.val x y)*z + q.val x y)
    (hz : z*z = L.val x y*z + r.val x y)
    (he : Excludes l m L p q r) :
    RootFree p q ∧ p.val x y * p.val x y = 0 ∧ p.val x y * q.val x y = 0 := by
  obtain ⟨hl,hm,hr⟩ := he.zero (compatibility hc hf hx hy)
  simp only [hl,hm,Lin.val,zero_smul,zero_add,sub_zero] at hx hy
  have hs := commutator_square hx hz (L.commute_l hc) (r.commute_l hc)
  exact ⟨hr,commutator_twice hs hx (p.commute_l hc) (L.commute_l hc) rfl,
    commutator_twice hs hy (p.commute_r hc) (L.commute_r hc) (q.commute hc p)⟩

end Ring

/-- Two reduction rules for a third letter are incompatible with finite
survival at length six when the joint pair kernel is zero. -/
theorem TwoRows.obstruction {h : TwoQuditOp 3} {x y : V} (H : TwoRows h x y)
    (z : WAlg h)
    (hx : z*gen h x = (gen h x-l.val (gen h x) (gen h y))*z + p.val (gen h x) (gen h y))
    (hy : z*gen h y = (gen h y-m.val (gen h x) (gen h y))*z + q.val (gen h x) (gen h y))
    (hz : z*z = L.val (gen h x) (gen h y)*z + r.val (gen h x) (gen h y))
    (he : Excludes l m L p q r) : False := by
  obtain ⟨hr,hpp,hpq⟩ := two_row_products (A := WAlg h) H.comm.mul H.free hx hy hz he
  exact H.no_square_product hr hpp hpq

end
end QSkew
end PU2
