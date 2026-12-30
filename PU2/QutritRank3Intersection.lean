module

public import PU2.QutritRank3FiniteRays

@[expose] public section


/-!
# Elementary intersection bound for ternary forms of degree at most three

At degree nine the two spaces of multiples meet only in multiples of
the product when the equations are relatively prime. The monomial
counts give codimension at most the product of the degrees. More than
that many distinct common zeros are excluded by interpolation. No
multiplicity or smoothness hypothesis is needed.
-/

namespace PU2
namespace QR3
namespace Forms
open MvPolynomial QBoundary QBranch
open scoped BigOperators Matrix
noncomputable section

attribute [local instance] space_finite

variable {f g : Pol} {a b c d e n m : ℕ}

/-- Homogeneous multiplication between prescribed degrees. -/
def times (hf : f.IsHomogeneous d) (h : d+a=n) : Space a →ₗ[ℂ] Space n where
  toFun x := ⟨f * x.val,h ▸ hf.mul (show x.val.IsHomogeneous a from x.property)⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

lemma times_apply (hf : f.IsHomogeneous d) (h : d+a=n) (x : Space a) :
    (times hf h x).val = f * x.val := rfl

def sumMap (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) (ha : d+a=n) (hb : e+b=n) :
    (Space a × Space b) →ₗ[ℂ] Space n := (times hf ha).coprod (times hg hb)

def crossMap (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) (ha : e+c=a) (hb : d+c=b) :
    Space c →ₗ[ℂ] (Space a × Space b) := (times hg ha).prod (-(times hf hb))

lemma sumMap_apply (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e)
    (ha : d+a=n) (hb : e+b=n) (p : Space a × Space b) :
    (sumMap hf hg ha hb p).val = f * p.1.val + g * p.2.val := rfl

lemma overlap (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) (_hf' : f ≠ 0) (hg' : g ≠ 0)
    (hc : IsRelPrime f g) (ha : d+a=n) (hb : e+b=n) (h₁ : e+c=a) (h₂ : d+c=b) :
    LinearMap.ker (sumMap hf hg ha hb) ≤ LinearMap.range (crossMap hf hg h₁ h₂) := by
  rintro ⟨x,y⟩ hxy
  have he : f*x.val + g*y.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hxy)
  have hd : g ∣ f*x.val := ⟨-y.val,by rw [mul_neg,eq_neg_of_add_eq_zero_left he]⟩
  have hx : x.val.IsHomogeneous (e+c) := by rw [h₁]; exact x.property
  obtain ⟨r,hr,hh⟩ := homogeneous_quotient hg hg' hx (hc.symm.dvd_of_dvd_mul_left hd)
  refine ⟨⟨r,hr⟩,Prod.ext (Subtype.ext hh.symm) (Subtype.ext ?_)⟩
  change -(f*r) = y.val
  apply mul_left_cancel₀ hg'
  rw [hh] at he
  rw [mul_neg,mul_left_comm,← eq_neg_of_add_eq_zero_right he]

lemma vanishes (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) (ha : d+a=n) (hb : e+b=n)
    {p : Fin m → V} (hp : ∀ i, eval (p i) f = 0 ∧ eval (p i) g = 0) :
    LinearMap.range (sumMap hf hg ha hb) ≤ LinearMap.ker (evaluate n p) := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  funext i
  rw [evaluate_apply,sumMap_apply,map_add,map_mul,map_mul,(hp i).1,(hp i).2,zero_mul,zero_mul,add_zero]
  rfl

theorem codimension (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e)
    (hf' : f ≠ 0) (hg' : g ≠ 0) (hc : IsRelPrime f g)
    (ha : d+a=n) (hb : e+b=n) (h₁ : e+c=a) (h₂ : d+c=b)
    {p : Fin m → V} (hi : Distinct p) (hm : m ≤ n+1)
    (hp : ∀ i, eval (p i) f = 0 ∧ eval (p i) g = 0) :
    Module.finrank ℂ (Space a) + Module.finrank ℂ (Space b) + m ≤
      Module.finrank ℂ (Space c) + Module.finrank ℂ (Space n) := by
  have hu := Submodule.finrank_mono (overlap hf hg hf' hg' hc ha hb h₁ h₂)
  have hv := hu.trans (LinearMap.finrank_range_le _)
  have hl := Submodule.finrank_mono (vanishes hf hg ha hb hp)
  have he := LinearMap.finrank_range_add_finrank_ker (evaluate n p)
  rw [LinearMap.range_eq_top.mpr (evaluate_onto hi hm),finrank_top,Module.finrank_fin_fun] at he
  have hs := LinearMap.finrank_range_add_finrank_ker (sumMap hf hg ha hb)
  rw [Module.finrank_prod] at hs
  omega

lemma count_product (ha : d+a=n) (hb : e+b=n) (h₁ : e+c=a)
    (he : Module.finrank ℂ (Space a) + Module.finrank ℂ (Space b) + m ≤
      Module.finrank ℂ (Space c) + Module.finrank ℂ (Space n)) :
    m ≤ d*e := by
  subst n a
  have h₂ : b = d+c := by omega
  subst b
  nlinarith only [he,dimension (e+c),dimension (d+c),dimension c,dimension (d+(e+c))]

theorem intersection (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e)
    (hf' : f ≠ 0) (hg' : g ≠ 0) (hc : IsRelPrime f g) (hd : d ≤ 3) (he : e ≤ 3) :
    Bound (fun v => eval v f = 0 ∧ eval v g = 0) (d*e) := by
  apply Bound.of_test
  intro p hi hp
  have hu : d*e+1 ≤ 9+1 := Nat.add_le_add_right (Nat.mul_le_mul hd he) _
  have hh := codimension hf hg hf' hg' hc (by omega : d+(9-d) = 9)
    (by omega : e+(9-e) = 9) (by omega : e+(9-d-e) = 9-d) (by omega) hi hu hp
  exact Nat.not_succ_le_self _ (count_product (by omega : d+(9-d) = 9)
    (by omega : e+(9-e) = 9) (by omega : e+(9-d-e) = 9-d) hh)


theorem line_or_bound (hf : f.IsHomogeneous d) (hn : f ≠ 0) (hd : d ≤ 3)
    {z : V} (hz : z ≠ 0) :
    Bound (fun v => eval v f = 0 ∧ ev z v = 0) d ∨
      ∃ q : Pol, 1 ≤ d ∧ q.IsHomogeneous (d-1) ∧ q ≠ 0 ∧ f = lin z * q := by
  by_cases hc : IsRelPrime f (lin z)
  · left
    have he := intersection hf (lin_degree z) hn (lin_ne hz) hc hd (by decide)
    rw [mul_one] at he
    exact he.mono (fun v _ hv => ⟨hv.1,(eval_lin _ _).trans hv.2⟩)
  right
  obtain ⟨k,p,a,b,hl,h₁,h₂,_,ha,hb,_,_,bn,ef,eg⟩ :=
    split_common hf (lin_degree z) hn (lin_ne hz) hc
  have ek : k = 1 := by omega
  subst k
  obtain ⟨c,hc,hb'⟩ := constant hb bn
  rw [hb'] at eg
  have he : f = lin z * (C c⁻¹ * a) := by
    rw [eg,ef,mul_assoc,← mul_assoc (C c),← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  refine ⟨_,h₁,ha.C_mul _,?_,he⟩
  exact fun h0 => hn (by rw [he,h0,mul_zero])

theorem line_alternative (hf : f.IsHomogeneous d) (hn : f ≠ 0) (hd : d ≤ 3)
    {z : V} (hz : z ≠ 0) :
    Bound (fun v => eval v f = 0 ∧ ev z v = 0) d ∨ ∀ v, ev z v = 0 → eval v f = 0 := by
  rcases line_or_bound hf hn hd hz with h | ⟨q,_,_,_,he⟩
  · exact Or.inl h
  exact Or.inr fun v hv => by rw [he,map_mul,eval_lin,hv,zero_mul]

theorem linear_divides (hf : f.IsHomogeneous d) (hn : f ≠ 0) (hd : d ≤ 3)
    {z : V} (hz : z ≠ 0) (h : ∀ v, ev z v = 0 → eval v f = 0) :
    ∃ q : Pol, 1 ≤ d ∧ q.IsHomogeneous (d-1) ∧ q ≠ 0 ∧ f = lin z * q := by
  rcases line_or_bound hf hn hd hz with he | he
  · let P : Plane := ⟨_,plane_dim hz⟩
    exact (P.not_few (he.few.mono fun v _ hv => ⟨h v (LinearMap.mem_ker.mp hv),
      LinearMap.mem_ker.mp hv⟩)).elim
  exact he

/-- A quadratic either splits or has at most two zeros on each line. -/
def Conic (q : Pol) : Prop :=
  q.IsHomogeneous 2 ∧ q ≠ 0 ∧ ∀ z : V, z ≠ 0 →
    Bound (fun v => eval v q = 0 ∧ ev z v = 0) 2

lemma quadratic_cases {q : Pol} (hq : q.IsHomogeneous 2) (hn : q ≠ 0) :
    Conic q ∨ ∃ x y : V, x ≠ 0 ∧ y ≠ 0 ∧ q = lin x * lin y := by
  by_cases hs : Conic q
  · exact Or.inl hs
  right
  have he : ¬ ∀ z : V, z ≠ 0 → Bound (fun v => eval v q = 0 ∧ ev z v = 0) 2 :=
    fun ht => hs ⟨hq,hn,ht⟩
  push Not at he
  obtain ⟨x,hx,hb⟩ := he
  obtain ⟨r,_,hr,hr',h₁⟩ := (line_or_bound hq hn (by decide) hx).resolve_left hb
  obtain ⟨y,hy,rfl⟩ := linear_repr hr hr'
  exact ⟨x,y,hx,hy,h₁⟩

lemma Conic.no_factor {q r : Pol} (H : Conic q) {x : V} (hx : x ≠ 0) (he : q = lin x * r) :
    False := by
  let P : Plane := ⟨_,plane_dim hx⟩
  apply P.not_few
  apply (H.2.2 x hx).few.mono
  intro v _ hv
  have hz := LinearMap.mem_ker.mp hv
  exact ⟨by rw [he,map_mul,eval_lin,hz,zero_mul],hz⟩

theorem quad_divides {q : Pol} (H : Conic q) (hf : f.IsHomogeneous 3) (hn : f ≠ 0)
    (he : ¬ IsRelPrime f q) : ∃ z : V, z ≠ 0 ∧ f = q * lin z := by
  obtain ⟨k,p,a,b,hl,_,h₂,hp,ha,hb,pn,_,bn,ef,eg⟩ :=
    split_common hf H.1 hn H.2.1 he
  interval_cases k
  · obtain ⟨x,hx,rfl⟩ := linear_repr hp pn
    exact (H.no_factor hx eg).elim
  · obtain ⟨c,hc,rfl⟩ := constant hb bn
    have e : f = q * (C c⁻¹ * a) := by
      rw [eg,ef,mul_assoc,← mul_assoc (C c),← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
    obtain ⟨z,hz,he'⟩ := linear_repr (ha.C_mul c⁻¹)
      (fun h₀ => hn (by rw [e,h₀,mul_zero]))
    exact ⟨z,hz,by rw [e,he']⟩

end
end Forms
end QR3
end PU2
