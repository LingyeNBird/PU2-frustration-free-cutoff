module

public import PU2.QutritRank5Complete
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section


/-!
# Cubics supported off a quadratic cone

On a line through a regular point, the middle-bond obstruction is a cubic.
Its two annihilation identities make a prescribed coefficient zero. Two
distinct roots of the quadratic would kill the leading coefficient as well.
This proves the double-line assertion without a classification of conics.
-/

namespace PU2.PeriodicFive

noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A homogeneous cubic, tested only on affine lines. -/
def Cubic (p : V → ℂ) : Prop :=
  ∀ x y : V, ∃ b c : ℂ, ∀ t : ℂ,
    p (x + t • y) = p x + t*b + t^2*c + t^3*p y

lemma cubic_zero : Cubic (V := V) (fun _ => 0) := by
  intro _ _
  exact ⟨0,0,by simp⟩

lemma Cubic.add {p q : V → ℂ} (hp : Cubic p) (hq : Cubic q) :
    Cubic (fun x => p x + q x) := by
  intro x y
  obtain ⟨b,c,h⟩ := hp x y
  obtain ⟨d,e,k⟩ := hq x y
  refine ⟨b+d,c+e,fun t => ?_⟩
  dsimp only
  rw [h,k]
  ring

lemma Cubic.scale {p : V → ℂ} (hp : Cubic p) (a : ℂ) :
    Cubic (fun x => a * p x) := by
  intro x y
  obtain ⟨b,c,h⟩ := hp x y
  refine ⟨a*b,a*c,fun t => ?_⟩
  dsimp only
  rw [h]
  ring

lemma cubic_sum {ι : Type} (s : Finset ι) (f : ι → V → ℂ) (hf : ∀ i, Cubic (f i)) :
    Cubic (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (cubic_zero (V := V))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

lemma cubic_triple (p q r : V →ₗ[ℂ] ℂ) : Cubic (fun x => p x * q x * r x) := by
  intro x y
  refine ⟨p y*q x*r x + p x*q y*r x + p x*q x*r y,
    p y*q y*r x + p y*q x*r y + p x*q y*r y, fun t => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  ring

abbrev Form (E : Type) [AddCommGroup E] [Module ℂ E] := E →ₗ[ℂ] E →ₗ[ℂ] ℂ

/-- Dependence on the parameter is cubic and the form kills the parameter
on both sides. -/
structure Seam (D : V → Form V) : Prop where
  cubic : ∀ x y, Cubic (fun z => D z x y)
  left : ∀ z y, D z z y = 0
  right : ∀ z x, D z x z = 0

lemma Seam.line {D : V → Form V} (h : Seam D) (v u : V) (t : ℂ) :
    D (v + t • u) v v = t^2 * D (v + t • u) u u := by
  have h1 := h.left (v + t • u) v
  have h2 := h.right (v + t • u) u
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1 h2
  linear_combination h1 - t * h2

lemma Seam.two_roots {D : V → Form V} (h : Seam D) (v u : V) (t : ℂ) (ht : t ≠ 0)
    (hpos : D (v + t • u) = 0) (hneg : D (v + (-t) • u) = 0) :
    D u v v = 0 := by
  obtain ⟨a,b,hf⟩ := h.cubic v v v u
  obtain ⟨c,d,hg⟩ := h.cubic u u v u
  have eq (s : ℂ) :
      D v v v + s*a + s^2*b + s^3*D u v v =
      s^2*(D v u u + s*c + s^2*d + s^3*D u u u) := by
    rw [← hf s, ← hg s]
    exact h.line _ _ _
  have ha : a = 0 := by
    linear_combination (2/3 : ℂ) * (eq 1) - (2/3 : ℂ) * (eq (-1)) -
      (1/12 : ℂ) * (eq 2) + (1/12 : ℂ) * (eq (-2)) - 4 * h.left u u
  dsimp only at hf
  have hp := hf t
  have hm := hf (-t)
  rw [hpos, LinearMap.zero_apply, LinearMap.zero_apply, ha] at hp
  rw [hneg, LinearMap.zero_apply, LinearMap.zero_apply, ha] at hm
  apply (mul_eq_zero.mp (show t^3 * D u v v = 0 from ?_)).resolve_left (pow_ne_zero _ ht)
  linear_combination (hm - hp) / 2

/-- A product of two quadratic forms cannot vanish identically if both
are nonzero. This version needs only four evaluations. -/
private lemma product_zero_scalar (a b c d e : ℂ) (he : e ≠ 0)
    (h : ∀ t : ℂ, (a+t*b)*(c+t*d+t^2*e)=0) : a = 0 := by
  have hb : b*e = 0 := by
    linear_combination (h 2 - 3 * h 1 + 3 * h 0 - h (-1)) / 6
  have hb0 := (mul_eq_zero.mp hb).resolve_right he
  apply (mul_eq_zero.mp (show a*e = 0 from ?_)).resolve_right he
  linear_combination (h 1 + h (-1) - 2*h 0)/2 - d * hb0

lemma form_line (f : Form V) (v w : V) (t : ℂ) :
    f (v+t•w) (v+t•w) = f v v + t*(f w v + f v w) + t^2*f w w := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma product_zero_form (f g : Form V) (w : V) (hw : g w w ≠ 0)
    (hz : ∀ v, f v v * g v v = 0) : ∀ v, f v v = 0 := by
  intro v
  have hw' := (mul_eq_zero.mp (hz w)).resolve_right hw
  refine product_zero_scalar (f v v) (f w v + f v w) (g v v) (g w v + g v w) (g w w)
    hw ?_
  intro t
  simpa only [form_line f v w t, form_line g v w t, hw', mul_zero, add_zero] using hz (v+t•w)

def polarAt (q : Form V) (u : V) : V →ₗ[ℂ] ℂ :=
  (2*q u u)⁻¹ • (q u + q.flip u)

lemma polarAt_apply (q : Form V) (u v : V) :
    polarAt q u v = (2*q u u)⁻¹ * (q u v + q v u) := rfl

lemma polarAt_self (q : Form V) {u : V} (h : q u u ≠ 0) : polarAt q u u = 1 := by
  rw [polarAt_apply, ← two_mul, inv_mul_cancel₀ (by exact mul_ne_zero two_ne_zero h)]

def projectAway (q : Form V) (u : V) : V →ₗ[ℂ] V where
  toFun v := v - polarAt q u v • u
  map_add' x y := by simp only [map_add, add_smul]; abel
  map_smul' a x := by simp [smul_sub,mul_smul]

lemma centered (q : Form V) {u : V} (h : q u u ≠ 0) (v : V) :
    q u (projectAway q u v) + q (projectAway q u v) u = 0 := by
  change q u (v - polarAt q u v • u) + q (v - polarAt q u v • u) u = 0
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,polarAt_apply]
  field_simp
  ring

def pull (q : Form V) (p : V →ₗ[ℂ] V) : Form V :=
  { toFun := fun x => (q (p x)).comp p
    map_add' := by intro x y; ext z; simp
    map_smul' := by intro c x; ext z; simp }

/-- A nonzero diagonal of the obstruction at a regular point forces
the conic of rank loss to be a double line. -/
theorem Seam.square {D : V → Form V} (h : Seam D)
    (q : Form V) (u w : V) (hu : q u u ≠ 0) (hw : D u w w ≠ 0)
    (hd : ∀ v, q v v = 0 → D v = 0) :
    ∀ v, q v v = q u u * polarAt q u v ^ 2 := by
  let p := projectAway q u
  have hz (v : V) : q (p v) (p v) * D u v v = 0 := by
    by_cases he : q (p v) (p v) = 0
    · rw [he,zero_mul]
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-q (p v) (p v) / q u u)
      (by decide : (0 : ℕ) < 2)
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
      exact div_ne_zero (neg_ne_zero.mpr he) hu ht.symm
    have root (s : ℂ) (hs : s^2 = t^2) : D (p v + s • u) = 0 := by
      apply hd
      rw [form_line,hs,ht,show q u (p v) + q (p v) u = 0 from centered q hu v]
      field_simp
      ring
    have h0 := h.two_roots (p v) u t ht0 (root t rfl) (root (-t) (by ring))
    change D u (v - polarAt q u v • u) (v - polarAt q u v • u) = 0 at h0
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      h.left, h.right, mul_zero, sub_zero] at h0
    rw [h0, mul_zero]
  have hz' := product_zero_form (pull q p) (D u) w hw hz
  intro v
  have he : q (p v) (p v) = 0 := hz' v
  have hv : p v + polarAt q u v • u = v := sub_add_cancel _ _
  calc
    q v v = q (p v + polarAt q u v • u) (p v + polarAt q u v • u) := by rw [hv]
    _ = _ := by
      rw [form_line, he, show q u (p v) + q (p v) u = 0 from centered q hu v]
      ring

end

end PU2.PeriodicFive
