module

public import PU2.QutritRank3BranchConic

@[expose] public section


/-!
# Tangent reduction on the target conic

Let the branching point a lie on AC = B². Any quadratic product XY
of equations through a restricts on that conic to a multiple of the
tangent by a linear form. Indeed, modulo the tangent the product
and the conic equation both become multiples of the same square.
This gives a quadratic test for an arbitrary third row, with no
choice of rational parameter or exceptional affine chart.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open MvPolynomial Forms
variable {a b : V} {e : Frame}

namespace FrameQuad

def tangent (e : Frame) (a : V) : V :=
  ev e.c a • e.a + (-(2 * ev e.b a)) • e.b + ev e.a a • e.c

lemma tangent_value (e : Frame) (a v : V) : ev (tangent e a) v =
    ev e.c a * ev e.a v - 2 * ev e.b a * ev e.b v + ev e.a a * ev e.c v := by
  rw [ev_comm,tangent,map_add,map_add,map_smul,map_smul,map_smul,
    ev_comm v e.a,ev_comm v e.b,ev_comm v e.c]
  simp only [smul_eq_mul,neg_mul,sub_eq_add_neg]

lemma tangent_ne (e : Frame) (ha : a ≠ 0) : tangent e a ≠ 0 := by
  intro he
  obtain ⟨h₁,h₂,h₃⟩ := triple_cancel e.li he
  have hb : ev e.b a = 0 := by linear_combination -h₂ / 2
  exact ha (QSkew.frame_eq e (h₃.trans (map_zero _).symm)
    (hb.trans (map_zero _).symm) (h₁.trans (map_zero _).symm))

lemma tangent_at (hq : eval a (form e) = 0) : ev (tangent e a) a = 0 := by
  rw [tangent_value]
  rw [value] at hq
  linear_combination 2 * hq

lemma tangent_square (hq : eval a (form e) = 0) (ht : ev (tangent e a) b = 0) (r s : ℂ) :
    eval (r • a + s • b) (form e) = s^2 * eval b (form e) := by
  rw [value] at hq
  rw [tangent_value] at ht
  simp only [value,map_add,map_smul,smul_eq_mul]
  linear_combination r^2 * hq + r*s * ht

lemma tangent_off (ha : a ≠ 0) (hq : eval a (form e) = 0)
    (hu : u ≠ 0) (huq : eval u (form e) = 0) (hr : ray u ≠ ray a) :
    ev (tangent e a) u ≠ 0 := by
  intro ht
  have hn := tangent_ne e ha
  apply no_line e _ hn
  intro v hv
  obtain ⟨r,s,rfl⟩ := mix_of_mem (li_of_ne_ray ha hu (Ne.symm hr)) (plane_dim hn)
    (LinearMap.mem_ker.mpr (tangent_at hq)) (LinearMap.mem_ker.mpr ht) (LinearMap.mem_ker.mpr hv)
  rw [tangent_square hq ht,huq,mul_zero]

/-- On the conic, a product of linear forms vanishing at a can be
written as the tangent times a linear form. -/
theorem lift_product (ha : a ≠ 0) (hq : eval a (form e) = 0)
    (hx : ev x a = 0) (hy : ev y a = 0) :
    ∃ p : Pol, p.IsHomogeneous 1 ∧ ∀ u, eval u (form e) = 0 →
      ev x u * ev y u = ev (tangent e a) u * eval u p := by
  have hn := tangent_ne e ha
  obtain ⟨b,hb,hi⟩ := second_of_two (plane_dim hn).ge ha
  have ht := LinearMap.mem_ker.mp hb
  have hn' : eval b (form e) ≠ 0 :=
    fun he => tangent_off ha hq (pairLI_right_ne hi) he (Ne.symm (ne_ray_of_li hi)) ht
  let c := (ev x b * ev y b) / eval b (form e)
  have hc : c * eval b (form e) = ev x b * ev y b := div_mul_cancel₀ _ hn'
  let f := lin x * lin y - C c * form e
  have hf : f.IsHomogeneous 2 :=
    ((lin_degree x).mul (lin_degree y)).sub ((degree e).C_mul c)
  have hv (v : V) (hvt : ev (tangent e a) v = 0) : eval v f = 0 := by
    obtain ⟨r,s,rfl⟩ := mix_of_mem hi (plane_dim hn) (LinearMap.mem_ker.mpr (tangent_at hq))
      hb (LinearMap.mem_ker.mpr hvt)
    unfold f
    rw [map_sub,map_mul,map_mul,eval_C,tangent_square hq ht,eval_lin,eval_lin]
    simp only [map_add,map_smul,smul_eq_mul,hx,hy,mul_zero,zero_add]
    linear_combination -s^2 * hc
  obtain ⟨p,hp,he⟩ : ∃ p : Pol, p.IsHomogeneous 1 ∧ f = lin (tangent e a) * p := by
    by_cases h₀ : f = 0
    · exact ⟨0,isHomogeneous_zero _ _ _,by rw [h₀,mul_zero]⟩
    obtain ⟨p,_,hp,_,he⟩ := linear_divides hf h₀ (by decide) hn hv
    exact ⟨p,hp,he⟩
  refine ⟨p,hp,?_⟩
  intro u hu
  have hh := congrArg (eval u) he
  unfold f at hh
  rwa [map_sub,map_mul,map_mul,map_mul,hu,mul_zero,sub_zero,eval_lin,eval_lin,eval_lin] at hh

/-- The common kernel of the two evaluated rows, away from a. -/
def choice (e : Frame) (r s : ℂ) : V :=
  (s*s) • e.dual 0 - (r*s) • e.dual 1 + (r*r) • e.dual 2

lemma choice_values (e : Frame) (r s : ℂ) :
    ev e.a (choice e r s) = s*s ∧ ev e.b (choice e r s) = -(r*s) ∧
    ev e.c (choice e r s) = r*r := by
  simp only [choice,map_add,map_sub,map_smul,smul_eq_mul]
  simp [ev_comm e.a,ev_comm e.b,ev_comm e.c,Frame.dual_a,Frame.dual_b,Frame.dual_c]

lemma choice_ne (e : Frame) {r s : ℂ} (hn : r ≠ 0 ∨ s ≠ 0) : choice e r s ≠ 0 := by
  intro he
  obtain ⟨ha,_,hc⟩ := choice_values e r s
  rw [he,map_zero] at ha hc
  exact hn.elim (fun h => mul_ne_zero h h hc.symm) (fun h => mul_ne_zero h h ha.symm)

lemma pair_rows (e : Frame) {r s : ℂ} (hn : r ≠ 0 ∨ s ≠ 0) :
    LinearIndependent ℂ ![r • e.a + s • e.b,r • e.b + s • e.c] := by
  apply LinearIndependent.pair_iff.mpr
  intro b c he
  have hh : (b*r) • e.a + (b*s+c*r) • e.b + (c*s) • e.c = 0 := by
    rw [add_smul]
    simpa only [smul_add,smul_smul,add_assoc] using he
  obtain ⟨h₁,h₂,h₃⟩ := triple_cancel e.li hh
  rcases hn with hr | hs
  · have hb := (mul_eq_zero.mp h₁).resolve_right hr
    rw [hb,zero_mul,zero_add] at h₂
    exact ⟨hb,(mul_eq_zero.mp h₂).resolve_right hr⟩
  have hc := (mul_eq_zero.mp h₃).resolve_right hs
  rw [hc,zero_mul,add_zero] at h₂
  exact ⟨(mul_eq_zero.mp h₂).resolve_right hs,hc⟩

lemma choice_ray (e : Frame) {r s : ℂ} (hn : r ≠ 0 ∨ s ≠ 0) (hv : v ≠ 0)
    (h₁ : r * ev e.a v + s * ev e.b v = 0) (h₂ : r * ev e.b v + s * ev e.c v = 0) :
    ray v = ray (choice e r s) := by
  have aux (u : V) (hu : u ≠ 0) (ha : r * ev e.a u + s * ev e.b u = 0)
      (hb : r * ev e.b u + s * ev e.c u = 0) :
      ray u = ray (normal (r • e.a + s • e.b) (r • e.b + s • e.c)) := by
    apply normal_unique (pair_rows e hn) hu
    · rw [map_add,map_smul,map_smul,ev_comm u e.a,ev_comm u e.b]
      exact ha
    · rw [map_add,map_smul,map_smul,ev_comm u e.b,ev_comm u e.c]
      exact hb
  obtain ⟨ha,hb,hc⟩ := choice_values e r s
  apply (aux v hv h₁ h₂).trans
  symm
  exact aux _ (choice_ne e hn) (by rw [ha,hb]; ring) (by rw [hb,hc]; ring)

lemma row_value (M : Pair) (u v : V) :
    M ⬝ᵥ tensorVecQ u v = ev (lastEval v M) u := by
  rw [Table.dot_last,ev_comm]

/-- The tangent is common to the tests of *every* row. -/
theorem lift_row (ha : a ≠ 0) (hq : eval a (form e) = 0)
    (hx : ev x a = 0) (hy : ev y a = 0) (M : Pair) :
    ∃ p : Pol, p.IsHomogeneous 2 ∧ ∀ u, eval u (form e) = 0 →
      M ⬝ᵥ tensorVecQ u (choice e (ev x u) (ev y u)) = ev (tangent e a) u * eval u p := by
  obtain ⟨p,hp,ep⟩ := lift_product ha hq hy hy
  obtain ⟨q,hq',eq⟩ := lift_product ha hq hx hy
  obtain ⟨r,hr,er⟩ := lift_product ha hq hx hx
  let l (i : Fin 3) := lastEval (e.dual i) M
  refine ⟨p * lin (l 0) - q * lin (l 1) + r * lin (l 2),
    ((hp.mul (lin_degree _)).sub (hq'.mul (lin_degree _))).add (hr.mul (lin_degree _)),?_⟩
  intro u hu
  rw [choice,tensor_add_right,tensor_sub_right,tensor_scale_right,tensor_scale_right,
    tensor_scale_right,dotProduct_add,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,row_value,row_value,row_value]
  simp only [smul_eq_mul,ep u hu,eq u hu,er u hu,map_add,map_sub,map_mul,eval_lin,l]
  ring

end FrameQuad
end
end QR3
end PU2
