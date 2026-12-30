module

public import PU2.QutritRank3G10NoPlaneAffineSource
public import PU2.QutritRank3G10NoPlaneAffinePencil
public import PU2.QutritRank3ProductCycles

@[expose] public section


/-!
# The common binary root and the two tangencies

Order the edges so the first target is the second source. At this
target the first pair has only one active row. To see that it is
independent from the other pair, use the first binary mode and then
two prescribed middle contractions. The inactive row on the continued
second target gives the tangent equation. Reversal supplies the
incompatible second tangent, unless a four-cycle exists.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
open Filter
variable (A : Split h z)

/-- A continuation of the target with first-frame coordinates (r,s)
by the binary slope t. -/
structure Continues (r s t : ℂ) : Prop where
  fst : A.Xc r s = r*s*t
  snd : A.Yc r s*t = r*s

namespace Continues
variable {A : Split h z} {r s t : ℂ}

lemma first (H : A.Continues r s t) : A.Xc r s * (1,t).1 = r*s*(1,t).2 := by
  simpa using H.fst

lemma second (H : A.Continues r s t) : A.Yc r s * (1,t).2 = r*s*(1,t).1 := by
  simpa using H.snd

lemma nz (H : A.Continues r s t) (hr : r ≠ 0) (hs : s ≠ 0) : t ≠ 0 := by
  intro ht
  exact mul_ne_zero hr hs (H.snd.symm.trans (by rw [ht,mul_zero]))

lemma disc (H : A.Continues r s t) : A.disc r s = 0 := by
  rw [Split.disc,H.fst]
  linear_combination r*s * H.snd

lemma edge (H : A.Continues r s t) :
    tensorVecQ (A.succAt r s) (A.model.bin (1,t)) ∈ opKerQ h := by
  rw [A.incoming,A.X_succAt,A.Y_succAt,ev_comm _ z,succAt,A.e.point_z]
  exact ⟨H.first,H.second⟩

lemma kill (H : A.Continues r s t) (w : Bi) :
    (A.mat r s w).1 + t*(A.mat r s w).2 = 0 := by
  simp only [mat,H.fst]
  linear_combination w.2 * H.snd

def word (H : A.Continues r s t) : A.Input := A.product r s (1,t) H.first H.second

lemma test (H : A.Continues r s t) (q ν : Tri) :
    A.T q ν H.word = evaluate q r s •
      ((A.B*s*ν.2.1-A.D*r*ν.2.2) • A.E (1,t) +
       (A.B*s*ν.2.2-A.D*r*ν.1) • A.F (1,t)) := A.product_T _ _ _ _ _ _ _

lemma fixed_zero (H : A.Continues r s t)
    (hz : (A.d*r-A.b*s)*(A.a*s-A.c*r) = 0) (i : Bi) :
    A.fixed i H.word = 0 := A.fixed_product i _ _ _ _ _ hz

end Continues

lemma next₂_continues (hb : A.b ≠ 0) (he : A.next₂ = A.Q₂) :
    A.Continues A.b A.d A.Q₂.1 := by
  have h₁ : A.Xc A.b A.d/(A.b*A.d) = A.Q₂.1 := congrArg Prod.fst he
  have h₂ : A.Yc A.b A.d/(A.b*A.d) = A.Q₂.2 := congrArg Prod.snd he
  rw [div_eq_iff (mul_ne_zero hb A.d0)] at h₁ h₂
  constructor
  · exact h₁.trans (mul_comm _ _)
  · have hB := A.B0
    have hD := A.D0
    have hd := A.d0
    rw [h₂]
    dsimp only [Q₂]
    field_simp

lemma cont₂_of_bad (hb : A.b ≠ 0) (hg : ¬ A.good₂) :
    A.Continues A.b A.d A.next₂.1 := by
  have h := not_not.mp hg
  have hd := A.d0
  constructor <;> dsimp only [next₂]
  · exact (mul_div_cancel₀ _ (mul_ne_zero hb hd)).symm
  · unfold disc at h
    field_simp
    linear_combination h

lemma cont₁_of_bad (hc : A.c ≠ 0) (hg : ¬ A.good₁) :
    A.Continues A.a A.c A.next₁.1 := by
  have h := not_not.mp hg
  have ha := A.a0
  constructor <;> dsimp only [next₁]
  · exact (mul_div_cancel₀ _ (mul_ne_zero ha hc)).symm
  · unfold disc at h
    field_simp
    linear_combination h


section Common
variable (hb : A.b ≠ 0) (hc : A.c = 0)

include hc in
lemma common_row (j : Bi) (x : A.Input) :
    A.test e₁ j x = (A.D*A.a^3) •
      ((-(A.Yw j)) • A.M₂ (A.Ycut x) + (j.1*j.2) • A.M₂ (A.Xcut x)) := by
  have h₁ : A.con e₁ = (A.D*A.a^2) • A.bin₂ := by
    rw [A.con_e₁]
    simp only [hc,Xc,Yc,bin₂,Prod.smul_mk,smul_eq_mul]
    ext <;> ring
  have h₂ : A.quad e₁ (A.col j) = A.a • ((-A.Yw j) • A.binaryQuad +
      (j.1*j.2) • A.lift₂) := by
    simp only [quad,iX,iY,e₁,col,hc,binaryQuad,lift₂,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
    ext <;> ring
  rw [test,h₁,h₂,T_scale_left,T_scale_right,T_add_left,T_scale_left,T_scale_left,T_h₂,T_lift₂]
  module

include hc in
lemma common_kill {t : ℂ} (H : A.Continues A.b A.d t) (j : Bi) (x : A.Input) :
    (A.test e₁ j x).1 + t*(A.test e₁ j x).2 = 0 := by
  rw [A.common_row hc]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add,M₂]
  linear_combination -(A.D*A.a^3*A.Yw j) * H.kill (A.Ycut x) +
    A.D*A.a^3*(j.1*j.2) * H.kill (A.Xcut x)

def restrictPair (i : Bi) (x : A.Input) : Bi :=
  ((A.test e₁ i x).2,(A.test i e₁ x).1)

include hb hc in
lemma rank_at_source (hf : A.Fails) :
    ∃ x y : A.Input, wedge (A.restrictPair A.src₁ x) (A.restrictPair A.src₁ y) ≠ 0 := by
  obtain ⟨x,hx,hx'⟩ := A.lift_cuts (1,0) 0
  obtain ⟨y,hy,hy'⟩ := A.lift_cuts 0 (1,0)
  have hh := A.common_fixed hf hc hb
  rw [A.move₁ hb] at hh
  have hw : A.Yw A.src₁ / (-A.b*A.a) = -A.b/A.a := congrArg Prod.snd hh
  have hyw : A.Yw A.src₁ ≠ 0 := by
    intro hz
    rw [hz,zero_div] at hw
    exact div_ne_zero (neg_ne_zero.mpr hb) A.a0 hw.symm
  have he : (A.test A.src₁ e₁ x).1 ≠ 0 := by
    rw [A.fixed₁,A.fixed_src₁,hx]
    simp only [Prod.smul_fst,smul_eq_mul,M₁,mat,Xc,hc,
      zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,add_zero,mul_one,sub_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr A.B0) A.delta0)
      (neg_ne_zero.mpr hb)) (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero A.B0
      (pow_ne_zero 2 A.delta0))) (mul_ne_zero (mul_ne_zero hb A.D0) (pow_ne_zero 2 A.a0)))
  have hz : (A.test A.src₁ e₁ y).1 = 0 := by
    rw [A.fixed₁,A.fixed_src₁,hy]
    simp [M₁,mat]
  have hu : (A.test e₁ A.src₁ y).2 ≠ 0 := by
    rw [A.common_row hc,hy,hy']
    simp only [M₂,mat,Prod.smul_snd,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
      smul_eq_mul,mul_zero,mul_one,zero_sub,sub_self,add_zero]
    exact mul_ne_zero (mul_ne_zero A.D0 (pow_ne_zero 3 A.a0))
      (mul_ne_zero (neg_ne_zero.mpr hyw) (neg_ne_zero.mpr (mul_ne_zero hb A.d0)))
  refine ⟨x,y,?_⟩
  simp only [wedge,restrictPair,hz,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero he hu)

lemma restrict_curve {i : ℂ → Bi} (hi : Curve i) (x : A.Input) :
    Curve fun t => A.restrictPair (i t) x :=
  Model.paired (Model.snd_curve (A.test_curve (Curve.const e₁) hi x))
    (Model.fst_curve (A.test_curve hi (Curve.const e₁) x))

include hb hc in
lemma rank_three (hf : A.Fails) :
    ∃ j : Bi, j.1*j.2 ≠ 0 ∧ ∀ p : ℂ, ∀ q : Bi,
      (∀ x, p*(A.test e₁ j x).2 + dot q (A.test j e₁ x) = 0) → p = 0 ∧ q = 0 := by
  obtain ⟨x,y,hh⟩ := A.rank_at_source hb hc hf
  let i : ℂ → Bi := fun t => (-A.b,A.a+t)
  have hi : Curve i := curve_two (Scalar.const _)
    ((Scalar.const _).add Scalar.param)
  have hm := (wedge_curve (A.restrict_curve hi x) (A.restrict_curve hi y)).generic_ne
    (u := 0) (by simpa only [i,add_zero,src₁] using hh)
  have hs := ((Scalar.const A.a).add Scalar.param).generic_ne (u := 0) (by simpa using A.a0)
  obtain ⟨s,hw,ht,ha⟩ := (hm.and (nonzero_param.and hs)).exists
  have hx : A.iX (i s) ≠ 0 := by
    rw [show A.iX (i s) = A.b*s by dsimp [i,iX]; ring]
    exact mul_ne_zero hb ht
  have hy : A.iY (i s) ≠ 0 := by
    rw [show A.iY (i s) = A.d*(A.a+s) by simp [i,iY,hc]]
    exact mul_ne_zero A.d0 ha
  refine ⟨i s,mul_ne_zero (neg_ne_zero.mpr hb) ha,?_⟩
  intro p q he
  have hq : q.2 = 0 := by
    have h₀ := he A.mode₁
    have Hz : A.test e₁ (i s) A.mode₁ = 0 := by rw [A.modes₁]; simp [e₁,iY,hc]
    rw [Hz,Prod.snd_zero,mul_zero,zero_add,A.modes₁,dot_smul] at h₀
    have h₁ : -A.B*A.delta*(i s).1 ≠ 0 := mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr A.B0) A.delta0) (neg_ne_zero.mpr hb)
    rw [leftAt,A.fixed_quad₁] at h₀
    have h₂ : dot q A.dir₁ = 0 := (mul_eq_zero.mp h₀).resolve_left
      (mul_ne_zero (mul_ne_zero hx hy) (show ((-A.B*A.delta*(i s).1) • A.binaryQuad).2.2 ≠ 0 from
        mul_ne_zero h₁ (mul_ne_zero (neg_ne_zero.mpr A.a0) hb)))
    simp only [dir₁,dot,hc,mul_zero,zero_add] at h₂
    exact (mul_eq_zero.mp h₂).resolve_right (neg_ne_zero.mpr (mul_ne_zero A.D0 A.a0))
  have hm' (z : A.Input) : dot (p,q.1) (A.restrictPair (i s) z) = 0 := by
    simpa only [dot,restrictPair,hq,zero_mul,add_zero] using he z
  have hu := annihilate hw (hm' x) (hm' y)
  exact ⟨congrArg Prod.fst hu,Prod.ext (congrArg Prod.snd hu) hq⟩


include hc in
lemma common_slope {t : ℂ} (H : A.Continues A.b A.d t) (j : Bi) :
    dot (1,t) (A.slope j H.word) =
      (-(j.1*j.2*A.d*A.delta^2))*(A.D*A.a^2)*
        (A.a*A.B*A.d^2-A.D*A.b^2*(A.b+A.d*t^2)) := by
  rw [slope,H.test,H.test,A.eval₂,A.eval₂,A.con_e₁]
  simp only [iY,e₁,e₂,col,hc,zero_mul,mul_zero,zero_add,add_zero,mul_one,neg_zero,
    Xc,Yc,zero_smul,zero_pow (by decide : 2 ≠ 0)]
  simp only [dot,E,F,hc,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

include hb hc in
lemma tangent_eq (hf : A.Fails) {t : ℂ} (H : A.Continues A.b A.d t) :
    A.a*A.B*A.d^2-A.D*A.b^2*(A.b+A.d*t^2) = 0 := by
  obtain ⟨j,hj,hr⟩ := A.rank_three hb hc hf
  have hd := first_derivative (F := fun s => A.test (1,s) j) (G := fun s => A.test j (1,s))
    (f₀ := A.test e₁ j) (f₁ := A.slope j) t (A.test_jet j)
    (fun x => A.test_curve (Curve.const j) (curve_two (Scalar.const 1) Scalar.param) x)
    (Eventually.of_forall (fun s => hf (1,s) j)) (A.common_kill hc H j)
  have hz : A.test e₁ j H.word = 0 := by
    rw [test,H.test,A.eval₂]
    simp [e₁,iY,hc]
  have he : A.test j e₁ H.word = 0 := by
    rw [A.fixed₁,H.fixed_zero (by ring),smul_zero]
  have hw : dot (1,t) (A.slope j H.word) = 0 := by
    rw [dot,one_mul]
    exact hd.row_zero hr H.word (congrArg Prod.snd hz) he
  rw [A.common_slope hc H] at hw
  exact (mul_eq_zero.mp hw).resolve_left (mul_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hj A.d0) (pow_ne_zero _ A.delta0)))
    (mul_ne_zero A.D0 (pow_ne_zero _ A.a0)))

include hb hc in
lemma tangent (hf : A.Fails) (hr : A.reverse.Fails) :
    A.B*A.d^2*(A.D*A.a-A.B*A.d) = A.D^2*A.b^3 := by
  have he := A.tangent_eq hb hc hf (A.next₂_continues hb (A.reverse_common hr hc hb))
  have hd := A.D0
  dsimp only [Q₂] at he
  field_simp at he
  linear_combination he

include hb hc in
lemma tangent_pair (hf : A.Fails) (hr : A.reverse.Fails) (hs : A.reverse.reverse.Fails) :
    A.D*A.a = -(A.B*A.d) := by
  have ht := A.tangent hb hc hf hr
  have hr' := A.reverse.tangent (A.reverse_b0 hb) (by rw [A.reverse_c,hc,neg_zero,zero_div]) hr hs
  rw [A.reverse_B,A.reverse_D,A.reverse_a,A.reverse_d,A.reverse_b] at hr'
  have hB := A.B0
  have hD := A.D0
  have hd := A.delta0
  field_simp at hr'
  have hu : A.a^2*(A.D*A.a-A.B*A.d) = A.B*A.b^3 := by linear_combination -hr'
  have hn : A.D*A.a - A.B*A.d ≠ 0 := by
    intro he
    rw [he,mul_zero] at ht
    exact mul_ne_zero (pow_ne_zero 2 hD) (pow_ne_zero 3 hb) ht.symm
  apply eq_neg_of_add_eq_zero_left
  apply (mul_eq_zero.mp (show (A.D*A.a+A.B*A.d)*(A.D*A.a-A.B*A.d) = 0 from ?_)).resolve_right hn
  apply mul_right_cancel₀ hn
  rw [zero_mul]
  linear_combination A.D^2 * hu - A.B * ht

include hb hc in
theorem common_impossible (hf : A.Fails) (hr : A.reverse.Fails) (hs : A.reverse.reverse.Fails) :
    False := by
  have ht := A.tangent_pair hb hc hf hr hs
  have hh := A.next₂_continues hb (A.reverse_common hr hc hb)
  have hm : A.model.bin A.src₁ = (-A.b) • A.model.bin (1,A.Q₂.1) := by
    have hu : A.a = -A.b*A.Q₂.1 := by
      have hD := A.D0
      dsimp only [Q₂]
      field_simp
      linear_combination ht
    apply QSkew.frame_eq A.e.forms
    · change ev A.e.x _ = ev A.e.x _
      rw [map_smul]
      change ev A.model.e.x _ = _ • ev A.model.e.x _
      rw [ev_comm,A.model.bin_x,ev_comm,A.model.bin_x]
      simp [src₁]
    · change ev A.e.y _ = ev A.e.y _
      rw [map_smul]
      change ev A.model.e.y _ = _ • ev A.model.e.y _
      rw [ev_comm,A.model.bin_y,ev_comm,A.model.bin_y]
      exact hu
    · change ev z _ = ev z _
      rw [map_smul,ev_comm,A.model.bin_z,ev_comm,A.model.bin_z,smul_zero]
  have he : tensorVecQ (A.succAt A.b A.d) (A.model.bin A.src₁) ∈ opKerQ h := by
    rw [hm,tensor_scale_right]
    exact Submodule.smul_mem _ _ hh.edge
  have hb' : A.model.bin A.src₁ ≠ 0 :=
    A.model.e.point_ne (Or.inl (neg_ne_zero.mpr hb))
  have h₂ : tensorVecQ A.e.b A.e.a ∈ opKerQ h := by
    rw [A.edge]
    change ev A.e.b A.f.y = 0 at hc
    simp [A.e.bz,A.e.ax,A.e.az,hc]
  exact no_four_cycle A.tab.sq.base.finite hb' A.e.nb A.e.na
    (A.succ_ne (Or.inl hb)) A.binary₁ h₂ A.unit₂ he

include hb hc in
theorem common : dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2 := by
  by_contra! hh
  have h₀ : ¬ dim (revOp (revOp h)) 5 ≤ 2 := by rw [twice_rev]; exact not_le.mpr hh.1
  exact A.common_impossible hb hc (A.failure (not_le.mpr hh.1))
    (A.reverse.failure (not_le.mpr hh.2)) (A.reverse.reverse.failure h₀)

include hb hc in
lemma tangent_only_first (hf : A.Fails) (hr : A.reverse.Fails) :
    A.D*A.a - A.B*A.d ≠ 0 := by
  intro he
  have hh := A.tangent hb hc hf hr
  rw [he,mul_zero] at hh
  exact mul_ne_zero (pow_ne_zero 2 A.D0) (pow_ne_zero 3 hb) hh.symm

end Common
end Split

/-- Hypothetical simultaneous failure. -/
structure Hard (h : TwoQuditOp 3) : Prop where
  front : ¬ dim h 5 ≤ 2
  back : ¬ dim (revOp h) 5 ≤ 2

lemma Hard.reverse (H : Hard h) : Hard (revOp h) :=
  ⟨H.back,by rw [twice_rev]; exact H.front⟩

lemma Hard.fail (H : Hard h) (A : Split h z) : A.Fails := A.failure H.front

lemma Hard.both (H : Hard h) (A : Split h z) : A.b ≠ 0 ∧ A.c ≠ 0 := by
  have hn : ¬ (dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2) := not_or.mpr ⟨H.front,H.back⟩
  constructor
  · intro hb
    exact hn (A.swap.common (A.one_cross.resolve_left (not_not.mpr hb)) hb)
  · intro hc
    exact hn (A.common (A.one_cross.resolve_right (not_not.mpr hc)) hc)

lemma Hard.normal (H : Hard h) (A : Split h z) : ∃ S : Split h z, S.Normal ∧ S.c ≠ 0 := by
  obtain ⟨S,hs⟩ := A.choose_normal
  exact ⟨S,hs,(H.both S).2⟩

end
end PU2.QR3.G10NoPlane
