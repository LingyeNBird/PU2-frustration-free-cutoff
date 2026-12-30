module

public import PU2.QutritRank4SeparateReduction

@[expose] public section


/-!
# Closure for distinct mixed directions

In the shifted system zx=0 we have xq=xr=0. A cubic obtained from
the left square overlap is nonzero on the y-axis. Its product by y
vanishes. This handles both possible values of the x² coefficient of q.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QWord
noncomputable section

variable {E : Type*} [Ring E] [Algebra ℂ E] {x y z : E} {n : ℕ}
    {p q r : Quad} {A B : ℂ}

lemma SeparateNoPoint.no_axis (H : SeparateNoPoint .empty q r A B)
    {s t : ℂ} (hs : s ≠ 0) (hq : q.atPair s t = 0) (hr : r.atPair s t = 0) : False := by
  apply H s t 0 (Or.inl hs)
  · rw [zero_mul,Quad.empty_pair]
  · rw [mul_zero,hq]
  · simp [hr]

lemma Laws.shift_blocked (L : Laws x y z x y .empty q r A B)
    (H : SeparateNoPoint .empty q r A B) (s t : ℂ) (hn : s ≠ 0 ∨ t ≠ 0) :
    Blocked x y 4 s t := by
  intro T F M k W hle he
  by_cases hs : s = 0
  · have ht := hn.resolve_left (not_not.mpr hs)
    have hne : t * (residual q r A B).atPair s t ≠ 0 := by
      simp [hs,Cub.atPair,H.last,ht]
    exact (M.yval.mul (M.cubic _)).block L.residual_zero hne hle he
  by_cases hq : q.atPair s t = 0
  · have hr := H.no_axis hs hq
    exact (M.xval.mul (M.quad r)).block L.zero_xr (mul_ne_zero hs hr) (by omega) he
  · exact (M.xval.mul (M.quad q)).block L.zero_xq (mul_ne_zero hs hq) (by omega) he

lemma Laws.shift_dead (L : Laws x y z x y .empty q r A B)
    (H : SeparateNoPoint .empty q r A B) : Dead x y 6 1 := by
  have kill (p : Quad) (ha : p.a ≠ 0) (hp : x*p.val x y = 0) : Dead x y 6 1 := by
    apply binary_elimination (p := Lin.X.byQuad p) (n := 4) L.comm
    · exact Or.inl (by simp [Lin.X,Lin.byQuad,ha])
    · rw [Lin.byQuad_val L.comm]
      simpa [Lin.X,Lin.val] using hp
    · exact fun s t hn _ => L.shift_blocked H s t hn
  exact H.first.elim (fun ha => kill q ha L.zero_xq) (fun ha => kill r ha L.zero_xr)

lemma Cub.cut_tail {u : Cub} (hd : u.d ≠ 0) (hz : z*x = 0)
    (he : z*u.val x y = 0) : z*y^3 = 0 := by
  simp only [Cub.val,mul_add,mul_smul_comm,← mul_assoc,hz,zero_mul,smul_zero,zero_add] at he
  rw [pow_succ,sq,← mul_assoc,← mul_assoc]
  exact (smul_eq_zero.mp he).resolve_left hd

lemma Cub.cut_long {u : Cub} (hd : u.d ≠ 0) (hc : x*y = y*x)
    (hz : z*x = 0) (he : y*u.val x y = 0) : z*y^4 = 0 := by
  have hx : z*y*x = 0 := by rw [mul_assoc,← hc,← mul_assoc,hz,zero_mul]
  have hh := cut_tail hd hx (by rw [mul_assoc,he,mul_zero])
  rw [pow_succ',← mul_assoc]
  exact hh

omit [Algebra ℂ E] in
lemma Pure.of_zero {U : E} (he : U = 0) (x y : E) (m : ℕ) : Pure x y m U :=
  he.symm ▸ Pure.trivial x y m

lemma Laws.x3z (L : Laws x y z x y .empty q r A B)
    (ha : r.a ≠ 0) : Pure x y 4 (x^3*z) := by
  have he : r.a • (x^3*z) + r.b • (x*(x*q.val x y)) +
      r.c • (x*(y*q.val x y)) = 0 := by
    have hh : x*r.val x y*z = 0 := by rw [L.zero_xr,zero_mul]
    conv_lhs => rw [pow_succ,sq]
    conv_rhs => rw [← hh]
    conv_rhs => unfold Quad.val
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc,L.vz]
  apply Pure.unscale _ ha
  have hv := Pure.left x y
  have hw := Pure.right x y
  have h₀ := ((hv.mul (hv.mul (q.pure x y))).smul r.b).add
    ((hv.mul (hw.mul (q.pure x y))).smul r.c)
  rw [add_assoc] at he
  rw [eq_neg_of_add_eq_zero_left he,← neg_one_smul ℂ]
  exact h₀.smul _

theorem Laws.shift_bound (L : Laws x y z x y .empty q r A B)
    (H : SeparateNoPoint .empty q r A B) : Exhaust x y z 6 1 := by
  have hd := L.shift_dead H
  by_cases hq : q.a = 0
  · have hr := H.first.resolve_left (not_not.mpr hq)
    have he : (residual q r A B).val x y = 0 := by
      rw [L.residual_val,hq,zero_smul]
    have ht := Cub.cut_tail H.last L.zero_zx (by rw [he,mul_zero])
    exact separate_bound (i := 3) (j := 3) hd L (L.x3z hr) (Pure.of_zero ht _ _ _) le_rfl
  · have ht := Cub.cut_long H.last L.comm L.zero_zx L.residual_zero
    exact separate_bound (i := 2) (j := 4) hd L (L.left_pure hq) (Pure.of_zero ht _ _ _) le_rfl

theorem Laws.separate_divisible (L : Laws x y z x y p q r A B)
    (H : SeparateNoPoint p q r A B) (hp : p.c = 0) : Exhaust x y z 6 1 :=
  ((L.shift hp).shift_bound (H.shift hp)).unshift

/-- The separated case, without any nonvanishing assumption on the
coefficients. Reversal swaps the roles of the two axes. -/
theorem no_distinct {h : TwoQuditOp 3} {e : Frame} (D : Sides h e e.a e.b) : False := by
  by_cases hp : D.p.c = 0
  · exact no_live_words (e := e) (D.laws.separate_divisible D.separate hp) D.bad.live
  by_cases hq : D.q.a = 0
  · have hh : D.swap.p.c = 0 := hq
    exact no_live_words (e := exchange e)
      (D.swap.laws.separate_divisible D.swap.separate hh) D.swap.bad.live
  exact no_live_words (e := e) (D.laws.separate_regular D.separate hp hq) D.bad.live


/-! ### Reduction to the remaining shared direction -/

variable {h : TwoQuditOp 3} {e : Frame}

lemma SharedNoPoint.unequal (H : SharedNoPoint p q r A B) : p ≠ q := by
  intro he
  subst q
  let L : Lin := ⟨0,A+B⟩
  have hn : Excludes Lin.X Lin.X L p p r := by
    intro s t w hst hs
    obtain ⟨hp,_,hz⟩ := hs
    have hs' : s*w = p.atPair s t := by simpa [Lin.X,Lin.atPair] using hp
    apply H s t w hst ((mul_comm _ _).trans hs') hs'
    simp only [L,Lin.atPair] at hz
    linear_combination hz
  exact hn.trivial rfl (Or.inl one_ne_zero)

lemma SharedNoPoint.either (H : SharedNoPoint p q r A B) : p.c ≠ 0 ∨ q.c ≠ 0 := by
  by_contra! he
  obtain ⟨w,hw⟩ := scalar_square (A+B) r.c
  apply H 0 1 w (Or.inr one_ne_zero)
  · simp [Quad.atPair,he.1]
  · simp [Quad.atPair,he.2]
  · simp only [Quad.atPair]
    linear_combination hw

lemma Sides.not_symmetric (D : Sides h e e.b e.a) : D.A ≠ D.B := by
  intro hab
  obtain ⟨w,hx,hy,hz⟩ := frame_point e 0 1 D.A
  have hw : w ≠ 0 := by
    intro he
    rw [he,map_zero] at hy
    exact zero_ne_one hy
  have h₁ : tensorVecQ (pole e) w ∈ opKerQ h := by
    rw [D.tests]
    simp [Conditions,RuleSide,Quad.read,val₂_tensor,pole_a,pole_b,pole_c,hx,hy,hz,hab]
  have h₂ : tensorVecQ w (pole e) ∈ opKerQ h := by
    rw [D.tests]
    simp [Conditions,RuleSide,Quad.read,val₂_tensor,pole_a,pole_b,pole_c,hx,hy,hz]
  exact no_two_cycle D.bad.finite (pole_ne e) hw h₁ h₂

lemma Quad.read_flip_comm (M : Pair) (x y : V) (hc : val₂ M x y = val₂ M y x) (p : Quad) :
    p.read (flipPair M) x y = p.read M x y := by
  simp only [Quad.read,val₂_flip,hc]

def Sides.turn (D : Sides h e e.b e.a) : Sides (revOp h) e e.b e.a where
  bad := D.bad.reverse
  p := D.q
  q := D.p
  r := D.r
  A := D.B
  B := D.A
  tests M := by
    rw [flip_mem,D.tests]
    by_cases he : val₂ M e.a e.b = val₂ M e.b e.a
    · simp only [Conditions,RuleSide,val₂_flip,Quad.read_flip_comm M e.a e.b he]
      rw [add_right_comm (D.r.read _ _ _)]
      exact ⟨fun ht => ⟨he,ht.2.2.1,ht.2.1,ht.2.2.2⟩,
        fun ht => ⟨he.symm,ht.2.2.1,ht.2.1,ht.2.2.2⟩⟩
    · simp only [Conditions,val₂_flip]
      exact ⟨fun ht => (he ht.1.symm).elim,fun ht => (he ht.1).elim⟩

lemma Laws.shared_cubic (L : Laws x y z y x p q r A B) :
    (Lin.X.byQuad (p.minus q)).val x y = 0 := by
  rw [Lin.byQuad_val L.comm,Quad.minus_val]
  simp only [Lin.X,Lin.val,one_smul,zero_smul,add_zero]
  rw [mul_sub,← q.commute_l L.comm,← L.vz,← L.zx,mul_assoc,sub_self]

lemma Laws.shared_extra (L : Laws x y z y x p q r A B) :
    p.val x y * (p.minus q).val x y = 0 := by
  have he := L.shared_cubic
  rw [Lin.byQuad_val L.comm] at he
  simp only [Lin.X,Lin.val,one_smul,zero_smul,add_zero] at he
  rw [← L.zx,mul_assoc,he,mul_zero]

lemma Laws.shared_quartic (L : Laws x y z y x p q r A B) :
    q.val x y * p.val x y -
      (x*(r.val x y*x) + A • (x*(y*p.val x y)) + B • (q.val x y*(y*x))) = 0 := by
  rw [sub_eq_zero,← L.vz,← L.zx]
  calc
    _ = x*(z*z*x) := by simp only [mul_assoc]
    _ = _ := by
      rw [L.zz]
      simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,mul_assoc]

lemma SharedNoPoint.cubic_ne (H : SharedNoPoint p q r A B) :
    (Lin.X.byQuad (p.minus q)).nz := by
  by_contra h
  have he := H.unequal
  apply he
  cases p
  cases q
  simp only [Cub.nz,Lin.X,Lin.byQuad,Quad.minus,one_mul,zero_mul,add_zero,ne_eq,
    not_or,not_not,sub_eq_zero] at h
  exact Quad.mk.injEq .. |>.mpr ⟨h.1,h.2.1,h.2.2.1⟩

lemma SharedNoPoint.quartic_ne (H : SharedNoPoint p q r A B)
    (hp : p.c ≠ 0) {s t : ℂ} (hn : s ≠ 0 ∨ t ≠ 0)
    (hc : (Lin.X.byQuad (p.minus q)).atPair s t = 0)
    (he : p.atPair s t * (p.minus q).atPair s t = 0) :
    q.atPair s t * p.atPair s t -
      (s*(r.atPair s t*s) + A*(s*(t*p.atPair s t)) + B*(q.atPair s t*(t*s))) ≠ 0 := by
  intro hf
  rw [Lin.byQuad_pair,Quad.minus_pair] at hc
  simp only [Lin.X,Lin.atPair,one_mul,zero_mul,add_zero] at hc
  rw [Quad.minus_pair] at he
  by_cases hs : s = 0
  · subst s
    have ht := hn.resolve_left (not_not.mpr rfl)
    have hne : p.atPair 0 t ≠ 0 := by simp [Quad.atPair,hp,ht]
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)
    rw [← hh] at hf
    simp [hne] at hf
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hs)
  let w := p.atPair s t / s
  have h₁ : w*s = p.atPair s t := div_mul_cancel₀ _ hs
  apply H s t w hn h₁ ((mul_comm _ _).trans (h₁.trans hh))
  rw [← hh,← h₁] at hf
  apply mul_left_cancel₀ (mul_ne_zero hs hs)
  linear_combination hf

lemma Laws.shared_dead (L : Laws x y z y x p q r A B)
    (H : SharedNoPoint p q r A B) (hp : p.c ≠ 0) : Dead x y 6 1 := by
  apply binary_elimination (n := 4) L.comm H.cubic_ne L.shared_cubic
  intro s t hn hc T F M k W hle he
  by_cases h₀ : p.atPair s t * (p.minus q).atPair s t = 0
  · have hv := ((M.quad q).mul (M.quad p)).sub
      (((M.xval.mul ((M.quad r).mul M.xval)).add
        ((M.xval.mul (M.yval.mul (M.quad p))).smul A)).add
        (((M.quad q).mul (M.yval.mul M.xval)).smul B))
    exact hv.block L.shared_quartic (H.quartic_ne hp hn hc h₀) hle he
  · exact ((M.quad p).mul (M.quad (p.minus q))).block L.shared_extra h₀ hle he

end
end QSkew
end PU2
