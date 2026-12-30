module

public import PU2.QutritRank4DistinctMixed

@[expose] public section


/-!
# Shared mixed direction

Both zx and xz reduce. In one orientation the coefficient of y² in
the first rule is nonzero. The next two overlaps eliminate zyy and yyz.
The two square overlaps then eliminate zyz because equal mixed square
coefficients would give a product cycle. In degree three only yzy is
still needed besides binary words. It disappears one degree later.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QWord
noncomputable section

variable {E : Type*} [Ring E] [Algebra ℂ E] {x y z U V W : E} {n : ℕ}
    {p q r : Quad} {A B : ℂ}

lemma Laws.shared_zyy (L : Laws x y z y x p q r A B) (hp : p.c ≠ 0) :
    Pure x y 3 (z*(y*y)) := by
  have he : z*p.val x y = z*z*x := by rw [← L.zx,mul_assoc]
  have hl : z*p.val x y = p.a • (p.val x y*x) + p.b • (p.val x y*y) +
      p.c • (z*(y*y)) := by
    conv_lhs => unfold Quad.val
    simp only [mul_add,mul_smul_comm,← mul_assoc,L.zx]
  have hr : z*z*x = r.val x y*x + A • (y*p.val x y) + B • (p.val x y*y) := by
    rw [L.zz,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc y z,L.zx,
      mul_assoc z y,← L.comm,← mul_assoc z x,L.zx]
  rw [hl,hr] at he
  have hh := eq_sub_of_add_eq' he
  apply Pure.unscale _ hp
  rw [hh]
  have h₁ := Pure.left x y
  have h₂ := Pure.right x y
  have h₃ := p.pure x y
  exact ((((r.pure x y).mul h₁).add ((h₂.mul h₃).smul A)).add
    ((h₃.mul h₂).smul B)).sub (((h₃.mul h₁).smul p.a).add ((h₃.mul h₂).smul p.b))

lemma Laws.shared_left (L : Laws x y z y x p q r A B) (hp : p.c ≠ 0) (f : Quad) :
    Pure x y 3 (z*f.val x y) := by
  have he : z*f.val x y = f.a • (p.val x y*x) + f.b • (p.val x y*y) +
      f.c • (z*(y*y)) := by
    conv_lhs => unfold Quad.val
    simp only [mul_add,mul_smul_comm,← mul_assoc,L.zx]
  rw [he]
  exact ((((p.pure x y).mul (Pure.left x y)).smul f.a).add
    (((p.pure x y).mul (Pure.right x y)).smul f.b)).add ((L.shared_zyy hp).smul _)

lemma Laws.shared_right_id (L : Laws x y z y x p q r A B) (f : Quad) :
    f.val x y*z = f.a • (x*q.val x y) + f.b • (y*q.val x y) + f.c • (y*(y*z)) := by
  conv_lhs => unfold Quad.val
  simp only [add_mul,smul_mul_assoc,mul_assoc,L.vz,← move L.comm]

lemma Laws.shared_yyz (L : Laws x y z y x p q r A B) (hp : p.c ≠ 0) :
    Pure x y 3 (y*(y*z)) := by
  have he : p.val x y*z = z*q.val x y := by rw [← L.zx,← L.vz,mul_assoc]
  rw [L.shared_right_id p] at he
  apply Pure.unscale _ hp
  rw [eq_sub_of_add_eq' he]
  exact (L.shared_left hp q).sub
    ((((Pure.left x y).mul (q.pure x y)).smul p.a).add
      (((Pure.right x y).mul (q.pure x y)).smul p.b))

lemma Laws.shared_right (L : Laws x y z y x p q r A B) (hp : p.c ≠ 0) (f : Quad) :
    Pure x y 3 (f.val x y*z) := by
  rw [L.shared_right_id f]
  exact ((((Pure.left x y).mul (q.pure x y)).smul f.a).add
    (((Pure.right x y).mul (q.pure x y)).smul f.b)).add ((L.shared_yyz hp).smul _)

lemma Laws.shared_overlap (L : Laws x y z y x p q r A B) :
    (A-B) • (z*(y*z)) =
      (r.val x y*z + A • (y*r.val x y + A • (y*(y*z)))) -
        (z*r.val x y + B • (r.val x y*y + B • (z*(y*y)))) := by
  have he : (r.val x y + A • (y*z) + B • (z*y))*z =
      z*(r.val x y + A • (y*z) + B • (z*y)) := by rw [← L.zz,mul_assoc]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,mul_assoc] at he
  rw [← mul_assoc z z y,L.zz] at he
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,mul_assoc] at he
  apply sub_eq_zero.mp
  have hz := sub_eq_zero.mpr he.symm
  symm
  rw [← hz]
  module

lemma Laws.shared_zyz (L : Laws x y z y x p q r A B) (hp : p.c ≠ 0)
    (hab : A ≠ B) : Pure x y 3 (z*(y*z)) := by
  apply Pure.unscale _ (sub_ne_zero.mpr hab)
  rw [L.shared_overlap]
  have h₁ := Pure.right x y
  have h₂ := r.pure x y
  exact ((L.shared_right hp r).add (((h₁.mul h₂).add ((L.shared_yyz hp).smul _)).smul _)).sub
    ((L.shared_left hp r).add (((h₂.mul h₁).add ((L.shared_zyy hp).smul _)).smul _))

/-- Enough local reductions to check the induction in all higher degrees. -/
structure Collapse (x y z : E) : Prop where
  comm : x*y = y*x
  zx : Pure x y 2 (z*x)
  xz : Pure x y 2 (x*z)
  zyy : Pure x y 3 (z*(y*y))
  yyz : Pure x y 3 (y*(y*z))
  zyz : Pure x y 3 (z*(y*z))
  zz : ∃ (R : E) (A B : ℂ), Pure x y 2 R ∧ z*z = R + A • (y*z) + B • (z*y)

lemma Laws.collapse (L : Laws x y z y x p q r A B) (hp : p.c ≠ 0) (hab : A ≠ B) :
    Collapse x y z :=
  ⟨L.comm,L.zx.symm ▸ p.pure x y,L.vz.symm ▸ q.pure x y,L.shared_zyy hp,
    L.shared_yyz hp,L.shared_zyz hp hab,_,A,B,r.pure x y,L.zz⟩

namespace Collapse

variable (C : Collapse x y z)

include C

lemma after_z (hd : Dead x y (n+3) W) : Dead x y (n+2) (z*W) := by
  rw [Dead]
  constructor
  · rw [← mul_assoc]
    exact C.xz hd
  · rw [Dead]
    constructor
    · rw [move C.comm.symm,← mul_assoc x z]
      have hh := C.xz (k := n+1) hd
      rw [Dead] at hh
      exact hh.2
    · rw [← mul_assoc y z,← mul_assoc,← mul_assoc]
      rw [mul_assoc y y z]
      exact C.yyz hd

lemma two (hd : Dead x y 2 W) (h₁ : (y*z)*W = 0) (h₂ : (z*y)*W = 0) :
    Exhaust x y z 2 W := by
  obtain ⟨R,A,B,hR,he⟩ := C.zz
  have h₃ := C.zx.kill hd
  have h₄ := C.xz.kill hd
  have h₅ : z*z*W = 0 := by
    rw [he,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,hR.kill hd,h₁,h₂,smul_zero,
      smul_zero,add_zero,add_zero]
  simp only [mul_assoc] at h₁ h₂ h₃ h₄ h₅
  simp only [Dead] at hd
  simp only [Exhaust]
  exact ⟨⟨hd.1.1,hd.1.2,h₃⟩,⟨hd.2.1,hd.2.2,h₂⟩,h₄,h₁,h₅⟩

lemma three (hd : Dead x y 3 W) (he : y*(z*y)*W = 0) : Exhaust x y z 3 W := by
  have hy := Pure.right x y
  rw [Exhaust]
  have hw := hd
  rw [Dead] at hw
  refine ⟨C.two hw.1 ?_ ?_,C.two hw.2 ?_ ?_,C.two (C.after_z (n := 0) hd) ?_ ?_⟩
  · rw [← mul_assoc,mul_assoc y z x]
    exact (hy.mul C.zx).kill hd
  · rw [← mul_assoc,mul_assoc z y x,← C.comm,← mul_assoc z x]
    exact (C.zx.mul hy).kill hd
  · rw [← mul_assoc,mul_assoc y z y]
    exact he
  · rw [← mul_assoc,mul_assoc z y y]
    exact C.zyy.kill hd
  · obtain ⟨R,A,B,hR,hzz⟩ := C.zz
    rw [← mul_assoc,mul_assoc y z z,hzz,mul_add,mul_add,mul_smul_comm,mul_smul_comm,
      add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,(hy.mul hR).kill hd,C.yyz.kill hd,
      he,smul_zero,smul_zero,add_zero,add_zero]
  · rw [← mul_assoc,mul_assoc z y z]
    exact C.zyz.kill hd

lemma four (hd : Dead x y 4 W) : Exhaust x y z 4 W := by
  have hy := Pure.right x y
  have hw := hd
  rw [Dead] at hw
  rw [Exhaust]
  refine ⟨C.three hw.1 ?_,C.three hw.2 ?_,C.three (C.after_z (n := 1) hd) ?_⟩
  · rw [← mul_assoc,mul_assoc y _ x,mul_assoc z y x,← C.comm,← mul_assoc z x]
    exact (hy.mul (C.zx.mul hy)).kill hd
  · rw [← mul_assoc,mul_assoc y _ y,mul_assoc z y y]
    exact (hy.mul C.zyy).kill hd
  · rw [← mul_assoc,mul_assoc y _ z,mul_assoc z y z]
    exact (hy.mul C.zyz).kill hd

theorem all (hd : Dead x y n W) (hn : 4 ≤ n) : Exhaust x y z n W := by
  induction n, hn using Nat.le_induction generalizing W with
  | base => exact C.four hd
  | succ n hn ih =>
    have h₁ := hd
    rw [Dead] at h₁
    rw [Exhaust]
    refine ⟨ih h₁.1,ih h₁.2,ih ?_⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    exact C.after_z hd

end Collapse

theorem Laws.shared_bound (L : Laws x y z y x p q r A B)
    (H : SharedNoPoint p q r A B) (hp : p.c ≠ 0) (hab : A ≠ B) :
    Exhaust x y z 6 1 := (L.collapse hp hab).all (L.shared_dead H hp) (by decide)

theorem no_shared {h : TwoQuditOp 3} {e : Frame} (D : Sides h e e.b e.a) : False := by
  rcases D.shared.either with hp | hq
  · exact no_live_words (e := e) (D.laws.shared_bound D.shared hp D.not_symmetric) D.bad.live
  · exact no_live_words (e := e)
      (D.turn.laws.shared_bound D.turn.shared hq D.turn.not_symmetric) D.turn.bad.live

/-- Every remaining case has an additional binary quadratic relation. -/
theorem Bad.binary_case {h : TwoQuditOp 3} {e : Frame} (B : Bad h e) :
    ∃ f : Frame, Bad h f ∧ ∃ p : Quad, p.nz ∧ BinaryRel h f p := by
  obtain ⟨f,hd⟩ := alternatives B
  rcases hd with D | D | hb
  · exact (D.elim no_distinct).elim
  · exact (D.elim no_shared).elim
  · exact ⟨f,hb⟩

end
end QSkew
end PU2
