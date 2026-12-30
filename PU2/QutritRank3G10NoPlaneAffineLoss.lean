module

public import PU2.QutritRank3G10NoPlaneCommon
public import PU2.QutritRank3G10NoPlaneAffineGeometry

@[expose] public section


/-!
# Actions on the continued target triples

A continued target gives a product input annihilated by L. The
second pencil sends it to a fixed line. Its direction is obtained
by applying the adjugate associated to the other target. The
evaluation is invertible for a good target. For a bad target, the
only lost binary direction is the one specified by (115).
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
variable (A : Split h z)

/-- The physical first letter of the remaining test. -/
def N (r s x y : ℂ) : Bi :=
  (A.B*y*A.Yc r s - A.D*x*(r*s), A.B*y*(r*s) - A.D*x*A.Xc r s)

def image (w : Bi) (t : ℂ) := w.1 • A.E (1,t) + w.2 • A.F (1,t)

lemma image_eq (w : Bi) (t : ℂ) :
    A.image w t = (A.a*w.1 + A.b*w.2, (A.c*w.1 + A.d*w.2)*t) := by
  apply Prod.ext <;> simp only [image,E,F,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring

lemma image_ne {w : Bi} {t : ℂ} (hw : w ≠ 0) (ht : t ≠ 0) : A.image w t ≠ 0 := by
  rw [image_eq]
  intro he
  have hx : A.a*w.1 + A.b*w.2 = 0 := congrArg Prod.fst he
  have hy := (mul_eq_zero.mp (show (A.c*w.1 + A.d*w.2)*t = 0 from
    congrArg Prod.snd he)).resolve_right ht
  exact hw (annihilate (u := (A.a,A.b)) (v := (A.c,A.d)) A.delta0
    (by dsimp only [dot];linear_combination hx) (by dsimp only [dot];linear_combination hy))

lemma image_smul (w : Bi) (t k : ℂ) : A.image (k • w) t = k • A.image w t := by
  rw [image_eq,image_eq]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma image_wedge (w : Bi) (r s : ℂ) :
    wedge (A.image w r) (A.image w s) =
      (A.a*w.1+A.b*w.2)*(A.c*w.1+A.d*w.2)*(s-r) := by
  rw [image_eq,image_eq]
  dsimp only [wedge]
  ring

lemma image_pair (u v : Bi) (t : ℂ) :
    wedge (A.image u t) (A.image v t) = A.delta*t*wedge u v := by
  rw [image_eq,image_eq]
  dsimp only [wedge,delta]
  ring

lemma good_N {r s x y : ℂ} (hr : A.disc r s ≠ 0) (hx : x ≠ 0) :
    A.N r s x y ≠ 0 := by
  intro he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [N,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  apply mul_ne_zero (mul_ne_zero A.D0 hx) hr
  unfold disc
  linear_combination r*s*h₁ - A.Yc r s*h₂

variable {A : Split h z} {r s t : ℂ}

lemma Continues.N_snd (H : A.Continues r s t) (x y : ℂ) :
    (A.N r s x y).2 = r*s*(A.B*y-A.D*x*t) := by
  dsimp only [N]
  rw [H.fst]
  ring

lemma Continues.N_fst (H : A.Continues r s t) (x y : ℂ) :
    t*(A.N r s x y).1 = (A.N r s x y).2 := by
  rw [H.N_snd]
  dsimp only [N]
  linear_combination A.B*y * H.snd

lemma Continues.N_eq (H : A.Continues r s t) (x y : ℂ) :
    A.N r s x y = (A.N r s x y).1 • ((1,t) : Bi) := by
  apply Prod.ext
  · simp
  · exact (H.N_fst x y).symm.trans (mul_comm _ _)

lemma Continues.N_zero (H : A.Continues r s t) (hr : r ≠ 0) (hs : s ≠ 0)
    {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    A.N r s x y = 0 ↔ t = A.B*y/(A.D*x) := by
  have ht := H.nz hr hs
  rw [eq_div_iff (mul_ne_zero A.D0 hx)]
  constructor
  · intro he
    have hh := H.N_snd x y
    rw [he,Prod.snd_zero] at hh
    have hg := (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero hr hs)
    linear_combination -hg
  intro he
  have h₀ : (A.N r s x y).2 = 0 := by
    rw [mul_comm t] at he
    rw [H.N_snd,← he,sub_self,mul_zero]
  exact Prod.ext ((mul_eq_zero.mp ((H.N_fst x y).trans h₀)).resolve_left ht) h₀

lemma Continues.image_eq (H : A.Continues r s t) (x y u : ℂ) :
    A.image (A.N r s x y) u =
      (A.N r s x y).1 • A.image (1,t) u := by
  conv_lhs => rw [H.N_eq x y,A.image_smul]

lemma Continues.survives (H : A.Continues r s t) {x y : ℂ} (hn : A.N r s x y ≠ 0) :
    (A.N r s x y).1 ≠ 0 := by
  intro h₀
  exact hn (by rw [H.N_eq x y,h₀,zero_smul])

lemma Continues.left₁ (h : A.Continues A.a A.c t) (i : Bi) :
    A.target₁ i h.word = (i.2*A.a*A.delta^2) • A.image (A.N A.a A.c A.a A.c) t := by
  rw [target₁,A.con_e₁,h.test,A.pencil₁_left]
  rfl

lemma Continues.left₂ (h : A.Continues A.b A.d t) (i : Bi) :
    A.target₁ i h.word = (-(i.2*A.c*A.delta^2)) • A.image (A.N A.a A.c A.b A.d) t := by
  rw [target₁,A.con_e₁,h.test,A.pencil₁_right]
  rfl

lemma Continues.right₁ (h : A.Continues A.a A.c t) (i : Bi) :
    A.target₂ i h.word = (i.1*A.b*A.delta^2) • A.image (A.N A.b A.d A.a A.c) t := by
  rw [target₂,A.con_e₂,h.test,A.pencil₂_left]
  rfl

lemma Continues.right₂ (h : A.Continues A.b A.d t) (i : Bi) :
    A.target₂ i h.word = (-(i.1*A.d*A.delta^2)) • A.image (A.N A.b A.d A.b A.d) t := by
  rw [target₂,A.con_e₂,h.test,A.pencil₂_right]
  rfl

lemma Continues.M₁ (h : A.Continues A.a A.c t) :
    A.M₁ (1,0) = (A.a*A.c*t,-(A.a*A.c)) := by
  simp [Split.M₁,mat,h.fst]

lemma Continues.M₂ (h : A.Continues A.b A.d t) :
    A.M₂ (1,0) = (A.b*A.d*t,-(A.b*A.d)) := by
  simp [Split.M₂,mat,h.fst]

lemma Continues.loss₁ (h : A.Continues A.a A.c t) (i : Bi) : A.fixed i h.word = 0 :=
  h.fixed_zero (by ring) i

lemma Continues.loss₂ (h : A.Continues A.b A.d t) (i : Bi) : A.fixed i h.word = 0 :=
  h.fixed_zero (by ring) i

lemma Continues.kernel₁ (h : A.Continues A.a A.c t) (hc : A.c ≠ 0) {p : Bi}
    (he : dot p (A.M₁ (1,0)) = 0) : p.2 = p.1*t := by
  rw [h.M₁] at he
  dsimp only [dot] at he
  apply mul_left_cancel₀ (mul_ne_zero A.a0 hc)
  linear_combination -he

lemma Continues.kernel₂ (h : A.Continues A.b A.d t) (hb : A.b ≠ 0) {p : Bi}
    (he : dot p (A.M₂ (1,0)) = 0) : p.2 = p.1*t := by
  rw [h.M₂] at he
  dsimp only [dot] at he
  apply mul_left_cancel₀ (mul_ne_zero hb A.d0)
  linear_combination -he

variable (A)

lemma dir₁_perp {t : ℂ} :
    dot (1,t) A.dir₁ = 0 ↔ t = A.Q₁.1 := by
  dsimp only [dot,dir₁,Q₁]
  rw [eq_div_iff (mul_ne_zero A.D0 A.a0)]
  constructor <;> intro he <;> linear_combination -he

lemma dir₂_perp (hb : A.b ≠ 0) {t : ℂ} :
    dot (1,t) A.dir₂ = 0 ↔ t = A.Q₂.1 := by
  dsimp only [dot,dir₂,Q₂]
  rw [eq_div_iff (mul_ne_zero A.D0 hb)]
  constructor <;> intro he <;> linear_combination -he

lemma image_perp (t u v : ℂ) :
    dot (1,t) (A.image (1,u) v) = A.a+A.b*u+t*(A.c+A.d*u)*v := by
  rw [image_eq]
  dsimp only [dot]
  ring


lemma regular_exists : ∃ i : Bi, i.1*i.2 ≠ 0 ∧ A.iX i*A.iY i ≠ 0 := by
  obtain ⟨u,hu,hn⟩ := (A.param_xy.and nonzero_param).exists
  refine ⟨A.param u,hu,?_⟩
  rw [A.param_X,A.param_Y]
  exact mul_ne_zero (mul_ne_zero A.delta0 hn) A.delta0

/-- The two pole tests on continued words have collinear outputs. -/
lemma wedge₁ (H : Hard h) {s t : ℂ} (h₁ : A.Continues A.a A.c s)
    (h₂ : A.Continues A.b A.d t) :
    wedge (A.image (A.N A.a A.c A.a A.c) s) (A.image (A.N A.a A.c A.b A.d) t) = 0 := by
  obtain ⟨hb,hc⟩ := H.both A
  obtain ⟨i,hi,hj⟩ := A.regular_exists
  have hy := right_ne_zero_of_mul hi
  have he := (A.family₁ (H.fail A) (left_ne_zero_of_mul hi)).binary (h₁.loss₁ i) (h₂.loss₂ i)
    (A.fixed_full hb hc hj)
  rw [h₁.left₁,h₂.left₂,wedge_smul_left,wedge_smul_right] at he
  have hd := pow_ne_zero 2 A.delta0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero hy A.a0) hd))).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hy hc) hd))

lemma wedge₂ (H : Hard h) {s t : ℂ} (h₁ : A.Continues A.a A.c s)
    (h₂ : A.Continues A.b A.d t) :
    wedge (A.image (A.N A.b A.d A.a A.c) s) (A.image (A.N A.b A.d A.b A.d) t) = 0 := by
  obtain ⟨hb,hc⟩ := H.both A
  obtain ⟨i,hi,hj⟩ := A.regular_exists
  have hx := left_ne_zero_of_mul hi
  have he := (A.family₂ (H.fail A) (right_ne_zero_of_mul hi)).binary (h₁.loss₁ i) (h₂.loss₂ i)
    (A.fixed_full hb hc hj)
  rw [h₁.right₁,h₂.right₂,wedge_smul_left,wedge_smul_right] at he
  have hd := pow_ne_zero 2 A.delta0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero hx hb) hd))).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hx A.d0) hd))

lemma bad_choices (H : Hard h) {r s t w : ℂ}
    (hr : r ≠ 0) (hs : s ≠ 0) (h : A.Continues r s t)
    (hu : conic (t,w)) (x y : ℂ) (hne : x ≠ y)
    (he : wedge (A.image (A.N r s A.a A.c) x) (A.image (A.N r s A.b A.d) y) = 0) :
    (t,w) = A.P₁ ∨ (t,w) = A.P₂ ∨ (t,w) = A.Q₁ ∨ (t,w) = A.Q₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  by_cases hv : A.N r s A.a A.c = 0
  · exact Or.inr (Or.inr (Or.inl (point_ext hu (A.conicQ₁ hc)
      ((h.N_zero hr hs A.a0 A.c).mp hv))))
  by_cases hw : A.N r s A.b A.d = 0
  · exact Or.inr (Or.inr (Or.inr (point_ext hu (A.conicQ₂ hb)
      ((h.N_zero hr hs hb A.d).mp hw))))
  rw [h.image_eq,h.image_eq,wedge_smul_left,wedge_smul_right,A.image_wedge] at he
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (h.survives hv))).resolve_left
    (h.survives hw)
  have hg := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne.symm)
  simp only [mul_one] at hg
  rcases mul_eq_zero.mp hg with hx|hy
  · exact Or.inl ((A.direct_P₁ hb hu).mp (by change A.a + t*A.b = 0; rw [mul_comm t]; exact hx))
  · exact Or.inr (Or.inl ((A.direct_P₂ hc hu).mp (by change A.c + t*A.d = 0; rw [mul_comm t]; exact hy)))

lemma distinct_loss (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂) :
    A.next₁.1 ≠ A.next₂.1 := by
  obtain ⟨hb,hc⟩ := H.both A
  intro he
  exact A.next_ne hb hc (point_ext (A.bad₁ hc h₁) (A.bad₂ hb h₂) he)

/-- With two losses the first continuation is either a bridge to the
other source or one of the two Q points. -/
lemma two_choices₁ (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂) :
    A.move A.Q₁ = A.P₂ ∨ A.move A.Q₁ = A.Q₁ ∨ A.move A.Q₁ = A.Q₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  have hs := A.cont₁_of_bad hc h₁
  have ht := A.cont₂_of_bad hb h₂
  have he := A.bad_choices H A.a0 hc hs (w := A.next₁.2)
    (A.bad₁ hc h₁) _ _ (A.distinct_loss H h₁ h₂) (A.wedge₁ H hs ht)
  rw [A.move_Q₁ hc]
  exact he.resolve_left (A.next₁_ne_P₁ hb hc)

lemma two_choices₂ (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂) :
    A.move A.Q₂ = A.P₁ ∨ A.move A.Q₂ = A.Q₁ ∨ A.move A.Q₂ = A.Q₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  have hs := A.cont₁_of_bad hc h₁
  have ht := A.cont₂_of_bad hb h₂
  have he := A.bad_choices H hb A.d0 ht (w := A.next₂.2)
    (A.bad₂ hb h₂) _ _ (A.distinct_loss H h₁ h₂) (A.wedge₂ H hs ht)
  rw [A.move_Q₂ hb]
  exact he.imp_right (fun h => h.resolve_left (A.next₂_ne_P₂ hb hc))

lemma N₁₁ (H : Hard h) (h₁ : ¬ A.good₁) :
    A.N A.a A.c A.a A.c = 0 ↔ A.move A.Q₁ = A.Q₁ := by
  have hc := (H.both A).2
  rw [(A.cont₁_of_bad hc h₁).N_zero A.a0 hc A.a0,A.move_Q₁ hc]
  exact ⟨fun h => point_ext (A.bad₁ hc h₁) (A.conicQ₁ hc) h,fun h => congrArg Prod.fst h⟩

lemma N₁₂ (H : Hard h) (h₁ : ¬ A.good₁) :
    A.N A.a A.c A.b A.d = 0 ↔ A.move A.Q₁ = A.Q₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  rw [(A.cont₁_of_bad hc h₁).N_zero A.a0 hc hb,A.move_Q₁ hc]
  exact ⟨fun h => point_ext (A.bad₁ hc h₁) (A.conicQ₂ hb) h,fun h => congrArg Prod.fst h⟩

lemma N₂₁ (H : Hard h) (h₂ : ¬ A.good₂) :
    A.N A.b A.d A.a A.c = 0 ↔ A.move A.Q₂ = A.Q₁ := by
  obtain ⟨hb,hc⟩ := H.both A
  rw [(A.cont₂_of_bad hb h₂).N_zero hb A.d0 A.a0,A.move_Q₂ hb]
  exact ⟨fun h => point_ext (A.bad₂ hb h₂) (A.conicQ₁ hc) h,fun h => congrArg Prod.fst h⟩

lemma N₂₂ (H : Hard h) (h₂ : ¬ A.good₂) :
    A.N A.b A.d A.b A.d = 0 ↔ A.move A.Q₂ = A.Q₂ := by
  have hb := (H.both A).1
  rw [(A.cont₂_of_bad hb h₂).N_zero hb A.d0 hb,A.move_Q₂ hb]
  exact ⟨fun h => point_ext (A.bad₂ hb h₂) (A.conicQ₂ hb) h,fun h => congrArg Prod.fst h⟩


lemma other_target₁ (H : Hard h) (h₁ : ¬ A.good₁) :
    A.N A.a A.c A.a A.c ≠ 0 ∨ A.N A.a A.c A.b A.d ≠ 0 := by
  by_contra! he
  exact A.Q_ne (H.both A).1 (((A.N₁₁ H h₁).mp he.1).symm.trans ((A.N₁₂ H h₁).mp he.2))

lemma other_target₂ (H : Hard h) (h₂ : ¬ A.good₂) :
    A.N A.b A.d A.a A.c ≠ 0 ∨ A.N A.b A.d A.b A.d ≠ 0 := by
  by_contra! he
  exact A.Q_ne (H.both A).1 (((A.N₂₁ H h₂).mp he.1).symm.trans ((A.N₂₂ H h₂).mp he.2))

lemma next₂_Q₁ (H : Hard h) (h₂ : ¬ A.good₂) :
    dot (1,A.next₂.1) A.dir₁ = 0 ↔ A.move A.Q₂ = A.Q₁ := by
  obtain ⟨hb,hc⟩ := H.both A
  rw [A.dir₁_perp,A.move_Q₂ hb]
  exact ⟨point_ext (A.bad₂ hb h₂) (A.conicQ₁ hc),fun h => congrArg Prod.fst h⟩

lemma next₂_Q₂ (H : Hard h) (h₂ : ¬ A.good₂) :
    dot (1,A.next₂.1) A.dir₂ = 0 ↔ A.move A.Q₂ = A.Q₂ := by
  have hb := (H.both A).1
  rw [A.dir₂_perp hb,A.move_Q₂ hb]
  exact ⟨point_ext (A.bad₂ hb h₂) (A.conicQ₂ hb),fun h => congrArg Prod.fst h⟩

lemma next₁_Q₁ (H : Hard h) (h₁ : ¬ A.good₁) :
    dot (1,A.next₁.1) A.dir₁ = 0 ↔ A.move A.Q₁ = A.Q₁ := by
  have hc := (H.both A).2
  rw [A.dir₁_perp,A.move_Q₁ hc]
  exact ⟨point_ext (A.bad₁ hc h₁) (A.conicQ₁ hc),fun h => congrArg Prod.fst h⟩

lemma next₁_Q₂ (H : Hard h) (h₁ : ¬ A.good₁) :
    dot (1,A.next₁.1) A.dir₂ = 0 ↔ A.move A.Q₁ = A.Q₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  rw [A.dir₂_perp hb,A.move_Q₁ hc]
  exact ⟨point_ext (A.bad₁ hc h₁) (A.conicQ₂ hb),fun h => congrArg Prod.fst h⟩

end Split

end
end PU2.QR3.G10NoPlane
