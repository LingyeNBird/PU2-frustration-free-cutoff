module

public import PU2.QutritRank3G10NoPlaneAffinePole
public import PU2.QutritRank3G10NoPlaneAffineLoss

@[expose] public section


/-!
# The one-loss alignment and the tests at two losses

The output of a continued word determines a nonzero annihilator at
every target where that word is retained. With one loss the preceding
pole computation forces this annihilator to be the continuation
covector. With two losses, evaluation at a pole gives a necessary
direction for an affine displacement.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
variable {A : Split h z} {p : Bi} {t : ℂ}

lemma witness₁₁ (H : Hard h) (C : A.Continues A.a A.c t)
    (hn : A.N A.a A.c A.a A.c ≠ 0) (hp : p ≠ 0)
    (he : dot p (A.image (A.N A.a A.c A.a A.c) t) = 0) : Witness A.focus₁ p := by
  obtain ⟨_,hc⟩ := H.both A
  refine ⟨hp,C.word,C.loss₁,fun i hi => ?_⟩
  change A.target₁ i C.word ≠ 0 ∧ dot p (A.target₁ i C.word) = 0
  rw [C.left₁,dot_smul,he,mul_zero]
  exact ⟨smul_ne_zero (mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul hi) A.a0)
    (pow_ne_zero _ A.delta0)) (A.image_ne hn (C.nz A.a0 hc)),rfl⟩

lemma witness₁₂ (H : Hard h) (C : A.Continues A.b A.d t)
    (hn : A.N A.a A.c A.b A.d ≠ 0) (hp : p ≠ 0)
    (he : dot p (A.image (A.N A.a A.c A.b A.d) t) = 0) : Witness A.focus₁ p := by
  obtain ⟨hb,hc⟩ := H.both A
  refine ⟨hp,C.word,C.loss₂,fun i hi => ?_⟩
  change A.target₁ i C.word ≠ 0 ∧ dot p (A.target₁ i C.word) = 0
  rw [C.left₂,dot_smul,he,mul_zero]
  exact ⟨smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul hi) hc)
    (pow_ne_zero _ A.delta0))) (A.image_ne hn (C.nz hb A.d0)),rfl⟩

lemma witness₂₁ (H : Hard h) (C : A.Continues A.a A.c t)
    (hn : A.N A.b A.d A.a A.c ≠ 0) (hp : p ≠ 0)
    (he : dot p (A.image (A.N A.b A.d A.a A.c) t) = 0) : Witness A.focus₂ p := by
  obtain ⟨hb,hc⟩ := H.both A
  refine ⟨hp,C.word,C.loss₁,fun i hi => ?_⟩
  change A.target₂ i C.word ≠ 0 ∧ dot p (A.target₂ i C.word) = 0
  rw [C.right₁,dot_smul,he,mul_zero]
  exact ⟨smul_ne_zero (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hi) hb)
    (pow_ne_zero _ A.delta0)) (A.image_ne hn (C.nz A.a0 hc)),rfl⟩

lemma witness₂₂ (H : Hard h) (C : A.Continues A.b A.d t)
    (hn : A.N A.b A.d A.b A.d ≠ 0) (hp : p ≠ 0)
    (he : dot p (A.image (A.N A.b A.d A.b A.d) t) = 0) : Witness A.focus₂ p := by
  obtain ⟨hb,_⟩ := H.both A
  refine ⟨hp,C.word,C.loss₂,fun i hi => ?_⟩
  change A.target₂ i C.word ≠ 0 ∧ dot p (A.target₂ i C.word) = 0
  rw [C.right₂,dot_smul,he,mul_zero]
  exact ⟨smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hi) A.d0)
    (pow_ne_zero _ A.delta0))) (A.image_ne hn (C.nz hb A.d0)),rfl⟩


lemma raw₁ (H : Hard h) (hg : A.good₁) (C : A.Continues A.b A.d t) :
    ∃ p, Witness A.focus₁ p ∧ dot p (A.image (A.N A.a A.c A.b A.d) t) = 0 := by
  have hb := (H.both A).1
  have hn := A.good_N (s := A.c) (r := A.a) (y := A.d) hg hb
  have hp := normal_ne (A.image_ne hn (C.nz hb A.d0))
  exact ⟨_,witness₁₂ H C hn hp (by rw [dot_normal,wedge_self]),by rw [dot_normal,wedge_self]⟩

lemma raw₂ (H : Hard h) (C : A.Continues A.b A.d t) (hn : A.N A.b A.d A.b A.d ≠ 0) :
    ∃ p, Witness A.focus₂ p ∧ dot p (A.image (A.N A.b A.d A.b A.d) t) = 0 := by
  have hp := normal_ne (A.image_ne hn (C.nz (H.both A).1 A.d0))
  exact ⟨_,witness₂₂ H C hn hp (by rw [dot_normal,wedge_self]),by rw [dot_normal,wedge_self]⟩

/-- The fixed-target identity and the evaluation on the lost input. -/
lemma focus_good (H : Hard h) (hg : A.good₁) (C : A.Continues A.b A.d t) :
    Witness A.focus₁ (1,t) ∧ dot (1,t) (A.image (A.N A.a A.c A.b A.d) t) = 0 := by
  obtain ⟨p,W,he⟩ := raw₁ H hg C
  have hp := witness₁_eq H hg W C
  rw [dot_parallel hp] at he
  exact ⟨W.normalize hp,(mul_eq_zero.mp he).resolve_left (fst_nonzero W.nz hp)⟩

lemma focus_bad (H : Hard h) (hg : A.good₁) (C : A.Continues A.b A.d t)
    (hn : A.N A.b A.d A.b A.d ≠ 0) :
    Witness A.focus₂ (1,t) ∧ dot (1,t) (A.image (1,t) t) = 0 := by
  obtain ⟨p,W,he⟩ := raw₂ H C hn
  have hp := witness₂_eq H hg W C
  rw [dot_parallel hp,C.image_eq,dot_smul] at he
  exact ⟨W.normalize hp,(mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (fst_nonzero W.nz hp))).resolve_left (C.survives hn)⟩

variable (A)

/-- Formula (114). If both targets retain the word, their two
directions determine the same affine displacement. -/
lemma one_alignment (H : Hard h) (hg : A.good₁) (h₂ : ¬ A.good₂) :
    A.move A.Q₂ = A.Q₁ ∨ A.move A.Q₂ = A.Q₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  by_cases hq : A.move A.Q₂ = A.Q₂
  · exact Or.inr hq
  have C := A.cont₂_of_bad hb h₂
  have hw := (focus_good H hg C).1
  have hv := (focus_bad H hg C (mt (A.N₂₂ H h₂).mp hq)).1
  have hj : A.src₁.1*A.src₁.2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb) A.a0
  have hz : dot (1,A.next₂.1) A.dir₂ ≠ 0 := mt (A.next₂_Q₂ H h₂).mp hq
  have hP := along_eq (x := A.W A.src₁) (y := A.P₂) (r := A.a) (s := A.c)
    (t := A.b) (u := A.d) (by rw [mul_comm A.c]; exact A.delta0)
    (hw.left₂ H hj hz (by rw [hw.response_zero H hg,zero_dot]))
    (hv.right₂ H hj hz (by rw [hv.response_zero H hg,zero_dot]))
  left
  by_contra hn
  have hu := mt (A.next₂_Q₁ H h₂).mp hn
  exact A.P_ne hb ((along_eq (x := A.W A.src₁) (y := A.P₁) (r := A.a) (s := A.c)
    (t := A.b) (u := A.d) (by rw [mul_comm A.c]; exact A.delta0)
    (hw.left₁ H hj hu (by rw [hw.response_zero H hg,zero_dot]))
    (hv.right₁ H hj hu (by rw [hv.response_zero H hg,zero_dot]))).symm.trans hP)

/-- The crossed alignment necessarily has T P₁ = P₂, independently
of the number of losses after reversal. -/
lemma crossed_P (H : Hard h) (hg : A.good₁) (h₂ : ¬ A.good₂) (hq : A.move A.Q₂ = A.Q₁) :
    A.move A.P₁ = A.P₂ := by
  have hb := (H.both A).1
  have hq' : A.move A.Q₂ ≠ A.Q₂ := by rw [hq]; exact A.Q_ne hb
  have C := A.cont₂_of_bad hb h₂
  have hw := (focus_good H hg C).1
  have hv := (focus_bad H hg C (mt (A.N₂₂ H h₂).mp hq')).1
  have hj : A.src₁.1*A.src₁.2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb) A.a0
  have hz := mt (A.next₂_Q₂ H h₂).mp hq'
  rw [A.move₁ hb]
  exact along_eq (r := A.a) (s := A.c) (t := A.b) (u := A.d)
    (by rw [mul_comm A.c]; exact A.delta0)
    (hw.left₂ H hj hz (by rw [hw.response_zero H hg,zero_dot]))
    (hv.right₂ H hj hz (by rw [hv.response_zero H hg,zero_dot]))

lemma first_alignment (H : Hard h) (hg : A.good₂) (h₁ : ¬ A.good₁) :
    A.move A.Q₁ = A.Q₁ ∨ A.move A.Q₁ = A.Q₂ := by
  have he := A.swap.one_alignment H (A.swap_good₁.mpr hg) (mt A.swap_good₂.mp h₁)
  rw [A.swap_Q₁,A.swap_Q₂,A.swap_move] at he
  rcases he with he|he
  · exact Or.inr (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  · exact Or.inl (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))

lemma rev_align₁ (H : Hard h) (hg : A.reverse.good₂) (h₁ : ¬ A.reverse.good₁) :
    A.move A.P₂ = A.P₂ ∨ A.move A.P₁ = A.P₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  have he := A.reverse.first_alignment H.reverse hg h₁
  rwa [A.reverse_Q₁ hc,A.reverse_Q₂ hb,A.rev_iff,A.rev_iff] at he

lemma rev_align₂ (H : Hard h) (hg : A.reverse.good₁) (h₂ : ¬ A.reverse.good₂) :
    A.move A.P₂ = A.P₁ ∨ A.move A.P₁ = A.P₁ := by
  obtain ⟨hb,hc⟩ := H.both A
  have he := A.reverse.one_alignment H.reverse hg h₂
  rwa [A.reverse_Q₁ hc,A.reverse_Q₂ hb,A.rev_iff,A.rev_iff] at he


section TwoLoss
variable (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)

include H h₁ in
lemma pole_first {P : A.Pencil} (W : Witness P p) {u : Bi}
    (he : A.move A.Q₁ = u) :
    (P.response p A.src₁).2 = (P.response p A.src₁).1*u.1 := by
  have hc := (H.both A).2
  rw [A.move_Q₁ hc] at he
  rw [← he]
  exact (A.cont₁_of_bad hc h₁).kernel₁ hc (W.kill₁ H _)

include H h₂ in
lemma pole_second {P : A.Pencil} (W : Witness P p) {u : Bi}
    (he : A.move A.Q₂ = u) :
    (P.response p A.src₂).2 = (P.response p A.src₂).1*u.1 := by
  have hb := (H.both A).1
  rw [A.move_Q₂ hb] at he
  rw [← he]
  exact (A.cont₂_of_bad hb h₂).kernel₂ hb (W.kill₂ H _)

lemma left_ann {p : Bi} (hp : p.2 = p.1*A.Q₁.1) : dot p A.dir₁ = 0 := by
  rw [dot_parallel hp,(A.dir₁_perp.mpr rfl),mul_zero]

include H in
lemma right_ann {p : Bi} (hp : p.2 = p.1*A.Q₂.1) : dot p A.dir₂ = 0 := by
  rw [dot_parallel hp,((A.dir₂_perp (H.both A).1).mpr rfl),mul_zero]

include H h₁ in
lemma pole₁₁ (W : Witness A.focus₁ p) (he : A.move A.Q₁ = A.Q₁)
    (hp : dot p A.dir₁ ≠ 0) : along A.a A.c (A.move A.P₁) A.P₁ := by
  have hb := (H.both A).1
  rw [A.move₁ hb]
  exact W.left₁ H (mul_ne_zero (neg_ne_zero.mpr hb) A.a0) hp
    (A.left_ann (A.pole_first H h₁ W he))

include H h₂ in
lemma pole₂₁ (W : Witness A.focus₁ p) (he : A.move A.Q₂ = A.Q₁)
    (hp : dot p A.dir₁ ≠ 0) : along A.a A.c (A.move A.P₂) A.P₁ := by
  have hc := (H.both A).2
  rw [A.move₂ hc]
  exact W.left₁ H (mul_ne_zero A.d0 (neg_ne_zero.mpr hc)) hp
    (A.left_ann (A.pole_second H h₂ W he))

include H h₁ in
lemma pole₁₂ (W : Witness A.focus₂ p) (he : A.move A.Q₁ = A.Q₂)
    (hp : dot p A.dir₂ ≠ 0) : along A.b A.d (A.move A.P₁) A.P₂ := by
  have hb := (H.both A).1
  rw [A.move₁ hb]
  exact W.right₂ H (mul_ne_zero (neg_ne_zero.mpr hb) A.a0) hp
    (A.right_ann H (A.pole_first H h₁ W he))

include H h₂ in
lemma pole₂₂ (W : Witness A.focus₂ p) (he : A.move A.Q₂ = A.Q₂)
    (hp : dot p A.dir₂ ≠ 0) : along A.b A.d (A.move A.P₂) A.P₂ := by
  have hc := (H.both A).2
  rw [A.move₂ hc]
  exact W.right₂ H (mul_ne_zero A.d0 (neg_ne_zero.mpr hc)) hp
    (A.right_ann H (A.pole_second H h₂ W he))

include H h₁ h₂ in
lemma left_witness (hr : dot (1,A.Q₁.1) (A.image (1,A.Q₁.1) A.Q₂.1) ≠ 0)
    (h : A.move A.Q₁ = A.Q₁) (h' : A.move A.Q₂ = A.Q₂) :
    ∃ p, Witness A.focus₁ p ∧ dot p A.dir₁ ≠ 0 := by
  obtain ⟨hb,hc⟩ := H.both A
  have hn := mt (A.N₁₂ H h₁).mp (show A.move A.Q₁ ≠ A.Q₂ by rw [h];exact A.Q_ne hb)
  have hh := A.cont₂_of_bad hb h₂
  have hg := A.cont₁_of_bad hc h₁
  let v := A.image (A.N A.a A.c A.b A.d) A.next₂.1
  have hv : v ≠ 0 := A.image_ne hn (hh.nz hb A.d0)
  have he : dot (1,A.Q₁.1) v ≠ 0 := by
    unfold v
    rw [hg.image_eq,dot_smul,← A.move_Q₁ hc,← A.move_Q₂ hb,h,h']
    exact mul_ne_zero (hg.survives hn) hr
  refine ⟨_,witness₁₂ H hh hn (normal_ne hv) (by rw [dot_normal,wedge_self]),?_⟩
  rw [dot_normal]
  intro hs
  obtain ⟨k,hk⟩ := parallel hv hs
  have ha := A.dir₁_perp.mpr (rfl : A.Q₁.1 = _)
  rw [hk,dot_smul] at ha
  have hk₀ := (mul_eq_zero.mp ha).resolve_right he
  exact A.independent (by rw [hk,hk₀,zero_smul,wedge_zero_left])

include H h₁ in
lemma left_cross (hr : dot (1,A.Q₁.1) (A.image (1,A.Q₂.1) A.Q₂.1) ≠ 0)
    (h : A.move A.Q₁ = A.Q₂) :
    ∃ p, Witness A.focus₁ p ∧ dot p A.dir₁ ≠ 0 := by
  obtain ⟨hb,hc⟩ := H.both A
  have hn := mt (A.N₁₁ H h₁).mp (show A.move A.Q₁ ≠ A.Q₁ by rw [h]; exact (A.Q_ne hb).symm)
  have hg := A.cont₁_of_bad hc h₁
  let v := A.image (A.N A.a A.c A.a A.c) A.next₁.1
  have hv : v ≠ 0 := A.image_ne hn (hg.nz A.a0 hc)
  have he : dot (1,A.Q₁.1) v ≠ 0 := by
    unfold v
    rw [hg.image_eq,dot_smul,← A.move_Q₁ hc,h]
    exact mul_ne_zero (hg.survives hn) hr
  refine ⟨_,witness₁₁ H hg hn (normal_ne hv) (by rw [dot_normal,wedge_self]),?_⟩
  rw [dot_normal]
  intro hs
  obtain ⟨k,hk⟩ := parallel hv hs
  have ha := A.dir₁_perp.mpr (rfl : A.Q₁.1 = _)
  rw [hk,dot_smul] at ha
  have hk₀ := (mul_eq_zero.mp ha).resolve_right he
  exact A.independent (by rw [hk,hk₀,zero_smul,wedge_zero_left])

include H h₁ h₂ in
lemma bridge_witness (he : A.move A.Q₁ = A.P₂) :
    Witness A.focus₁ (0,1) := by
  obtain ⟨hb,hc⟩ := H.both A
  have hg := A.cont₁_of_bad hc h₁
  have hh := A.cont₂_of_bad hb h₂
  have hi : ((0,1) : Bi) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hq (x y t : ℂ) : dot (0,1) (A.image (A.N A.a A.c x y) t) = 0 := by
    have h₀ := (A.direct_P₂ hc (A.bad₁ hc h₁)).mpr ((A.move_Q₁ hc).symm.trans he)
    rw [hg.image_eq,dot_smul,A.image_eq]
    dsimp only [dot]
    linear_combination (A.N A.a A.c x y).1*t * h₀
  rcases A.other_target₁ H h₁ with hn|hn
  · exact witness₁₁ H hg hn hi (hq _ _ _)
  exact witness₁₂ H hh hn hi (hq _ _ _)

end TwoLoss

lemma first_identity (H : Hard h) (hg : A.good₁) (h₂ : ¬ A.good₂) (x : A.Input) :
    A.d * dot (1,A.next₂.1) (A.target₁ e₂ x) =
      -A.B*A.delta*A.c * dot (1,A.next₂.1) (A.fixed e₂ x) := by
  have C := A.cont₂_of_bad (H.both A).1 h₂
  exact identity₂ H hg (focus_good H hg C).1 C x

lemma crossed_scalar (H : Hard h) (hg : A.good₁) (h₂ : ¬ A.good₂)
    (hq : A.move A.Q₂ = A.Q₁) :
    A.a+A.b*A.Q₁.1 + A.Q₁.1*(A.c+A.d*A.Q₁.1)*A.Q₁.1 = 0 ∧
    (A.N A.a A.c A.b A.d).2 = A.Q₁.1*(A.N A.a A.c A.b A.d).1 := by
  have hb := (H.both A).1
  have C := A.cont₂_of_bad hb h₂
  have hn := mt (A.N₂₂ H h₂).mp (show A.move A.Q₂ ≠ A.Q₂ by rw [hq];exact A.Q_ne hb)
  have hh := (focus_good H hg C).2
  have ht := (focus_bad H hg C hn).2
  have he : A.next₂ = A.Q₁ := (A.move_Q₂ hb).symm.trans hq
  rw [he,A.image_perp] at ht
  refine ⟨ht,?_⟩
  have hv : wedge (A.image (A.N A.a A.c A.b A.d) A.next₂.1)
      (A.image (1,A.next₂.1) A.next₂.1) = 0 := by
    by_contra hh'
    have hp := annihilate hh' hh (by rw [he,A.image_perp]; exact ht)
    exact one_ne_zero (congrArg Prod.fst hp)
  rw [A.image_pair] at hv
  have hm := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero A.delta0 (C.nz hb A.d0))
  rw [he] at hm
  dsimp only [wedge] at hm
  linear_combination -hm

lemma reversed_two₁ (H : Hard h) (h₁ : ¬ A.reverse.good₁) (h₂ : ¬ A.reverse.good₂) :
    A.move A.Q₁ = A.P₂ ∨ A.move A.P₂ = A.P₂ ∨ A.move A.P₁ = A.P₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  have he := A.reverse.two_choices₁ H.reverse h₁ h₂
  rwa [A.reverse_Q₁ hc,A.reverse_Q₂ hb,A.reverse_P₂ hc,A.rev_iff,A.rev_iff,A.rev_iff] at he

lemma reversed_two₂ (H : Hard h) (h₁ : ¬ A.reverse.good₁) (h₂ : ¬ A.reverse.good₂) :
    A.move A.Q₂ = A.P₁ ∨ A.move A.P₂ = A.P₁ ∨ A.move A.P₁ = A.P₁ := by
  obtain ⟨hb,hc⟩ := H.both A
  have he := A.reverse.two_choices₂ H.reverse h₁ h₂
  rwa [A.reverse_Q₁ hc,A.reverse_Q₂ hb,A.reverse_P₁ hb,A.rev_iff,A.rev_iff,A.rev_iff] at he

lemma no_good_pair (H : Hard h) (hg : A.good₁) (h₂ : A.good₂) :
    ¬ A.reverse.good₁ ∧ ¬ A.reverse.good₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  have h₁ := (A.good_first (H.fail A) hb hg).imp_right And.right
  have h₃ := (A.good_second (H.fail A) hc h₂).imp_left And.right
  rcases h₁ with h₁|h₁ <;> rcases h₃ with h₃|h₃
  · exact (A.P_ne hb (A.move_inj (h₁.trans h₃.symm))).elim
  · exact ⟨A.meet_P₂ hc (A.conicP₂ hc) h₃,A.meet_P₁ hb (A.conicP₁ hb) h₁⟩
  · exact ⟨A.meet_P₂ hc (A.conicP₁ hb) h₁,A.meet_P₁ hb (A.conicP₂ hc) h₃⟩
  · exact (A.P_ne hb (A.move_inj (h₁.trans h₃.symm))).elim

end Split

end
end PU2.QR3.G10NoPlane
