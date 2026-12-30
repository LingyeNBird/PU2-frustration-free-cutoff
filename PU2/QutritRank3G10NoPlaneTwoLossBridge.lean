module

public import PU2.QutritRank3G10NoPlaneAffineWitness
public import PU2.QutritRank3G10NoPlaneAffineChart

@[expose] public section


/-!
# A single bridge and two losses

We work in both orientations. On the reverse bridge, the pole
equation becomes equality of the second affine coordinate. Two points
on XY = 1 with this coordinate equal coincide. This forces the orbit
Q₂ → Q₁ → P₂ → P₁. The chord equations exclude that orbit.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
variable {A : Split h z}

lemma rev_horizontal (A : Split h z) {u v : Bi}
    (he : along A.reverse.a A.reverse.c (A.reverse.move (A.mirror u)) (A.mirror v)) :
    u.2 = (A.move v).2 := by
  have hB := A.B0
  have hD := A.D0
  have hδ := A.delta0
  have h₀ : A.mirror v = A.reverse.move (A.mirror (A.move v)) := (A.move_reverse v).symm
  have hg {x y : Bi} (hh : along A.reverse.a A.reverse.c
      (A.reverse.move (A.mirror x)) (A.reverse.move (A.mirror y))) : x.2 = y.2 := by
    dsimp only [along,move,aff,mirror] at hh
    rw [A.reverse_a,A.reverse_c,A.reverse_B,A.reverse_D,A.reverse_b,A.reverse_d] at hh
    field_simp at hh
    apply mul_left_cancel₀ hδ
    unfold delta
    linear_combination hh
  apply hg
  rw [← h₀]
  exact he

lemma bridge_return (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (hb : A.move A.Q₁ = A.P₂) :
    A.move A.Q₂ = A.Q₁ ∨ A.move A.Q₂ = A.Q₂ := by
  obtain ⟨b,c⟩ := H.both A
  exact (A.two_choices₂ H h₁ h₂).resolve_left (A.no_bridges b c hb)

lemma paired_meet (H : Hard h) (A : Split h z) (he : A.Q₁ = A.P₂) : A.Q₂ = A.P₁ := by
  obtain ⟨hb,hc⟩ := H.both A
  apply point_ext (A.conicQ₂ hb) (A.conicP₁ hb)
  have h₀ : A.B*A.c/(A.D*A.a) = -A.c/A.d := congrArg Prod.fst he
  rw [div_eq_div_iff (mul_ne_zero A.D0 A.a0) A.d0] at h₀
  dsimp only [Q₂,P₁,onP]
  rw [div_eq_div_iff (mul_ne_zero A.D0 hb) hb]
  apply mul_left_cancel₀ hc
  linear_combination A.b * h₀

lemma bridge_separate (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (he : A.move A.Q₁ = A.P₂) : A.Q₁ ≠ A.P₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  intro hk
  have hn := A.move_inj.ne (A.Q_ne hb)
  rw [he,← hk] at hn
  have hh := (bridge_return H h₁ h₂ he).resolve_left (Ne.symm hn)
  exact A.no_bridges hb hc he (hh.trans (paired_meet H A hk))

lemma reverse_bridge (H : Hard h) (he : A.move A.Q₁ = A.P₂) :
    A.reverse.move A.reverse.Q₁ = A.reverse.P₂ := by
  have hc := (H.both A).2
  rwa [A.reverse_Q₁ hc,A.reverse_P₂ hc,A.rev_iff]

lemma reverse_both (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (he : A.move A.Q₁ = A.P₂) : ¬ A.reverse.good₁ ∧ ¬ A.reverse.good₂ := by
  obtain ⟨hb,hc⟩ := H.both A
  have hm := A.meet_P₂ hc (A.conicQ₁ hc) he
  refine ⟨hm,?_⟩
  intro hg
  have hn := bridge_separate H h₁ h₂ he
  have ht := (A.rev_second (H.reverse.fail A.reverse) hb hc hg).resolve_right (by
    rw [he]; exact hn.symm)
  rcases A.rev_align₁ H hg hm with hp|hp
  · exact hn (A.move_inj (he.trans hp.symm))
  exact A.no_bridges hb hc he (ht.trans (A.move_inj (he.trans hp.symm)))

lemma bridge_path (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (he : A.move A.Q₁ = A.P₂) :
    A.move A.Q₂ = A.Q₁ ∧ A.move A.P₂ = A.P₁ := by
  obtain ⟨hb,hc⟩ := H.both A
  obtain ⟨hr,hs⟩ := reverse_both H h₁ h₂ he
  have hw := A.reverse.bridge_witness H.reverse hr hs (reverse_bridge H he)
  have hd := bridge_separate H h₁ h₂ he
  have hy : conic (A.move A.Q₂) := by
    rw [A.move_Q₂ hb]
    exact A.bad₂ hb h₂
  have hx := (A.reversed_two₂ H hr hs).resolve_left (A.no_bridges hb hc he)
  rcases hx with hp|hp
  · refine ⟨?_,hp⟩
    have hu : A.reverse.move A.reverse.Q₂ = A.reverse.Q₁ := by
      rwa [A.reverse_Q₁ hc,A.reverse_Q₂ hb,A.rev_iff]
    have hl : dot (0,1) A.reverse.dir₁ ≠ 0 := by
      simp [dot,dir₁,A.reverse.D0,A.reverse.a0]
    have hh := A.reverse.pole₂₁ H.reverse hs hw hu hl
    rw [A.reverse_P₂ hc,A.reverse_P₁ hb] at hh
    exact point_ext' hy (A.conicQ₁ hc) (A.rev_horizontal hh).symm
  · have hu : A.reverse.move A.reverse.Q₂ = A.reverse.Q₂ := by
      rwa [A.reverse_Q₂ hb,A.rev_iff]
    have hl : dot (0,1) A.reverse.dir₂ ≠ 0 := by
      simp [dot,dir₂,A.reverse.D0,(H.reverse.both A.reverse).1]
    have hk := A.reverse.pole_second H.reverse hs hw hu
    have hh := hw.left₂ H.reverse
      (i := A.reverse.src₂) (mul_ne_zero A.reverse.d0 (neg_ne_zero.mpr (H.reverse.both A.reverse).2))
      hl (A.reverse.right_ann H.reverse hk)
    rw [← A.reverse.move₂ (H.reverse.both A.reverse).2,A.reverse_P₂ hc] at hh
    have hq := A.rev_horizontal hh
    rw [he] at hq
    exact (hd (point_ext' (A.conicQ₁ hc) (A.conicP₂ hc) hq)).elim
end Split


namespace Chart
variable (S : Chart)

lemma no_chain (h₁ : S.T S.Q₁ = S.P₂) (h₂ : S.T S.Q₂ = S.Q₁)
    (h₃ : S.T S.P₂ = S.P₁) (hn : S.Q₁ ≠ S.P₁) : False := by
  have hd := S.hd
  have hc := S.hc
  have hk := S.hk
  have h₀ : S.c ≠ 1 := fun e => hn (congrArg S.P e)
  have hq : S.d ≠ S.c/S.d := by
    intro he
    apply hn
    exact h₂.symm.trans ((congrArg S.T (congrArg S.P he)).trans h₃)
  have hp := S.image_chord hd (div_ne_zero hc hd) hc one_ne_zero hq h₂ h₃
  rw [mul_div_cancel₀ _ hd,mul_one] at hp
  have hq' := S.image_chord hd hc hc (div_ne_zero hc hd) S.ne.symm h₂ h₁
  let w := -S.k/S.c
  have hxy : -S.k/(S.d*S.c) = w/S.d := by
    unfold w
    field_simp
  have huv : -S.k/(S.c*(S.c/S.d)) = S.d*w/S.c := by
    unfold w
    field_simp
  rw [hxy,huv] at hq'
  have hw : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr hk) hc
  have hf : w-S.c = w*(w-S.d) := by
    change S.d*w-S.c = w*(w-1) at hp
    linear_combination hp
  have he : S.c*(w-S.c) = w*(w-S.d) := by
    rw [mul_div_cancel₀ _ hd] at hq'
    field_simp at hq'
    linear_combination hq'
  have hg : w = S.c := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (S.c-1)*(w-S.c) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr h₀)
    linear_combination he - hf
  have hz : w*(w-S.d) = 0 := hf.symm.trans (sub_eq_zero.mpr hg)
  exact S.ne (hg.symm.trans (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hw)))

end Chart

namespace Split
variable {A : Split h z}

lemma Standard.no_bridge (S : A.Standard) (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (he : A.move A.Q₁ = A.P₂) : False := by
  obtain ⟨hb,hc⟩ := H.both A
  obtain ⟨hq,hp⟩ := bridge_path H h₁ h₂ he
  apply S.chart.no_chain (S.bridge₁.mp he) (S.mq₂₁.mp hq) (S.mp₂₁.mp hp)
  intro hf
  rw [← S.q₁,← S.p₁] at hf
  exact A.no_bridges hb hc he (hq.trans (A.rescale_inj hf))

/-- A diagonal change of the binary frame scales the two affine
coordinates by inverse factors. -/
def dilate (k : ℂ) (w : Bi) : Bi := (k*w.1,w.2/k)

lemma scale_action {m n : ℂ} (hm : m ≠ 0) (hn : n ≠ 0) (v : Bi) :
    (A.scale m n hm hn).move (dilate (n/m) v) = dilate (n/m) (A.move v) := by
  dsimp only [move,aff,dilate]
  rw [scale_a,scale_b,scale_c,scale_d,scale_B,scale_D,scale_p,scale_q]
  apply Prod.ext <;> dsimp only <;> field_simp

lemma scale_P₁ {m n : ℂ} (hm : m ≠ 0) (hn : n ≠ 0) (hb : A.b ≠ 0) :
    (A.scale m n hm hn).P₁ = dilate (n/m) A.P₁ := by
  have ha := A.a0
  rw [P₁,onP,scale_a,scale_b]
  apply Prod.ext <;> dsimp only [dilate,P₁,onP] <;> field_simp

lemma scale_P₂ {m n : ℂ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : A.c ≠ 0) :
    (A.scale m n hm hn).P₂ = dilate (n/m) A.P₂ := by
  have hd := A.d0
  rw [P₂,onP,scale_c,scale_d]
  apply Prod.ext <;> dsimp only [dilate,P₂,onP] <;> field_simp

lemma scale_Q₁ {m n : ℂ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : A.c ≠ 0) :
    (A.scale m n hm hn).Q₁ = dilate (n/m) A.Q₁ := by
  have ha := A.a0
  have hB := A.B0
  have hD := A.D0
  rw [Q₁,scale_a,scale_c,scale_B,scale_D]
  apply Prod.ext <;> dsimp only [dilate,Q₁] <;> field_simp

lemma scale_Q₂ {m n : ℂ} (hm : m ≠ 0) (hn : n ≠ 0) (hb : A.b ≠ 0) :
    (A.scale m n hm hn).Q₂ = dilate (n/m) A.Q₂ := by
  have hd := A.d0
  have hB := A.B0
  have hD := A.D0
  rw [Q₂,scale_b,scale_d,scale_B,scale_D]
  apply Prod.ext <;> dsimp only [dilate,Q₂] <;> field_simp

lemma no_bridge₁ (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂) :
    A.move A.Q₁ ≠ A.P₂ := by
  intro he
  obtain ⟨hb,hc⟩ := H.both A
  let S : (A.normalize hb).Standard := ⟨A.normal hb,(H.both _).2⟩
  apply S.no_bridge H (mt (A.normalized_good₁ hb).mp h₁) (mt (A.normalized_good₂ hb).mp h₂)
  unfold normalize
  rw [scale_Q₁ _ _ hc,scale_P₂ _ _ hc,scale_action,he]

lemma no_bridge₂ (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂) :
    A.move A.Q₂ ≠ A.P₁ := by
  intro he
  apply no_bridge₁ (A := A.swap) H (mt A.swap_good₁.mp h₂) (mt A.swap_good₂.mp h₁)
  rw [A.swap_Q₁,A.swap_P₂,A.swap_move,he]

end Split

end
end PU2.QR3.G10NoPlane
