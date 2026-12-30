module

public import PU2.QutritRank3G10NoPlaneTwoLossPerm
public import PU2.QutritRank3G10NoPlaneTwoLossBridge

@[expose] public section


/-!
# One loss and crossed alignments

Two losses in either orientation are already excluded. A crossed
alignment is also crossed after reversing and switching the labels.
Thus the scalar part of (121) holds in both directions. In normalized
coordinates these two constraints give k² = c³. The parameter s = k/c
then gives two polynomial equations whose only possible common root
is -1, incompatible with the distinct marked points.

The other component of (121) is used as an affine chord equation.
The polynomial elimination below is over ℂ, with integral coefficients.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

/-!
## Reversal and the first target

All uses of reversal start with the same square. The source labels
are switched on the reverse system so that the hypothesis of the
first-target identity holds there as well.
-/
namespace Split
variable (A : Split h z)

/-- Simultaneous loss in one orientation was reduced to either
a bridge or a permutation of the two inputs. -/
lemma some_good (H : Hard h) : A.good₁ ∨ A.good₂ := by
  by_contra hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  have hb := (H.both A).1
  let B := A.normalize hb
  let S : B.Standard := ⟨A.normal hb,(H.both B).2⟩
  have f : ¬ B.good₁ := mt (A.normalized_good₁ hb).mp h₁
  have g : ¬ B.good₂ := mt (A.normalized_good₂ hb).mp h₂
  exact S.no_perm H f g (no_bridge₁ H f g) (no_bridge₂ H f g)

lemma exactly_one (H : Hard h) :
    (A.good₁ ∧ ¬ A.good₂) ∨ (A.good₂ ∧ ¬ A.good₁) := by
  have he : ¬ (A.good₁ ∧ A.good₂) := by
    rintro ⟨hg,h₂⟩
    exact (not_or.mpr (A.no_good_pair H hg h₂)) (A.reverse.some_good H.reverse)
  exact (A.some_good H).imp (fun hg => ⟨hg,fun hh => he ⟨hg,hh⟩⟩)
    (fun hh => ⟨hh,fun hg => he ⟨hg,hh⟩⟩)

lemma reverse_after_cross (H : Hard h) (hp : A.move A.P₁ = A.P₂) :
    A.reverse.good₂ ∧ ¬ A.reverse.good₁ := by
  obtain ⟨hb,hc⟩ := H.both A
  have hh := A.meet_P₂ hc (A.conicP₁ hb) hp
  exact ⟨(A.reverse.some_good H.reverse).resolve_left hh,hh⟩

lemma reverse_cross (H : Hard h) (hp : A.move A.P₁ = A.P₂) :
    A.reverse.swap.move A.reverse.swap.Q₂ = A.reverse.swap.Q₁ := by
  obtain ⟨hb,hc⟩ := H.both A
  have hq : A.reverse.move A.reverse.Q₁ = A.reverse.Q₂ := by
    rwa [A.reverse_Q₁ hc,A.reverse_Q₂ hb,A.rev_iff]
  rw [A.reverse.swap_Q₂,A.reverse.swap_Q₁,A.reverse.swap_move,hq]

/-- The first component of the scalar constraint at the reverse
target, pulled back to the label ordering being used here. -/
lemma mirrored_scalar (H : Hard h) (hp : A.move A.P₁ = A.P₂) :
    A.reverse.d + A.reverse.c*A.reverse.Q₂.2 +
      A.reverse.Q₂.2*(A.reverse.b+A.reverse.a*A.reverse.Q₂.2)*A.reverse.Q₂.2 = 0 := by
  obtain ⟨h₂,h₁⟩ := A.reverse_after_cross H hp
  have he := (A.reverse.swap.crossed_scalar H.reverse
    (A.reverse.swap_good₁.mpr h₂) (mt A.reverse.swap_good₂.mp h₁)
    (A.reverse_cross H hp)).1
  rw [A.reverse.swap_Q₁,A.reverse.swap_a,A.reverse.swap_b,A.reverse.swap_c,
    A.reverse.swap_d] at he
  exact he

/-- The proportionality of the two entries of N puts the image
of Q₁ on the chord through Q₁ and Q₂. This equation uses the
original, unscaled coordinates whose product on the conic is 1. -/
lemma crossed_chord (hb : A.b ≠ 0) (hc : A.c ≠ 0)
    (he : (A.N A.a A.c A.b A.d).2 = A.Q₁.1*(A.N A.a A.c A.b A.d).1) :
    (A.move A.Q₁).1 + A.Q₁.1*A.Q₂.1*(A.move A.Q₁).2 = A.Q₁.1 + A.Q₂.1 := by
  have hq : A.B*A.d = A.D*A.b*A.Q₂.1 := by
    dsimp only [Q₂]
    rw [mul_div_cancel₀ _ (mul_ne_zero A.D0 hb)]
  dsimp only [N] at he
  rw [hq] at he
  rw [A.move_Q₁ hc]
  dsimp only [next₁]
  have ha := A.a0
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero A.D0 hb)
  linear_combination -he

namespace Standard
variable {A} (S : A.Standard)

lemma marked_first : A.Q₁.1 = S.chart.c := congrArg Prod.fst S.q₁
lemma marked_second : A.Q₂.1 = S.chart.d := congrArg Prod.fst S.q₂

lemma marked_mirror : A.reverse.Q₂.2 = S.chart.k := by
  have hb : A.b ≠ 0 := by rw [S.toNormal.2];exact one_ne_zero
  rw [A.reverse_Q₂ hb]
  change A.ratio*A.P₁.2 = S.chart.k
  exact (congrArg Prod.snd S.p₁).trans (congrArg Prod.snd S.chart.P₁_eq)

lemma front_scalar
    (he : A.a+A.b*A.Q₁.1 + A.Q₁.1*(A.c+A.d*A.Q₁.1)*A.Q₁.1 = 0) :
    S.chart.k*(S.chart.c-1) + S.chart.c^3*(S.chart.d-1) = 0 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := S.fields
  rw [S.marked_first,ha,hb,hc,hd] at he
  have hk := S.chart.hk
  field_simp at he
  linear_combination he

lemma back_scalar (H : Hard h) (hp : A.move A.P₁ = A.P₂) :
    S.chart.c-1 + S.chart.k*(S.chart.d-1) = 0 := by
  obtain ⟨ha,hb,hc,hd,hB,hD,_⟩ := S.fields
  have he := A.mirrored_scalar H hp
  rw [S.marked_mirror,A.reverse_a,A.reverse_b,A.reverse_c,A.reverse_d,
    ha,hb,hc,hd,hB,hD] at he
  have hk := S.chart.hk
  have hl := S.chart.hl
  have hδ := A.delta0
  field_simp at he
  linear_combination he

lemma chart_chord (H : Hard h)
    (he : (A.N A.a A.c A.b A.d).2 = A.Q₁.1*(A.N A.a A.c A.b A.d).1) :
    S.chart.k * (S.chart.T S.chart.Q₁).1 +
      S.chart.c*S.chart.d * (S.chart.T S.chart.Q₁).2 =
        S.chart.k*(S.chart.c+S.chart.d) := by
  obtain ⟨hb,hc⟩ := H.both A
  have hn := A.crossed_chord hb hc he
  have hf := S.action A.Q₁
  rw [S.q₁] at hf
  rw [← hf]
  rw [S.marked_first,S.marked_second] at hn
  change S.chart.k * (A.move A.Q₁).1 +
    S.chart.c*S.chart.d * (S.chart.k*(A.move A.Q₁).2) =
      S.chart.k*(S.chart.c+S.chart.d)
  linear_combination S.chart.k*hn

lemma crossed_separate (H : Hard h) (hq : A.move A.Q₂ = A.Q₁) :
    S.chart.d ≠ 1 := by
  intro hd
  obtain ⟨hb,hc⟩ := H.both A
  apply A.no_loop₂ hb hc
  rw [hq]
  apply A.rescale_inj
  rw [S.q₁,S.p₂]
  exact (S.chart.d_one hd).2.symm

end Standard
end Split

namespace Chart
variable (S : Chart)

/-- Displacement of Q₂ from P₁, compared with that of Q₁ from P₂. -/
lemma cross_forces (hp : S.T S.P₁ = S.P₂) (hq : S.T S.Q₂ = S.Q₁)
    (hd : S.d ≠ 1) :
    S.l*(S.k+S.d) = -S.c ∧ S.l*S.c*(S.k+S.c) = S.k := by
  obtain ⟨hx,hy⟩ := S.shift_cross hp
  have h₁ := congrArg Prod.fst hq
  have h₂ := congrArg Prod.snd hq
  dsimp only [T,Q₁,Q₂,P] at h₁ h₂
  rw [hx] at h₁
  rw [hy] at h₂
  have hc := S.hc
  have hd' := S.hd
  field_simp at h₁ h₂
  constructor <;> apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
  · linear_combination -h₁
  · linear_combination -h₂

lemma cross_translation (hp : S.T S.P₁ = S.P₂) (hq : S.T S.Q₂ = S.Q₁)
    (hd : S.d ≠ 1) :
    S.k*(S.k+S.d) + S.c^2*(S.k+S.c) = 0 := by
  obtain ⟨h₁,h₂⟩ := S.cross_forces hp hq hd
  linear_combination S.c*(S.k+S.c)*h₁ - (S.k+S.d)*h₂

/-- Eliminate the translation from the chord test. -/
lemma transverse (hq : S.T S.Q₂ = S.Q₁)
    (he : S.k*(S.T S.Q₁).1 + S.c*S.d*(S.T S.Q₁).2 = S.k*(S.c+S.d)) :
    S.k^2 + S.c*S.d*(S.d+1)*S.k + S.c^3*S.d^2 = 0 := by
  have hc := S.hc
  have hd := S.hd
  have h₀ : S.k*(S.T S.Q₂).1 + S.c*S.d*(S.T S.Q₂).2 = S.k*(S.c+S.d) := by
    rw [hq]
    dsimp only [Q₁,P]
    field_simp
  have hz :
      -(S.l*(S.c-S.d)) * (S.k^2 + S.c*S.d*(S.d+1)*S.k + S.c^3*S.d^2) =
        S.c*S.d*((S.k*(S.T S.Q₁).1+S.c*S.d*(S.T S.Q₁).2) -
          (S.k*(S.T S.Q₂).1+S.c*S.d*(S.T S.Q₂).2)) := by
    dsimp only [T,Q₁,Q₂,P]
    field_simp
    ring
  rw [he,h₀,sub_self,mul_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero S.hl (sub_ne_zero.mpr S.ne)))

lemma cross_powers (hf : S.k*(S.c-1) + S.c^3*(S.d-1) = 0)
    (hr : S.c-1 + S.k*(S.d-1) = 0) (hd : S.d ≠ 1) :
    S.k^2 = S.c^3 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
  linear_combination S.k*hr - hf

/-- No choice of a root of a complex polynomial is required. -/
lemma cross_param (he : S.k^2 = S.c^3) :
    ∃ s : ℂ, s ≠ 0 ∧ S.c = s^2 ∧ S.k = s^3 := by
  have hc := S.hc
  refine ⟨S.k/S.c,div_ne_zero S.hk hc,?_,?_⟩
  · field_simp
    linear_combination -he
  · field_simp
    linear_combination -S.k*he


/-!
## Elimination in a single parameter

The translation test gives F. Applying the chord test at the same
parameter gives G. Both calculations keep d until s³ d has been
replaced, so the proof requires no denominator involving d - 1.
-/
namespace Cross

/-- The reverse scalar condition is s³ d = D(s). -/
def D (s : ℂ) : ℂ := s^3-s^2+1

def F (s : ℂ) : ℂ := s^7+2*s^6+D s

def G (s : ℂ) : ℂ := (1+s)*(D s)^2+s^3*D s+s^7

lemma translation {s d : ℂ}
    (ht : s^3*(s^3+d) + (s^2)^2*(s^3+s^2) = 0)
    (hr : s^2-1 + s^3*(d-1) = 0) : F s = 0 := by
  unfold F D
  linear_combination ht - hr

lemma chord {s d : ℂ} (hs : s ≠ 0)
    (ht : (s^3)^2 + s^2*d*(d+1)*s^3 + (s^2)^3*d^2 = 0)
    (hr : s^2-1 + s^3*(d-1) = 0) : G s = 0 := by
  have he : (1+s)*d^2+d+s = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hs)
    linear_combination ht
  have hd : D s = s^3*d := by
    unfold D
    linear_combination -hr
  rw [G,hd]
  linear_combination s^6*he

/-- An integral Bézout identity. Both polynomials vanish to order
two at -1 and the remaining factors have no common root. -/
lemma certificate (s : ℂ) :
    (90*s^4-158*s^3+100*s^2+9*s-58)*F s +
    (-45*s^4-11*s^3+63*s^2-48*s+77)*G s = 19*(s+1)^2 := by
  unfold F G D
  ring

lemma only_root {s : ℂ} (hf : F s = 0) (hg : G s = 0) : s = -1 := by
  have he := certificate s
  rw [hf,hg,mul_zero,mul_zero,add_zero] at he
  have hn : (19 : ℂ) ≠ 0 := by norm_num
  have hz := (mul_eq_zero.mp he.symm).resolve_left hn
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hz)

end Cross

lemma cross_impossible (hd : S.d ≠ 1)
    (hp : S.T S.P₁ = S.P₂) (hq : S.T S.Q₂ = S.Q₁)
    (hf : S.k*(S.c-1) + S.c^3*(S.d-1) = 0)
    (hr : S.c-1 + S.k*(S.d-1) = 0)
    (he : S.k*(S.T S.Q₁).1 + S.c*S.d*(S.T S.Q₁).2 = S.k*(S.c+S.d)) :
    False := by
  have h₁ := S.cross_translation hp hq hd
  have h₂ := S.transverse hq he
  obtain ⟨s,hs,hc,hk⟩ := S.cross_param (S.cross_powers hf hr hd)
  rw [hc,hk] at h₁ h₂ hr
  have hh := Cross.only_root (Cross.translation h₁ hr) (Cross.chord hs h₂ hr)
  rw [hh] at hr
  exact hd (by linear_combination -hr)

end Chart

namespace Split
variable {A : Split h z}

/-- For the good first target and lost second target, the remaining
alignment is necessarily fixed. -/
lemma Standard.no_crossed (S : A.Standard) (H : Hard h)
    (hg : A.good₁) (h₂ : ¬ A.good₂) (hq : A.move A.Q₂ = A.Q₁) : False := by
  have hp := A.crossed_P H hg h₂ hq
  obtain ⟨hf,he⟩ := A.crossed_scalar H hg h₂ hq
  exact S.chart.cross_impossible (S.crossed_separate H hq) (S.mp₁₂.mp hp)
    (S.mq₂₁.mp hq) (S.front_scalar hf) (S.back_scalar H hp) (S.chart_chord H he)

/-- If Q₂ is fixed, an exchange at P₁ would imply either a collision
of the inputs or loss at Q₁ as well. -/
lemma fixed_partner (H : Hard h) (hg : A.good₁) (hq : A.move A.Q₂ = A.Q₂) :
    A.move A.P₁ = A.P₁ := by
  obtain ⟨hb,hc⟩ := H.both A
  rcases A.good_first (H.fail A) hb hg with he | ⟨_,hp⟩
  · exact he
  have hr := (A.reverse_after_cross H hp).1
  rcases A.rev_second (H.reverse.fail A.reverse) hb hc hr with he | he
  · exact (A.Q_ne hb (he.symm.trans hq)).elim
  · have hn := (A.good₁_iff hc).mp hg
    rw [he] at hn
    exact (hn (A.conicQ₁ hc)).elim

lemma Standard.forced_fixed (S : A.Standard) (H : Hard h)
    (hg : A.good₁) (h₂ : ¬ A.good₂) :
    A.move A.P₁ = A.P₁ ∧ A.move A.Q₂ = A.Q₂ := by
  have hq := (A.one_alignment H hg h₂).resolve_left (S.no_crossed H hg h₂)
  exact ⟨fixed_partner H hg hq,hq⟩

/-- Orient the labels before normalizing, so that the first target
is good and the sole loss is at the second target. -/
lemma orient (A : Split h z) (H : Hard h) :
    ∃ B : Split h z, B.good₁ ∧ ¬ B.good₂ := by
  rcases A.exactly_one H with h | ⟨hg,hb⟩
  · exact ⟨A,h⟩
  · exact ⟨A.swap,A.swap_good₁.mpr hg,mt A.swap_good₂.mp hb⟩

lemma orient_normal (A : Split h z) (H : Hard h) :
    ∃ B : Split h z, B.Standard ∧ B.good₁ ∧ ¬ B.good₂ := by
  obtain ⟨F,hg,hn⟩ := A.orient H
  have hb := (H.both F).1
  let B := F.normalize hb
  have hs : B.Standard := ⟨F.normal hb,(H.both B).2⟩
  exact ⟨B,hs,(F.normalized_good₁ hb).mpr hg,mt (F.normalized_good₂ hb).mp hn⟩

/-- Summary of all label and incidence reductions. The two equalities
in the conclusion may describe a single point of the hyperbola. -/
lemma reduce_fixed (A : Split h z) (H : Hard h) :
    ∃ B : Split h z, B.Standard ∧ B.good₁ ∧ ¬ B.good₂ ∧
      B.move B.P₁ = B.P₁ ∧ B.move B.Q₂ = B.Q₂ := by
  obtain ⟨B,S,hg,h₂⟩ := A.orient_normal H
  exact ⟨B,S,hg,h₂,S.forced_fixed H hg h₂⟩

end Split

end
end PU2.QR3.G10NoPlane
