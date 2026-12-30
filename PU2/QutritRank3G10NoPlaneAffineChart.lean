module

public import PU2.QutritRank3G10NoPlaneCommon
public import PU2.QutritRank3G10NoPlaneAffineGeometry

@[expose] public section


/-!
# Affine coordinates for two disjoint pairs

In (117) the parameters are 0, infinity, 1, c/d. We use the
rescaled affine coordinates (X,K Y), in which both hyperbola chords
and displacements have the slopes of (118). The normalizations on a
pair of frames are also checked to preserve each loss count.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
variable (A : Split h z) {m n : ℂ}

lemma scaled_first (hm : m ≠ 0) (hn : n ≠ 0) :
    (A.scale m n hm hn).disc (A.scale m n hm hn).a (A.scale m n hm hn).c =
      A.disc A.a A.c/m^4 := by
  have hX : (A.scale m n hm hn).Xc (A.scale m n hm hn).a (A.scale m n hm hn).c =
      n/m^3*A.Xc A.a A.c := by
    simp only [Xc,scale_a,scale_b,scale_c,scale_B,scale_D,scale_p]
    field_simp
  have hY : (A.scale m n hm hn).Yc (A.scale m n hm hn).a (A.scale m n hm hn).c =
      A.Yc A.a A.c/(m*n) := by
    simp only [Yc,scale_a,scale_c,scale_d,scale_B,scale_D,scale_q]
    field_simp
  rw [disc,hX,hY,scale_a,scale_c,disc]
  field_simp

lemma scaled_second (hm : m ≠ 0) (hn : n ≠ 0) :
    (A.scale m n hm hn).disc (A.scale m n hm hn).b (A.scale m n hm hn).d =
      A.disc A.b A.d/n^4 := by
  have hX : (A.scale m n hm hn).Xc (A.scale m n hm hn).b (A.scale m n hm hn).d =
      A.Xc A.b A.d/(m*n) := by
    simp only [Xc,scale_a,scale_b,scale_d,scale_B,scale_D,scale_p]
    field_simp
  have hY : (A.scale m n hm hn).Yc (A.scale m n hm hn).b (A.scale m n hm hn).d =
      m/n^3*A.Yc A.b A.d := by
    simp only [Yc,scale_b,scale_c,scale_d,scale_B,scale_D,scale_q]
    field_simp
  rw [disc,hX,hY,scale_b,scale_d,disc]
  field_simp

lemma normalized_good₁ (hb : A.b ≠ 0) : (A.normalize hb).good₁ ↔ A.good₁ := by
  unfold normalize good₁
  rw [scaled_first]
  exact ⟨fun h he => h (by rw [he,zero_div]),fun h => div_ne_zero h (pow_ne_zero _ hb)⟩

lemma normalized_good₂ (hb : A.b ≠ 0) : (A.normalize hb).good₂ ↔ A.good₂ := by
  unfold normalize good₂
  rw [scaled_second]
  exact ⟨fun h he => h (by rw [he,zero_div]),fun h => div_ne_zero h
    (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hb)) A.a0))⟩

end Split

/-- Scalar data for the normalized affine action. Lowercase k denotes
the nonzero hyperbola constant, and l the overall linear scale. -/
structure Chart where
  c : ℂ
  d : ℂ
  k : ℂ
  l : ℂ
  p : ℂ
  q : ℂ
  hc : c ≠ 0
  hd : d ≠ 0
  hk : k ≠ 0
  hl : l ≠ 0
  ne : c ≠ d

namespace Chart
variable (S : Chart)

def P (x : ℂ) : Bi := (x,S.k/x)
def P₁ : Bi := S.P 1
def P₂ : Bi := S.P (S.c/S.d)
def Q₁ : Bi := S.P S.c
def Q₂ : Bi := S.P S.d
def T (w : Bi) : Bi :=
  (S.p + S.l*(w.2-w.1),S.q + S.l*(S.d*w.2-S.c*w.1))

lemma P₁_eq : S.P₁ = (1,S.k) := by simp [P₁,P]
lemma P₂_eq : S.P₂ = (S.c/S.d,S.d*S.k/S.c) := by
  dsimp only [P₂,P]
  congr 1
  rw [div_div_eq_mul_div]
  ring

lemma injective : Function.Injective S.T := by
  intro x y he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [T] at hx hy
  have hn := mul_ne_zero S.hl (sub_ne_zero.mpr S.ne)
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show S.l*(S.c-S.d)*(x.1-y.1) = 0 from ?_)).resolve_left hn
    linear_combination S.d*hx - hy
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show S.l*(S.c-S.d)*(x.2-y.2) = 0 from ?_)).resolve_left hn
    linear_combination S.c*hx - hy

lemma chord {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (S.P x).2-(S.P y).2 = (-S.k/(x*y))*((S.P x).1-(S.P y).1) := by
  dsimp only [P]
  field_simp
  ring

lemma image_chord {x y a b : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : x ≠ y) (h₁ : S.T (S.P x) = S.P a) (h₂ : S.T (S.P y) = S.P b) :
    S.d*(-S.k/(x*y))-S.c = (-S.k/(a*b))*(-S.k/(x*y)-1) := by
  have h := S.chord ha hb
  rw [← h₁,← h₂] at h
  apply mul_left_cancel₀ (mul_ne_zero S.hl (sub_ne_zero.mpr hn))
  dsimp only [T] at h
  have he := S.chord hx hy
  change (S.P x).2-(S.P y).2 = (-S.k/(x*y))*(x-y) at he
  change S.q + S.l*(S.d*(S.P x).2-S.c*x) - (S.q + S.l*(S.d*(S.P y).2-S.c*y)) =
    _ * (S.p + S.l*((S.P x).2-x) - (S.p + S.l*((S.P y).2-y))) at h
  linear_combination h - S.l*(S.d-(-S.k/(a*b))) * he

lemma fixed_slope {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hn : x ≠ y)
    (h₁ : S.T (S.P x) = S.P x) (h₂ : S.T (S.P y) = S.P y) :
    S.l*(-S.k/(x*y)-1) = 1 := by
  have h : S.p + S.l*((S.P x).2-x) - (S.p+S.l*((S.P y).2-y)) = x-y :=
    congrArg₂ (fun u v : Bi => u.1 - v.1) h₁ h₂
  have he := S.chord hx hy
  change (S.P x).2-(S.P y).2 = (-S.k/(x*y))*(x-y) at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination h - S.l * he

lemma swapped_slope {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hn : x ≠ y)
    (h₁ : S.T (S.P x) = S.P y) (h₂ : S.T (S.P y) = S.P x) :
    S.l*(-S.k/(x*y)-1) = -1 := by
  have h : S.p + S.l*((S.P x).2-x) - (S.p+S.l*((S.P y).2-y)) = y-x :=
    congrArg₂ (fun u v : Bi => u.1 - v.1) h₁ h₂
  have he := S.chord hx hy
  change (S.P x).2-(S.P y).2 = (-S.k/(x*y))*(x-y) at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination h - S.l * he

lemma P_ne : S.P₁ ≠ S.P₂ := by
  intro he
  have hh : 1 = S.c/S.d := congrArg Prod.fst he
  exact S.ne (by simpa using ((eq_div_iff S.hd).mp hh).symm)

lemma Q_ne : S.Q₁ ≠ S.Q₂ := fun he => S.ne (congrArg Prod.fst he)

lemma d_one (he : S.d = 1) : S.P₁ = S.Q₂ ∧ S.P₂ = S.Q₁ := by
  simp [P₁,P₂,Q₁,Q₂,he]

lemma Q₁_P₂ (he : S.Q₁ = S.P₂) : S.d = 1 := by
  have hh : S.c = S.c/S.d := congrArg Prod.fst he
  exact mul_left_cancel₀ S.hc (((eq_div_iff S.hd).mp hh).trans (mul_one _).symm)

lemma shift_fixed (h : S.T S.P₁ = S.P₁) :
    S.p = 1 + S.l*(1-S.k) ∧ S.q = S.k + S.l*(S.c-S.d*S.k) := by
  rw [S.P₁_eq] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only [T] at hx hy
  exact ⟨by linear_combination hx,by linear_combination hy⟩

lemma shift_cross (h : S.T S.P₁ = S.P₂) :
    S.p = S.c/S.d + S.l*(1-S.k) ∧ S.q = S.d*S.k/S.c + S.l*(S.c-S.d*S.k) := by
  rw [S.P₁_eq,S.P₂_eq] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only [T] at hx hy
  exact ⟨by linear_combination hx,by linear_combination hy⟩

lemma point_eq {x y : ℂ} : S.P x = S.P y ↔ x = y :=
  ⟨fun he => congrArg Prod.fst he,fun he => congrArg S.P he⟩

lemma fixed_forces (he : S.T S.P₁ = S.P₁) (h : S.T S.Q₂ = S.Q₂)
    (hd : S.d ≠ 1) :
    S.l*(S.k+S.d) = -S.d ∧ S.l*S.d*(S.k+S.c) = S.k := by
  obtain ⟨hp,hq⟩ := S.shift_fixed he
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only [T,Q₂,P] at hx hy
  rw [hp] at hx
  rw [hq] at hy
  have hn := S.hd
  field_simp at hx hy
  constructor <;> apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
  · linear_combination -hx
  · linear_combination -hy

end Chart

namespace Split
variable {A : Split h z}

def ratio (A : Split h z) := A.B/A.D
lemma ratio_ne (A : Split h z) : A.ratio ≠ 0 := div_ne_zero A.B0 A.D0

def rescale (A : Split h z) (x : Bi) : Bi := (x.1,A.ratio*x.2)

lemma rescale_inj (A : Split h z) : Function.Injective A.rescale := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext h₁ (mul_left_cancel₀ A.ratio_ne h₂)

/-- A normalized split system gives the affine chart without extending
the field or extracting any roots. -/
structure Standard (A : Split h z) : Prop where
  toNormal : A.Normal
  nonzero : A.c ≠ 0

namespace Standard
variable (S : A.Standard)

def chart : Chart where
  c := -A.ratio*A.c
  d := A.ratio*A.d
  k := A.ratio
  l := A.D
  p := A.p
  q := A.ratio*A.q
  hc := mul_ne_zero (neg_ne_zero.mpr A.ratio_ne) S.nonzero
  hd := mul_ne_zero A.ratio_ne A.d0
  hk := A.ratio_ne
  hl := A.D0
  ne := by
    intro he
    apply A.delta0
    rw [delta,S.toNormal.1,S.toNormal.2]
    apply mul_left_cancel₀ A.ratio_ne
    linear_combination he

lemma fields : A.a = -1 ∧ A.b = 1 ∧ A.c = -S.chart.c/S.chart.k ∧
    A.d = S.chart.d/S.chart.k ∧ A.B = S.chart.k*S.chart.l ∧
    A.D = S.chart.l ∧ A.p = S.chart.p ∧ A.q = S.chart.q/S.chart.k := by
  have hk := A.ratio_ne
  refine ⟨S.toNormal.1,S.toNormal.2,?_,?_,?_,rfl,rfl,?_⟩
  · change A.c = -(-A.ratio*A.c)/A.ratio
    field_simp
  · exact (mul_div_cancel_left₀ _ hk).symm
  · exact (div_mul_cancel₀ _ A.D0).symm
  · exact (mul_div_cancel_left₀ _ hk).symm

lemma p₁ : A.rescale A.P₁ = S.chart.P₁ := by
  simp [rescale,P₁,onP,Chart.P₁,Chart.P,chart,S.toNormal.1,S.toNormal.2]

lemma p₂ : A.rescale A.P₂ = S.chart.P₂ := by
  have hc := S.nonzero
  have hd := A.d0
  have hk := A.ratio_ne
  apply Prod.ext <;> dsimp only [rescale,P₂,onP,Chart.P₂,Chart.P,chart] <;> field_simp

lemma q₁ : A.rescale A.Q₁ = S.chart.Q₁ := by
  have hc := S.nonzero
  have hB := A.B0
  have hD := A.D0
  apply Prod.ext <;> dsimp only [rescale,Q₁,Chart.Q₁,Chart.P,chart,ratio] <;>
    rw [S.toNormal.1] <;> field_simp

lemma q₂ : A.rescale A.Q₂ = S.chart.Q₂ := by
  have hd := A.d0
  have hB := A.B0
  have hD := A.D0
  apply Prod.ext <;> dsimp only [rescale,Q₂,Chart.Q₂,Chart.P,chart,ratio] <;>
    rw [S.toNormal.2] <;> field_simp

lemma action (x : Bi) : A.rescale (A.move x) = S.chart.T (A.rescale x) := by
  have hd := A.D0
  simp only [rescale,move,aff,Chart.T,chart,ratio,S.toNormal.1,S.toNormal.2]
  apply Prod.ext <;> dsimp only <;> field_simp <;> ring

lemma move_iff {x y : Bi} : A.move x = y ↔ S.chart.T (A.rescale x) = A.rescale y := by
  rw [← S.action]
  exact A.rescale_inj.eq_iff.symm

lemma along₁ {x y : Bi} :
    along A.a A.c x y ↔ (A.rescale x).2 - (A.rescale y).2 =
      S.chart.c*((A.rescale x).1-(A.rescale y).1) := by
  dsimp only [along,rescale,chart]
  rw [S.toNormal.1]
  constructor
  · intro he
    linear_combination -A.ratio * he
  · intro he
    apply mul_left_cancel₀ A.ratio_ne
    linear_combination -he

lemma along₂ {x y : Bi} :
    along A.b A.d x y ↔ (A.rescale x).2 - (A.rescale y).2 =
      S.chart.d*((A.rescale x).1-(A.rescale y).1) := by
  dsimp only [along,rescale,chart]
  rw [S.toNormal.2]
  constructor
  · intro he
    linear_combination A.ratio * he
  · intro he
    apply mul_left_cancel₀ A.ratio_ne
    linear_combination he

lemma mp₁₁ : A.move A.P₁ = A.P₁ ↔ S.chart.T S.chart.P₁ = S.chart.P₁ := by
  rw [S.move_iff,S.p₁]

lemma mp₁₂ : A.move A.P₁ = A.P₂ ↔ S.chart.T S.chart.P₁ = S.chart.P₂ := by
  rw [S.move_iff,S.p₁,S.p₂]

lemma mp₂₁ : A.move A.P₂ = A.P₁ ↔ S.chart.T S.chart.P₂ = S.chart.P₁ := by
  rw [S.move_iff,S.p₂,S.p₁]

lemma mp₂₂ : A.move A.P₂ = A.P₂ ↔ S.chart.T S.chart.P₂ = S.chart.P₂ := by
  rw [S.move_iff,S.p₂]

lemma mq₁₁ : A.move A.Q₁ = A.Q₁ ↔ S.chart.T S.chart.Q₁ = S.chart.Q₁ := by
  rw [S.move_iff,S.q₁]

lemma mq₁₂ : A.move A.Q₁ = A.Q₂ ↔ S.chart.T S.chart.Q₁ = S.chart.Q₂ := by
  rw [S.move_iff,S.q₁,S.q₂]

lemma mq₂₁ : A.move A.Q₂ = A.Q₁ ↔ S.chart.T S.chart.Q₂ = S.chart.Q₁ := by
  rw [S.move_iff,S.q₂,S.q₁]

lemma mq₂₂ : A.move A.Q₂ = A.Q₂ ↔ S.chart.T S.chart.Q₂ = S.chart.Q₂ := by
  rw [S.move_iff,S.q₂]

lemma bridge₁ : A.move A.Q₁ = A.P₂ ↔ S.chart.T S.chart.Q₁ = S.chart.P₂ := by
  rw [S.move_iff,S.q₁,S.p₂]

lemma bridge₂ : A.move A.Q₂ = A.P₁ ↔ S.chart.T S.chart.Q₂ = S.chart.P₁ := by
  rw [S.move_iff,S.q₂,S.p₁]

lemma no_double (H : Hard h) (h₁ : S.chart.T S.chart.Q₁ = S.chart.P₂)
    (h₂ : S.chart.T S.chart.Q₂ = S.chart.P₁) : False :=
  A.no_bridges (H.both A).1 (H.both A).2 (S.bridge₁.mpr h₁) (S.bridge₂.mpr h₂)

end Standard
end Split

end
end PU2.QR3.G10NoPlane
