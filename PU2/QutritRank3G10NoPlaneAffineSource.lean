module

public import PU2.QutritRank3G10NoPlaneModelsRows
public import PU2.QutritRank3G10NoPlaneModelsChange
public import PU2.QutritRank3G10NoPlaneModelsPencil

@[expose] public section


/-!
# Specializing a simple binary source

At a source, the first pair factors through two free middle
contractions. The other pair is diagonal on the two binary inputs.
If the continuation matrix is invertible, a vanishing determinant
then forces equality with one of two fixed predecessor points.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
open Filter
variable (A : Split h z)

/-- The middle coordinates in the target basis are freely assignable. -/
lemma lift_cuts (x y : Bi) : ∃ v : A.Input, A.Xcut v = x ∧ A.Ycut v = y := by
  obtain ⟨v,hu,hv⟩ := A.lift_uv (A.delta⁻¹ • (A.a • x + A.b • y))
    (A.delta⁻¹ • (A.c • x + A.d • y))
  refine ⟨v,?_,?_⟩
  · rw [Xcut,hu,hv,smul_comm A.d,smul_comm A.b,← smul_sub]
    have he : A.d • (A.a • x + A.b • y) - A.b • (A.c • x + A.d • y) =
        A.delta • x := by unfold delta; module
    rw [he,inv_smul_smul₀ A.delta0]
  · rw [Ycut,hu,hv,smul_comm A.a,smul_comm A.c,← smul_sub]
    have he : A.a • (A.c • x + A.d • y) - A.c • (A.a • x + A.b • y) =
        A.delta • y := by unfold delta; module
    rw [he,inv_smul_smul₀ A.delta0]

def good₁ : Prop := A.disc A.a A.c ≠ 0
def good₂ : Prop := A.disc A.b A.d ≠ 0

lemma surj₁ (hg : A.good₁) {i : Bi} (hi : i.1*i.2 ≠ 0) :
    Function.Surjective (A.test A.src₁ i) := by
  intro w
  have hb := mul_ne_zero A.B0 (pow_ne_zero 3 A.delta0)
  obtain ⟨v,hv⟩ := A.mat_surj (r := A.a) (s := A.c) hg
    ((i.1*i.2)⁻¹ • ((A.B*A.delta^3)⁻¹ • w))
  obtain ⟨x,hx,hy⟩ := A.lift_cuts 0 v
  refine ⟨x,?_⟩
  have h₀ : A.M₁ 0 = 0 := by simp [M₁,mat]
  rw [A.at₁,hx,hy,h₀,smul_zero,zero_add,M₁,hv,smul_inv_smul₀ hi,smul_inv_smul₀ hb]

lemma surj₂ (hg : A.good₂) {i : Bi} (hi : i.1*i.2 ≠ 0) :
    Function.Surjective (A.test A.src₂ i) := by
  intro w
  have hb := mul_ne_zero A.D0 (pow_ne_zero 3 A.delta0)
  obtain ⟨v,hv⟩ := A.mat_surj (r := A.b) (s := A.d) hg
    ((i.1*i.2)⁻¹ • ((A.D*A.delta^3)⁻¹ • w))
  obtain ⟨x,hx,hy⟩ := A.lift_cuts v 0
  refine ⟨x,?_⟩
  have h₀ : A.M₂ 0 = 0 := by simp [M₂,mat]
  rw [A.at₂,hx,hy,h₀,smul_zero,zero_add,M₂,hv,smul_inv_smul₀ hi,smul_inv_smul₀ hb]

def leftAt (j i : Bi) := (A.quad i (A.col j)).2.2
def rightAt (j i : Bi) := (A.quad i (A.col j)).1

lemma modes₁ (i j : Bi) : A.test i j A.mode₁ = (A.iX i*A.iY i*A.leftAt j i) • A.dir₁ :=
  A.mode_T₁ _ _

lemma modes₂ (i j : Bi) : A.test i j A.mode₂ = (-(A.iX i*A.iY i*A.rightAt j i)) • A.dir₂ :=
  A.mode_T₂ _ _

lemma drop (hf : A.Fails) {j : Bi} (hz : A.iX j * A.iY j = 0)
    (ho : ∀ i : Bi, i.1*i.2 ≠ 0 → Function.Surjective (A.test j i)) (i : Bi)
    (hi : i.1*i.2 ≠ 0) (hk : A.iX i * A.iY i ≠ 0) :
    A.leftAt j i * A.rightAt j i = 0 := by
  have h₁ : A.test j i A.mode₁ = 0 := by rw [A.modes₁,hz,zero_mul,zero_smul]
  have h₂ : A.test j i A.mode₂ = 0 := by rw [A.modes₂,hz,zero_mul,neg_zero,zero_smul]
  have he := (hf j i).minor (ho i hi) _ _ h₁ h₂
  rw [A.modes₁,A.modes₂,wedge_smul_left,wedge_smul_right] at he
  by_contra hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  exact mul_ne_zero (mul_ne_zero hk ha) (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hk hb))
    A.independent) he


def param (s : ℂ) : Bi := (A.d*s-A.b,A.a-A.c*s)
lemma param_X (s : ℂ) : A.iX (A.param s) = A.delta*s := by
  dsimp only [param,iX,delta]
  ring

lemma param_Y (s : ℂ) : A.iY (A.param s) = A.delta := by
  dsimp only [param,iY,delta]
  ring

lemma param_xy : ∀ᶠ s in cofinite, (A.param s).1*(A.param s).2 ≠ 0 := by
  have hx : ∀ᶠ s in cofinite, A.d*s-A.b ≠ 0 := by
    have hd := A.d0
    apply (((Scalar.const A.d).mul Scalar.param).sub (Scalar.const A.b)).generic_ne
      (u := A.b/A.d+1)
    rwa [mul_add,mul_div_cancel₀ _ hd,mul_one,add_sub_cancel_left]
  have hy : ∀ᶠ s in cofinite, A.a-A.c*s ≠ 0 :=
    ((Scalar.const A.a).sub ((Scalar.const A.c).mul Scalar.param)).generic_ne (u := 0)
    (by simpa using A.a0)
  exact (hx.and hy).mono (fun _ h => mul_ne_zero h.1 h.2)

def atLeft (j : Bi) (s : ℂ) :=
  j.1*j.2*(s*A.b^2-A.a^2) - A.a*A.b*(A.Xw j - s*A.Yw j)

def atRight (j : Bi) (s : ℂ) :=
  j.1*j.2*(s*A.d^2-A.c^2) - A.c*A.d*(A.Xw j - s*A.Yw j)

lemma left_eq (j : Bi) (s : ℂ) :
    A.leftAt j (A.param s) = A.delta*A.atLeft j s := by
  simp only [leftAt,quad,col,A.param_X,A.param_Y,atLeft]
  ring

lemma right_eq (j : Bi) (s : ℂ) :
    A.rightAt j (A.param s) = A.delta*A.atRight j s := by
  simp only [rightAt,quad,col,A.param_X,A.param_Y,atRight]
  ring

lemma left_poly (j : Bi) : Scalar (A.atLeft j) :=
  ((Scalar.const _).mul ((Scalar.param.mul (Scalar.const _)).sub (Scalar.const _))).sub
    ((Scalar.const _).mul ((Scalar.const _).sub (Scalar.param.mul (Scalar.const _))))

lemma right_poly (j : Bi) : Scalar (A.atRight j) :=
  ((Scalar.const _).mul ((Scalar.param.mul (Scalar.const _)).sub (Scalar.const _))).sub
    ((Scalar.const _).mul ((Scalar.const _).sub (Scalar.param.mul (Scalar.const _))))

lemma alternatives (hf : A.Fails) {j : Bi} (hz : A.iX j * A.iY j = 0)
    (ho : ∀ i : Bi, i.1*i.2 ≠ 0 → Function.Surjective (A.test j i)) :
    (∀ s, A.atLeft j s = 0) ∨ (∀ s, A.atRight j s = 0) := by
  apply zero_of_product (A.left_poly j) (A.right_poly j)
  apply ((A.left_poly j).mul (A.right_poly j)).zero_of_generic
  filter_upwards [A.param_xy,nonzero_param] with s hs ht
  have he := A.drop hf hz ho _ hs (by
    rw [A.param_X,A.param_Y]
    exact mul_ne_zero (mul_ne_zero A.delta0 ht) A.delta0)
  rw [A.left_eq,A.right_eq,mul_mul_mul_comm] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero A.delta0 A.delta0)

/-- The predecessor conic at nonzero finite slope in the X,Y chart. -/
def onP (a b : ℂ) : Bi := (-a/b,-b/a)
def P₁ := onP A.a A.b
def P₂ := onP A.c A.d

def W (i : Bi) : Bi := (A.Xw i/(i.1*i.2),A.Yw i/(i.1*i.2))

lemma atLeft_zero {j : Bi} (hj : j.1*j.2 ≠ 0) (hl : ∀ s, A.atLeft j s = 0) :
    A.b ≠ 0 ∧ A.W j = A.P₁ := by
  have h₀ := hl 0
  have h₁ := hl 1
  unfold atLeft at h₀ h₁
  have ha := A.a0
  have hb : A.b ≠ 0 := by
    intro he
    rw [he] at h₀
    exact mul_ne_zero hj (pow_ne_zero 2 ha) (by linear_combination -h₀)
  refine ⟨hb,Prod.ext ?_ ?_⟩
  · dsimp only [W,P₁,onP]
    rw [div_eq_div_iff hj hb]
    apply mul_left_cancel₀ ha
    linear_combination -h₀
  · dsimp only [W,P₁,onP]
    rw [div_eq_div_iff hj ha]
    apply mul_left_cancel₀ hb
    linear_combination h₁ - h₀

lemma atRight_zero {j : Bi} (hj : j.1*j.2 ≠ 0) (hl : ∀ s, A.atRight j s = 0) :
    A.c ≠ 0 ∧ A.W j = A.P₂ := by
  have h₀ := hl 0
  have h₁ := hl 1
  unfold atRight at h₀ h₁
  have hd := A.d0
  have hc : A.c ≠ 0 := by
    intro he
    rw [he] at h₀ h₁
    exact mul_ne_zero hj (pow_ne_zero 2 hd) (by linear_combination h₁)
  refine ⟨hc,Prod.ext ?_ ?_⟩
  · dsimp only [W,P₂,onP]
    rw [div_eq_div_iff hj hd]
    apply mul_left_cancel₀ hc
    linear_combination -h₀
  · dsimp only [W,P₂,onP]
    rw [div_eq_div_iff hj hc]
    apply mul_left_cancel₀ hd
    linear_combination h₁ - h₀

lemma W_aff {u : Bi} (hx : u.1 ≠ 0) (hy : u.2 ≠ 0) :
    A.W u = A.aff (u.2/u.1) (u.1/u.2) :=
  Prod.ext (A.aff_X hx hy).symm (A.aff_Y hx hy).symm

def move (x : Bi) := A.aff x.1 x.2

lemma move_inj : Function.Injective A.move := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := A.aff_inj he
  exact Prod.ext h₁ h₂

lemma move₁ (hb : A.b ≠ 0) : A.move A.P₁ = A.W A.src₁ := by
  rw [A.W_aff (neg_ne_zero.mpr hb) A.a0]
  simp only [move,P₁,onP,src₁,div_neg,neg_div]

lemma move₂ (hc : A.c ≠ 0) : A.move A.P₂ = A.W A.src₂ := by
  rw [A.W_aff A.d0 (neg_ne_zero.mpr hc)]
  simp only [move,P₂,onP,src₂,div_neg,neg_div]

lemma P_ne (hb : A.b ≠ 0) : A.P₁ ≠ A.P₂ := by
  intro he
  have h₁ : -A.a/A.b = -A.c/A.d := congrArg Prod.fst he
  rw [div_eq_div_iff hb A.d0] at h₁
  exact A.delta0 (by unfold delta; linear_combination -h₁)

/-- The good-index test (110), first edge. -/
lemma good_first (hf : A.Fails) (hb : A.b ≠ 0) (hg : A.good₁) :
    A.move A.P₁ = A.P₁ ∨ A.c ≠ 0 ∧ A.move A.P₁ = A.P₂ := by
  have hz := mul_ne_zero (neg_ne_zero.mpr hb) A.a0
  rw [A.move₁ hb]
  exact (A.alternatives hf (j := A.src₁) (by rw [A.X₁,zero_mul])
    (fun _ hi => A.surj₁ hg hi)).imp (fun h => (A.atLeft_zero hz h).2)
      (fun h => A.atRight_zero hz h)

lemma good_second (hf : A.Fails) (hc : A.c ≠ 0) (hg : A.good₂) :
    A.b ≠ 0 ∧ A.move A.P₂ = A.P₁ ∨ A.move A.P₂ = A.P₂ := by
  have hz := mul_ne_zero A.d0 (neg_ne_zero.mpr hc)
  rw [A.move₂ hc]
  exact (A.alternatives hf (j := A.src₂) (by rw [A.Y₂,mul_zero])
    (fun _ hi => A.surj₂ hg hi)).imp (fun h => A.atLeft_zero hz h)
      (fun h => (A.atRight_zero hz h).2)

lemma common_good (hc : A.c = 0) (hb : A.b ≠ 0) : A.good₁ := by
  unfold good₁ disc Xc Yc
  rw [hc]
  have ha := A.a0
  have hd := A.d0
  have hD := A.D0
  simp only [ne_eq,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,add_zero,sub_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hD) (pow_ne_zero _ ha))
    (mul_ne_zero (mul_ne_zero hd hD) (pow_ne_zero _ ha))

lemma common_fixed (hf : A.Fails) (hc : A.c = 0) (hb : A.b ≠ 0) :
    A.move A.P₁ = A.P₁ :=
  (A.good_first hf hb (A.common_good hc hb)).resolve_right (fun h => h.1 hc)


/-- Physical directions of the target evaluations on the two
exceptional output lines. -/
def Q₁ : Bi := (A.B*A.c/(A.D*A.a),A.D*A.a/(A.B*A.c))
def Q₂ : Bi := (A.B*A.d/(A.D*A.b),A.D*A.b/(A.B*A.d))

def next₁ : Bi := (A.Xc A.a A.c/(A.a*A.c),A.Yc A.a A.c/(A.a*A.c))
def next₂ : Bi := (A.Xc A.b A.d/(A.b*A.d),A.Yc A.b A.d/(A.b*A.d))

lemma move_Q₁ (hc : A.c ≠ 0) : A.move A.Q₁ = A.next₁ := A.aff_succ A.a0 hc
lemma move_Q₂ (hb : A.b ≠ 0) : A.move A.Q₂ = A.next₂ := A.aff_succ hb A.d0

def mirror (w : Bi) : Bi := (A.D/A.B*w.1,A.B/A.D*w.2)

lemma mirror_inj : Function.Injective A.mirror := by
  intro u v he
  exact Prod.ext (mul_left_cancel₀ (div_ne_zero A.D0 A.B0) (congrArg Prod.fst he))
    (mul_left_cancel₀ (div_ne_zero A.B0 A.D0) (congrArg Prod.snd he))

lemma move_reverse (w : Bi) : A.reverse.move (A.mirror (A.move w)) = A.mirror w := by
  have hB := A.B0
  have hD := A.D0
  have hd := A.delta0
  dsimp only [move,aff,mirror]
  rw [A.reverse_a,A.reverse_b,A.reverse_c,A.reverse_d,A.reverse_B,A.reverse_D,
    A.reverse_p,A.reverse_q]
  apply Prod.ext <;> dsimp only <;> field_simp <;> unfold delta <;> ring

lemma rev_iff (u v : Bi) : A.reverse.move (A.mirror u) = A.mirror v ↔ A.move v = u := by
  constructor
  · intro he
    exact A.mirror_inj (A.reverse.move_inj ((A.move_reverse v).trans he.symm))
  · rintro rfl
    exact A.move_reverse v

lemma reverse_P₁ (hb : A.b ≠ 0) : A.reverse.P₁ = A.mirror A.Q₂ := by
  have hB := A.B0
  have hD := A.D0
  have hd := A.delta0
  have hn := A.d0
  rw [P₁,onP,A.reverse_a,A.reverse_b]
  apply Prod.ext <;> dsimp only [mirror,Q₂] <;> field_simp

lemma reverse_P₂ (hc : A.c ≠ 0) : A.reverse.P₂ = A.mirror A.Q₁ := by
  have hB := A.B0
  have hD := A.D0
  have hd := A.delta0
  have hn := A.a0
  rw [P₂,onP,A.reverse_c,A.reverse_d]
  apply Prod.ext <;> dsimp only [mirror,Q₁] <;> field_simp

lemma reverse_Q₁ (hc : A.c ≠ 0) : A.reverse.Q₁ = A.mirror A.P₂ := by
  have hB := A.B0
  have hD := A.D0
  have hd := A.delta0
  have hn := A.d0
  rw [Q₁,A.reverse_a,A.reverse_c,A.reverse_B,A.reverse_D]
  apply Prod.ext <;> dsimp only [mirror,P₂,onP] <;> field_simp

lemma reverse_Q₂ (hb : A.b ≠ 0) : A.reverse.Q₂ = A.mirror A.P₁ := by
  have hB := A.B0
  have hD := A.D0
  have hd := A.delta0
  have hn := A.a0
  rw [Q₂,A.reverse_b,A.reverse_d,A.reverse_B,A.reverse_D]
  apply Prod.ext <;> dsimp only [mirror,P₁,onP] <;> field_simp

lemma reverse_common (hf : A.reverse.Fails) (hc : A.c = 0) (hb : A.b ≠ 0) :
    A.next₂ = A.Q₂ := by
  have he := A.reverse.common_fixed hf (by rw [A.reverse_c,hc,neg_zero,zero_div]) (A.reverse_b0 hb)
  rwa [A.reverse_P₁ hb,A.rev_iff,A.move_Q₂ hb] at he

lemma rev_first (hf : A.reverse.Fails) (hb : A.b ≠ 0) (hc : A.c ≠ 0)
    (hg : A.reverse.good₁) :
    A.move A.Q₂ = A.Q₂ ∨ A.move A.Q₁ = A.Q₂ := by
  have he := A.reverse.good_first hf (A.reverse_b0 hb) hg
  rw [A.reverse_P₁ hb,A.reverse_P₂ hc,A.rev_iff,A.rev_iff] at he
  exact he.imp_right And.right

lemma rev_second (hf : A.reverse.Fails) (hb : A.b ≠ 0) (hc : A.c ≠ 0)
    (hg : A.reverse.good₂) :
    A.move A.Q₂ = A.Q₁ ∨ A.move A.Q₁ = A.Q₁ := by
  have he := A.reverse.good_second hf (A.reverse_c0 hc) hg
  rw [A.reverse_P₁ hb,A.reverse_P₂ hc,A.rev_iff,A.rev_iff] at he
  exact he.imp_left And.right

lemma swap_P₁ :
    A.swap.P₁ = (A.P₂.2,A.P₂.1) := by
  simp only [P₁,P₂,onP,swap_a,swap_b]

lemma swap_P₂ : A.swap.P₂ = (A.P₁.2,A.P₁.1) := by
  simp only [P₁,P₂,onP,swap_c,swap_d]

lemma swap_Q₁ : A.swap.Q₁ = (A.Q₂.2,A.Q₂.1) := by
  simp only [Q₁,Q₂,swap_B,swap_D,swap_a,swap_c]

lemma swap_Q₂ : A.swap.Q₂ = (A.Q₁.2,A.Q₁.1) := by
  simp only [Q₁,Q₂,swap_B,swap_D,swap_b,swap_d]

lemma swap_move (v : Bi) :
    A.swap.move (v.2,v.1) = ((A.move v).2,(A.move v).1) := by
  simp only [move,aff,swap_a,swap_b,swap_c,swap_d,swap_p,swap_q,swap_B,swap_D]
  ext <;> ring

lemma swap_good₁ : A.swap.good₁ ↔ A.good₂ := by
  have he : A.swap.disc A.swap.a A.swap.c = A.disc A.b A.d := by
    simp only [disc,Xc,Yc,swap_a,swap_b,swap_c,swap_d,swap_p,swap_q,swap_B,swap_D]
    ring
  rw [good₁,good₂,he]

lemma swap_good₂ : A.swap.good₂ ↔ A.good₁ := by
  rw [← A.swap.swap_good₁,A.swap_swap]

end Split

end
end PU2.QR3.G10NoPlane
