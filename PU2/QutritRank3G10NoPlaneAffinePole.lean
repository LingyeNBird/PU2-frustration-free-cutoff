module

public import PU2.QutritRank3G10NoPlaneCommon
public import PU2.QutritRank3G10NoPlaneAffineGeometry

@[expose] public section


/-!
# Recovery of a row at the possible poles

The two binary input modes read out the coordinates of a possible
row dependence. Multiplication by X(i)Y(i) removes the denominators.
At either source the recovered covector annihilates the corresponding
continuation matrix. No quotient of the input space or limiting choice
of bases is needed.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
open Filter
variable {A : Split h z}

/-- The two nonzero coefficients on the binary modes, after division
by the common scalar X(i)Y(i). -/
def axis₁ (A : Split h z) : Bi := (-A.a*A.b) • A.dir₁
def axis₂ (A : Split h z) : Bi := (A.c*A.d) • A.dir₂

lemma axes_ne (H : Hard h) (A : Split h z) : wedge A.axis₁ A.axis₂ ≠ 0 := by
  obtain ⟨hb,hc⟩ := H.both A
  rw [axis₁,axis₂,wedge_smul_left,wedge_smul_right]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr A.a0) hb)
    (mul_ne_zero (mul_ne_zero hc A.d0) A.independent)

lemma read₁ (A : Split h z) (i : Bi) : A.fixed i A.mode₁ = (A.iX i*A.iY i) • A.axis₁ := by
  rw [A.fixed_mode₁,axis₁,smul_smul]

lemma read₂ (A : Split h z) (i : Bi) : A.fixed i A.mode₂ = (A.iX i*A.iY i) • A.axis₂ := by
  rw [A.fixed_mode₂,axis₂,smul_smul]
  module

/-- The divided second pair at one fixed target. -/
structure Pencil (A : Split h z) where
  row : Bi → A.Input → Bi
  lin : ∀ i x, row i x = i.1 • row e₁ x + i.2 • row e₂ x
  dep : A.Fails → ∀ i : Bi, i.1*i.2 ≠ 0 → Dep (A.fixed i) (row i)

/-- An input on which the fixed pair vanishes identifies a constant
linear combination of the divided second pair. -/
structure Witness (P : A.Pencil) (p : Bi) : Prop where
  nz : p ≠ 0
  exists_word : ∃ x : A.Input, (∀ i, A.fixed i x = 0) ∧
    ∀ i : Bi, i.1*i.2 ≠ 0 → P.row i x ≠ 0 ∧ dot p (P.row i x) = 0

def focus₁ (A : Split h z) : A.Pencil where
  row := A.target₁
  lin := A.target₁_linear
  dep := fun hf _ hn => A.family₁ hf (left_ne_zero_of_mul hn)

def focus₂ (A : Split h z) : A.Pencil where
  row := A.target₂
  lin := A.target₂_linear
  dep := fun hf _ hn => A.family₂ hf (right_ne_zero_of_mul hn)

namespace Pencil
variable (P : A.Pencil)

def response (p i : Bi) : Bi :=
  (wedge A.axis₁ A.axis₂)⁻¹ •
    (-(dot p (P.row i A.mode₁)) • G10NoPlane.normal A.axis₂ +
      dot p (P.row i A.mode₂) • G10NoPlane.normal A.axis₁)

lemma dot_response (p i v : Bi) :
    dot (P.response p i) v = (wedge A.axis₁ A.axis₂)⁻¹ *
      (dot p (P.row i A.mode₁) * wedge v A.axis₂ +
       dot p (P.row i A.mode₂) * wedge A.axis₁ v) := by
  rw [response,smul_dot,show ∀ x y z, dot (x+y) z = dot x z + dot y z by
    intro x y z; simp only [dot,Prod.fst_add,Prod.snd_add]; ring,smul_dot,smul_dot,
    dot_normal,dot_normal,wedge_swap v]
  ring

lemma rec₁ (H : Hard h) (p i : Bi) : dot (P.response p i) A.axis₁ = dot p (P.row i A.mode₁) := by
  rw [P.dot_response,wedge_self,mul_zero,add_zero,mul_comm (dot _ _),inv_mul_cancel_left₀
    (axes_ne H A)]

lemma rec₂ (H : Hard h) (p i : Bi) : dot (P.response p i) A.axis₂ = dot p (P.row i A.mode₂) := by
  rw [P.dot_response,wedge_self,mul_zero,zero_add,mul_comm (dot _ _),inv_mul_cancel_left₀
    (axes_ne H A)]

lemma response_linear (p i : Bi) :
    P.response p i = i.1 • P.response p e₁ + i.2 • P.response p e₂ := by
  unfold response
  rw [P.lin i A.mode₁,P.lin i A.mode₂]
  simp only [dot_add,dot_smul]
  module

lemma row_curve {i : ℂ → Bi} (hi : Curve i) (x : A.Input) : Curve fun t => P.row (i t) x := by
  conv => arg 1; ext t; rw [P.lin (i t)]
  exact (Curve.smul (Model.fst_param hi) (Curve.const _)).add
    (Curve.smul (Model.snd_param hi) (Curve.const _))

lemma response_curve {i : ℂ → Bi} (hi : Curve i) (p : Bi) :
    Curve fun t => P.response p (i t) := by
  conv => arg 1; ext t; rw [P.response_linear p (i t)]
  exact (Curve.smul (Model.fst_param hi) (Curve.const _)).add
    (Curve.smul (Model.snd_param hi) (Curve.const _))

end Pencil

namespace Witness
variable {P : A.Pencil} {p : Bi}

lemma pole_open (W : Witness P p) (H : Hard h) {i : Bi} (hi : i.1*i.2 ≠ 0)
    (hv : A.iX i*A.iY i ≠ 0) (x : A.Input) :
    A.iX i*A.iY i * dot p (P.row i x) = dot (P.response p i) (A.fixed i x) := by
  obtain ⟨w,hw,hj⟩ := W.exists_word
  have he := (P.dep (H.fail A) i hi).pole (hw i) (hj i hi).1 W.nz (hj i hi).2
    (A.read₁ i) (A.read₂ i) hv (axes_ne H A) x
  rw [P.dot_response,← he]
  have hn := axes_ne H A
  field_simp

lemma regular {i : Bi} (A : Split h z) :
    ∃ f : ℂ → Bi, Curve f ∧ f 0 = i ∧ ∀ᶠ t in cofinite,
      (f t).1*(f t).2 ≠ 0 ∧ A.iX (f t)*A.iY (f t) ≠ 0 := by
  obtain ⟨s,hu,hs⟩ := (A.param_xy.and nonzero_param).exists
  let f := fun t : ℂ => (1-t) • i + t • A.param s
  have hf : Curve f := Curve.line _ _
  have he : f 1 = A.param s := by simp [f]
  refine ⟨f,hf,by simp [f],?_⟩
  refine (((Model.fst_param hf).mul (Model.snd_param hf)).generic_ne (u := 1)
    (by rwa [he])).and (((A.iX_curve hf).mul (A.iY_curve hf)).generic_ne (u := 1) ?_)
  rw [he,A.param_X,A.param_Y]
  exact mul_ne_zero (mul_ne_zero A.delta0 hs) A.delta0

/-- The cleared identity (113), valid at the two poles as well. -/
lemma pole (W : Witness P p) (H : Hard h) (i : Bi) (x : A.Input) :
    A.iX i*A.iY i * dot p (P.row i x) = dot (P.response p i) (A.fixed i x) := by
  obtain ⟨f,hf,h₀,ho⟩ := regular (i := i) A
  have hc := (((A.iX_curve hf).mul (A.iY_curve hf)).mul
    (dot_curve (Curve.const p) (P.row_curve hf x))).sub
      (dot_curve (P.response_curve hf p) (A.fixed_curve hf x))
  have hh := hc.zero_of_generic (ho.mono fun _ ht => sub_eq_zero.mpr
    (W.pole_open H ht.1 ht.2 x)) 0
  rwa [h₀,sub_eq_zero] at hh

lemma kill₁ (W : Witness P p) (H : Hard h) (w : Bi) :
    dot (P.response p A.src₁) (A.M₁ w) = 0 := by
  obtain ⟨x,hx,_⟩ := A.lift_cuts w 0
  have he := W.pole H A.src₁ x
  rw [A.X₁,zero_mul,zero_mul,A.fixed_src₁,hx,dot_smul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero A.B0 (pow_ne_zero _ A.delta0)))

lemma kill₂ (W : Witness P p) (H : Hard h) (w : Bi) :
    dot (P.response p A.src₂) (A.M₂ w) = 0 := by
  obtain ⟨x,_,hx⟩ := A.lift_cuts 0 w
  have he := W.pole H A.src₂ x
  rw [A.Y₂,mul_zero,zero_mul,A.fixed_src₂,hx,dot_smul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero A.D0 (pow_ne_zero _ A.delta0))

lemma response_zero (W : Witness P p) (H : Hard h) (hg : A.good₁) :
    P.response p A.src₁ = 0 := by
  apply bi_zero
  intro w
  obtain ⟨v,rfl⟩ := A.mat_surj hg w
  exact W.kill₁ H v

lemma kill_binary (W : Witness P p) (H : Hard h) (hg : A.good₁) :
    dot p (P.row A.src₁ A.mode₁) = 0 ∧ dot p (P.row A.src₁ A.mode₂) = 0 := by
  rw [← P.rec₁ H,← P.rec₂ H,W.response_zero H hg,zero_dot,zero_dot]
  exact ⟨rfl,rfl⟩

lemma pole_dir₁ (_W : Witness P p) (H : Hard h) {i : Bi}
    (hk : dot (P.response p i) A.dir₁ = 0) : dot p (P.row i A.mode₁) = 0 := by
  rw [← P.rec₁ H,axis₁,dot_smul,hk,mul_zero]

lemma pole_dir₂ (_W : Witness P p) (H : Hard h) {i : Bi}
    (hk : dot (P.response p i) A.dir₂ = 0) : dot p (P.row i A.mode₂) = 0 := by
  rw [← P.rec₂ H,axis₂,dot_smul,hk,mul_zero]

/-- For one loss, the pole at the good index is removable. -/
lemma proportional (W : Witness P p) (H : Hard h) (hg : A.good₁)
    (i j : Bi) :
    A.iX i • P.response p j = A.iX j • P.response p i := by
  have hz := W.response_zero H hg
  rw [P.response_linear] at hz
  rw [P.response_linear p i,P.response_linear p j]
  unfold iX
  dsimp only [src₁] at hz
  linear_combination (norm := module) (i.1*j.2-i.2*j.1) • hz


lemma self (H : Hard h) {j : Bi} {k : ℂ}
    (hj : ∀ x, P.row j x = k • A.fixed j x) :
    P.response p j = (k*A.iX j*A.iY j) • p := by
  apply sub_eq_zero.mp
  have he (w : Bi) : dot (P.response p j - (k*A.iX j*A.iY j) • p) w =
      dot (P.response p j) w - (k*A.iX j*A.iY j)*dot p w := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  apply annihilate (axes_ne H A)
  · rw [he,P.rec₁ H,hj,A.read₁,dot_smul,dot_smul]
    ring
  · rw [he,P.rec₂ H,hj,A.read₂,dot_smul,dot_smul]
    ring

lemma coefficient (W : Witness P p) (H : Hard h) (hg : A.good₁) {j : Bi} {k : ℂ}
    (hj : ∀ x, P.row j x = k • A.fixed j x) (hx : A.iX j ≠ 0) (i : Bi) :
    P.response p i = (k*A.iY j*A.iX i) • p := by
  have he := W.proportional H hg j i
  rw [self (p := p) (P := P) H hj] at he
  apply smul_right_injective _ hx
  dsimp only
  rw [he]
  module

lemma identity (W : Witness P p) (H : Hard h) (hg : A.good₁) {j : Bi} {k : ℂ}
    (hj : ∀ x, P.row j x = k • A.fixed j x) (hx : A.iX j ≠ 0)
    {i : Bi} (hi : A.iX i ≠ 0) (x : A.Input) :
    A.iY i * dot p (P.row i x) = k*A.iY j * dot p (A.fixed i x) := by
  have he := W.pole H i x
  rw [W.coefficient H hg hj hx,smul_dot] at he
  apply mul_left_cancel₀ hi
  linear_combination he

lemma parallel_loss (W : Witness P p) (H : Hard h) (hg : A.good₁) {j : Bi} {k : ℂ}
    (hj : ∀ x, P.row j x = k • A.fixed j x) (hx : A.iX j ≠ 0)
    (hy : A.iY j ≠ 0) (hk : k ≠ 0)
    {t : ℂ} (h : A.Continues A.b A.d t) : p.2 = p.1*t := by
  have he := W.kill₂ H (1,0)
  rw [W.coefficient H hg hj hx,A.X₂,smul_dot] at he
  have hv := (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero hk hy) A.delta0)
  dsimp only [M₂,mat,dot] at hv
  rw [h.fst] at hv
  apply mul_left_cancel₀ (mul_ne_zero (H.both A).1 A.d0)
  linear_combination -hv

end Witness

lemma iX₁ (A : Split h z) : A.iX e₁ = A.a := by simp [iX,e₁]
lemma iY₁ (A : Split h z) : A.iY e₁ = A.c := by simp [iY,e₁]
lemma iX₂ (A : Split h z) : A.iX e₂ = A.b := by simp [iX,e₂]
lemma iY₂ (A : Split h z) : A.iY e₂ = A.d := by simp [iY,e₂]

lemma dot_parallel {p : Bi} {t : ℂ} (ht : p.2 = p.1*t) (w : Bi) :
    dot p w = p.1 * dot (1,t) w := by
  simp only [dot,ht]
  ring

lemma fst_nonzero {p : Bi} {t : ℂ} (hp : p ≠ 0) (ht : p.2 = p.1*t) : p.1 ≠ 0 := by
  intro he
  exact hp (Prod.ext he (by rw [ht,he,zero_mul]; rfl))

lemma witness₁_eq (H : Hard h) (hg : A.good₁) {p : Bi} (W : Witness A.focus₁ p)
    {t : ℂ} (h : A.Continues A.b A.d t) : p.2 = p.1*t :=
  W.parallel_loss H hg (j := e₁) A.target₁_self (by rw [A.iX₁]; exact A.a0)
    (by rw [A.iY₁]; exact (H.both A).2) (mul_ne_zero (neg_ne_zero.mpr A.B0) A.delta0) h

lemma witness₂_eq (H : Hard h) (hg : A.good₁) {p : Bi} (W : Witness A.focus₂ p)
    {t : ℂ} (h : A.Continues A.b A.d t) : p.2 = p.1*t :=
  W.parallel_loss H hg (j := e₂) A.target₂_self (by rw [A.iX₂]; exact (H.both A).1)
    (by rw [A.iY₂]; exact A.d0) (mul_ne_zero A.D0 A.delta0) h

/-- The fixed-target identity (112) on the remaining linear coefficient. -/
lemma identity₂ (H : Hard h) (hg : A.good₁) {p : Bi} (W : Witness A.focus₁ p)
    {t : ℂ} (h : A.Continues A.b A.d t) (x : A.Input) :
    A.d * dot (1,t) (A.target₁ e₂ x) = -A.B*A.delta*A.c * dot (1,t) (A.fixed e₂ x) := by
  have hy := witness₁_eq H hg W h
  have he := W.identity H hg (j := e₁) A.target₁_self (by rw [A.iX₁]; exact A.a0)
    (i := e₂) (by rw [A.iX₂]; exact (H.both A).1) x
  rw [A.iY₁,A.iY₂,dot_parallel hy,dot_parallel hy] at he
  apply mul_left_cancel₀ (fst_nonzero W.nz hy)
  change A.d * (p.1 * dot (1,t) (A.target₁ e₂ x)) = _ at he
  linear_combination he


namespace Witness
variable {p i : Bi}

lemma left₁ (W : Witness A.focus₁ p) (H : Hard h) (hi : i.1*i.2 ≠ 0)
    (h₁ : dot p A.dir₁ ≠ 0) (hk : dot (A.focus₁.response p i) A.dir₁ = 0) :
    along A.a A.c (A.W i) A.P₁ := by
  have he := W.pole_dir₁ H hk
  change dot p (A.T (A.pencil₁ i) (A.con e₁) A.mode₁) = 0 at he
  rw [A.mode_T₁,A.con_e₁,dot_smul] at he
  apply A.at_e₁₁ hi (H.both A).1
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h₁)).resolve_left
    (mul_ne_zero A.a0 (H.both A).2)

lemma left₂ (W : Witness A.focus₁ p) (H : Hard h) (hi : i.1*i.2 ≠ 0)
    (h₂ : dot p A.dir₂ ≠ 0) (hk : dot (A.focus₁.response p i) A.dir₂ = 0) :
    along A.a A.c (A.W i) A.P₂ := by
  have he := W.pole_dir₂ H hk
  change dot p (A.T (A.pencil₁ i) (A.con e₁) A.mode₂) = 0 at he
  rw [A.mode_T₂,A.con_e₁,dot_smul,neg_mul,neg_eq_zero] at he
  apply A.at_e₁₂ hi (H.both A).2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h₂)).resolve_left
    (mul_ne_zero A.a0 (H.both A).2)

lemma right₁ (W : Witness A.focus₂ p) (H : Hard h) (hi : i.1*i.2 ≠ 0)
    (h₁ : dot p A.dir₁ ≠ 0) (hk : dot (A.focus₂.response p i) A.dir₁ = 0) :
    along A.b A.d (A.W i) A.P₁ := by
  have he := W.pole_dir₁ H hk
  change dot p (A.T (A.pencil₂ i) (A.con e₂) A.mode₁) = 0 at he
  rw [A.mode_T₁,A.con_e₂,dot_smul] at he
  apply A.at_e₂₁ hi (H.both A).1
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h₁)).resolve_left
    (mul_ne_zero (H.both A).1 A.d0)

lemma right₂ (W : Witness A.focus₂ p) (H : Hard h) (hi : i.1*i.2 ≠ 0)
    (h₂ : dot p A.dir₂ ≠ 0) (hk : dot (A.focus₂.response p i) A.dir₂ = 0) :
    along A.b A.d (A.W i) A.P₂ := by
  have he := W.pole_dir₂ H hk
  change dot p (A.T (A.pencil₂ i) (A.con e₂) A.mode₂) = 0 at he
  rw [A.mode_T₂,A.con_e₂,dot_smul,neg_mul,neg_eq_zero] at he
  apply A.at_e₂₂ hi (H.both A).2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h₂)).resolve_left
    (mul_ne_zero (H.both A).1 A.d0)

lemma normalize {P : A.Pencil} (W : Witness P p) {t : ℂ} (he : p.2 = p.1*t) :
    Witness P (1,t) := by
  obtain ⟨x,hx,hl⟩ := W.exists_word
  refine ⟨fun h => one_ne_zero (congrArg Prod.fst h),x,hx,fun i hi => ?_⟩
  obtain ⟨hn,hp⟩ := hl i hi
  rw [dot_parallel he] at hp
  exact ⟨hn,(mul_eq_zero.mp hp).resolve_left (fst_nonzero W.nz he)⟩

lemma image_zero {P : A.Pencil} (W : Witness P p) (H : Hard h)
    {i : Bi} (hg : A.iX i*A.iY i ≠ 0) (x : A.Input)
    (hx : A.fixed i x = 0) : dot p (P.row i x) = 0 := by
  have he := W.pole H i x
  rw [hx,dot_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hg

lemma first_pole {P : A.Pencil} (W : Witness P p) (H : Hard h) (hg : A.good₁)
    (i : Bi) (hx : A.iX i = 0) : P.response p i = 0 := by
  have he := W.proportional H hg A.src₂ i
  rw [hx,A.X₂,zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left A.delta0

end Witness
end Split

end
end PU2.QR3.G10NoPlane
