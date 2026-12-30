module

public import PU2.QutritRank3G10NoPlaneDoubleRows
public import PU2.QutritRank3G10NoPlaneModelsPencil

@[expose] public section


/-!
# The two lost modes for a double edge

At a simple loss the inactive first row can be divided by the
parameter. At a double loss two explicit triples (the value at b and
its first variation) are in the kernel of the fixed-target pair.
Their images under the other pair detect the alignment in (128).
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace DoubleChart
open Filter
variable (A : DoubleChart h z)

lemma test_jet (j : Bi) (x : Six) :
    Jet (fun s => A.test (1,s) j x) (A.test ax j x) (A.velocity j x) :=
  Jet.poly_one (z := A.second j x) (w := A.third j x) (fun s => A.transverse s j x)

lemma rate_curve (i : Bi) :
    Scalar fun s => A.rate i (1,s) := by
  have h₁ : Scalar (fun s => A.wx (1,s)) :=
    (Scalar.const (-1)).mul (((Scalar.const A.p).mul (Scalar.const 1)).add Scalar.param)
  have h₂ : Scalar (fun s => A.wy (1,s)) :=
    ((((Scalar.const A.k).mul (Scalar.const 1)).add Scalar.param).mul
      (((Scalar.const A.p).mul (Scalar.const 1)).add Scalar.param)).sub
      (((Scalar.const A.r).mul (Scalar.const 1)).mul
        (((Scalar.const A.q).mul (Scalar.const 1)).add ((Scalar.const A.t).mul Scalar.param)))
  exact ((Scalar.const i.1).mul h₂).sub ((Scalar.const i.2).mul h₁)

lemma test_curve (i : Bi) (x : Six) : Curve fun s => A.test i (1,s) x := by
  have hc : Curve fun s => A.C i (1,s) x := by
    unfold C wz
    dsimp only
    exact (Curve.const ((A.r*(1:ℂ)^2) • ((A.r*i.2) • u x + (A.ell*i.2) • v x +
      (A.r*i.1+A.k*i.2) • (A.d • v x + A.letterQ x)))).add
      (Curve.smul ((Scalar.const A.r).mul (A.rate_curve i))
        (Curve.const (A.d • u x + A.letterP x)))
  have hh : Curve fun s => A.H i (1,s) x := by
    unfold H wz
    dsimp only
    exact (Curve.const (-((A.r*(1:ℂ)^2) • ((A.r*i.1+A.k*i.2) • u x + i.2 • v x)))).add
      (Curve.smul (A.rate_curve i) (Curve.const (A.ell • u x - A.d • v x - A.letterQ x)))
  simp_rw [A.test_eq]
  unfold output
  exact (((Curve.smul (Scalar.const _) (hc.map A.firstOut)).sub
    (Curve.smul (Scalar.const _) (hc.map A.lastOut))).add
    (Curve.smul (Scalar.const _) (hh.map A.firstOut))).add
    (Curve.smul (Scalar.const _) (hh.map A.lastOut))

def divided (j : Bi) (x : Six) : Bi :=
  ((A.velocity j x).1 + A.d*(A.velocity j x).2,(A.test ax j x).2)

lemma derivative (hf : A.Fails) (hd : A.disc = 0) (j : Bi) :
    Dep (A.divided j) (A.test j ax) := by
  refine first_derivative (F := fun s => A.test (1,s) j)
    (G := fun s => A.test j (1,s)) (f₀ := A.test ax j) (f₁ := A.velocity j) A.d
    (A.test_jet j) (A.test_curve j) (Eventually.of_forall (fun s => hf (1,s) j)) ?_
  intro x
  rw [A.at_source]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination A.r^2 * A.bad_row hd (A.middle j x)

def shear (w : Bi) : Bi :=
  (A.r*(A.contact*w.1-A.ell*(A.Bmat w).2),A.r^2*(A.Bmat w).2)

lemma divided_eq (hd : A.disc = 0) (j : Bi) (x : Six) :
    A.divided j x = A.shear (A.middle j x) := by
  rw [divided,A.bad_velocity hd,A.at_source]
  rfl

lemma shear_surj (ht : A.contact ≠ 0) : Function.Surjective A.shear := by
  have hr := A.rn
  intro w
  let b := w.2/A.r^2
  let a := (w.1/A.r + A.ell*b)/A.contact
  have hb : b*A.r^2 = w.2 := div_mul_cancel₀ _ (pow_ne_zero _ hr)
  have ha : a*A.contact = w.1/A.r + A.ell*b := div_mul_cancel₀ _ ht
  refine ⟨(a,A.d*a-b),?_⟩
  have he : (A.Bmat (a,A.d*a-b)).2 = b := by dsimp only [Bmat]; ring
  rw [shear,he]
  apply Prod.ext <;> dsimp only
  · linear_combination A.r * ha + (mul_div_cancel₀ w.1 hr)
  · linear_combination hb

lemma divided_surj (hd : A.disc = 0) (ht : A.contact ≠ 0) {j : Bi}
    (hj : A.wy j ≠ 0 ∨ A.wz j ≠ 0) : Function.Surjective (A.divided j) := by
  intro w
  obtain ⟨v,hv⟩ := A.shear_surj ht w
  obtain ⟨x,hx⟩ := A.mid_onto hj v
  exact ⟨x,by rw [A.divided_eq hd,hx,hv]⟩

lemma transverse_source (hf : A.Fails) (hd : A.disc = 0) (ht : A.contact ≠ 0) :
    A.Aligned := by
  by_contra hn
  obtain ⟨j,hj,hr,hw⟩ := A.separating hn
  have he := (A.derivative hf hd j).minor (A.divided_surj hd ht hw) valMode derMode
  apply A.independent_modes j ax hj hr
  apply he <;> rw [A.divided_eq hd] <;> simp [shear,Bmat,middle,valMode,derMode]

/-- The two rows in (130) can be used in either nonsingular case. -/
lemma expanded (hf : A.Fails) (ho : A.disc ≠ 0 ∨ A.contact ≠ 0) {j : Bi}
    (hj : A.wy j ≠ 0 ∨ A.wz j ≠ 0) :
    ∃ L : Six → Bi, Function.Surjective L ∧ Dep L (A.test j ax) ∧
      ∀ x, A.middle j x = 0 → L x = 0 := by
  by_cases hd : A.disc = 0
  · have ht := ho.resolve_left (not_not.mpr hd)
    refine ⟨_,A.divided_surj hd ht hj,A.derivative hf hd j,?_⟩
    intro x hx
    rw [A.divided_eq hd,hx]
    simp [shear,Bmat]
  refine ⟨_,A.row_surj hj hd,hf ax j,?_⟩
  intro x hx
  rw [A.at_source,hx]
  simp [Bmat]


/-- The pair of vanishing conditions for the middle projection at b. -/
structure Lost (x : Six) : Prop where
  P : A.d • u x + A.letterP x = 0
  Q : A.d • v x + A.letterQ x = A.ell • u x

def vec : Bi := (1,A.d)
def vel : Bi := (0,-A.ell)
def lost₀ : Six := (0,A.vec,0)
def lost₁ : Six := (A.vec,A.vel,0)

lemma lost_value (hd : A.disc = 0) : A.Lost A.lost₀ := by
  unfold disc at hd
  constructor
  · simp [u,lost₀,letterP,px,py,qx,extB,vec,d]
  · simp only [lost₀,u,v,vec,letterQ,qx,qy,extB,Prod.fst_zero,Prod.snd_zero]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    all_goals first | ring1 | linear_combination hd

lemma lost_velocity (hd : A.disc = 0) (ht : A.contact = 0) : A.Lost A.lost₁ := by
  unfold disc at hd
  unfold contact at ht
  constructor
  · simp only [lost₁,u,vec,vel,letterP,px,py,qx,extB,Prod.fst_zero,Prod.snd_zero]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_zero,Prod.snd_zero]
    all_goals first | ring1 | (unfold ell; linear_combination hd)
  · simp only [lost₁,u,v,vec,vel,letterQ,qx,qy,extB,Prod.snd_zero]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    all_goals first | ring1 | linear_combination -ht

variable {A : DoubleChart h z} {x : Six}

lemma Lost.kernel (hx : A.Lost x) (i : Bi) : A.test i by' x = 0 := by
  have hz : A.wz by' = 0 := by simp [wz,by']
  have he : A.ell • u x - A.d • v x - A.letterQ x = 0 := by
    linear_combination (norm := module) -hx.Q
  rw [A.test_eq]
  simp only [C,H,hz,hx.P,he,smul_zero,zero_smul,neg_zero,output,map_zero,
    sub_zero,add_zero]

variable (A)

def gap := A.d + A.k - A.ell

def mix (T : Letter) := A.firstOut T + A.d • A.lastOut T

lemma out_last (hd : A.disc = 0) (c g : Letter) :
    A.output by' c g = -A.mix (c + (A.k+A.d) • g) := by
  have hx : A.nx by' = A.t := by simp [nx,by']
  have hy : A.ny by' = A.d := by simp [ny,d,by']
  rw [output,hx,hy,show nz by' = -1 by simp [nz,by']]
  have he : A.r*A.t = -A.d*(A.k+A.d) := by unfold disc at hd; linear_combination hd
  rw [he]
  simp only [mix,map_add,map_smul]
  module

lemma lost_out (hd : A.disc = 0) {x : Six} (hx : A.Lost x) :
    A.test by' ax x = A.r • (A.gap • A.mix (v x) - (A.r-A.k*A.gap) • A.mix (u x)) := by
  have he : A.ell • u x - A.d • v x - A.letterQ x = 0 := by
    linear_combination (norm := module) -hx.Q
  rw [A.test_eq,A.out_last hd]
  simp only [C,H,hx.P,hx.Q,he,wz,by',ax,smul_zero,add_zero]
  simp only [mix,map_add,map_smul,map_neg,gap]
  module

lemma mix₀ : A.mix (extB A.vec) =
    (A.r+A.d*(A.k+A.d),A.d) := by
  rw [mix,A.firstOut_apply,A.lastOut_apply]
  simp only [extB,vec]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] <;> ring

lemma mix₁ : A.mix (extB A.vel) = (-A.d*A.ell,0) := by
  rw [mix,A.firstOut_apply,A.lastOut_apply]
  simp only [extB,vel]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] <;> ring

lemma lost_det (hd : A.disc = 0) (ht : A.contact = 0) :
    wedge (A.test by' ax A.lost₀) (A.test by' ax A.lost₁) =
    A.r^2*A.gap^2*A.d^2*A.ell := by
  rw [A.lost_out hd (A.lost_value hd),A.lost_out hd (A.lost_velocity hd ht)]
  have hm : A.mix (extB 0) = 0 := by
    rw [show extB 0 = 0 by rfl,mix,map_zero,map_zero,smul_zero,zero_add]
  simp only [u,v,lost₀,lost₁,hm,A.mix₀,A.mix₁,wedge,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,smul_eq_mul]
  ring

lemma base_onto : Function.Surjective (A.test ax by') → A.disc ≠ 0 := by
  intro ho hd
  obtain ⟨x,hx⟩ := ho (1,0)
  rw [A.at_source] at hx
  have he := congrArg (fun p : Bi => p.1 + A.d*p.2) hx
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he
  exact one_ne_zero (α := ℂ) (by linear_combination -he + A.r^2 * A.bad_row hd (A.middle by' x))

lemma fixed_surj : Function.Surjective (A.test (1,1) by') := by
  have h₁ := A.val_test (1,1) by'
  have h₂ := A.der_test (1,1) by'
  have hr : A.rate (1,1) by' = 1 := by simp [rate,by',wx,wy]
  intro w
  let m := -(w.1-(A.p-A.r*A.t)*w.2)/A.r
  let n := (A.k*m-w.2)/A.r
  refine ⟨(0,0,n,m),?_⟩
  have hm : A.r*m = -(w.1-(A.p-A.r*A.t)*w.2) := mul_div_cancel₀ _ A.rn
  have hn : A.r*n = A.k*m-w.2 := mul_div_cancel₀ _ A.rn
  have hp : A.letterP (0,0,n,m) = n • A.target + m • A.speed := by
    simp only [letterP,target,speed,px,py,qx,Prod.fst_zero,Prod.snd_zero,d]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have hq : A.letterQ (0,0,n,m) = m • A.target := by
    rw [letterQ,target]
    simp only [qx,qy,Prod.fst_zero,Prod.snd_zero,d]
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have hlin : A.test (1,1) by' (0,0,n,m) = n • A.test (1,1) by' valMode +
      m • A.test (1,1) by' derMode := by
    rw [A.test_eq,A.test_eq _ _ valMode,A.test_eq _ _ derMode,A.val_C,A.val_H,A.der_C,A.der_H]
    simp only [C,H,hp,hq,show u (0,0,n,m) = 0 by rfl,show v (0,0,n,m) = 0 by rfl,
      output,map_add,map_sub,map_neg,map_smul,map_zero]
    module
  rw [hlin,h₁,h₂,hr,show A.wz by' = 0 by simp [wz,by']]
  apply Prod.ext <;> simp only [line,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination -hm - (A.p-A.r*A.t)*hn
  · linear_combination -hn

lemma gap_zero (hf : A.Fails) (hd : A.disc = 0) (ht : A.contact = 0) : A.gap = 0 := by
  have h₀ := (A.lost_value hd).kernel (1,1)
  have h₁ := (A.lost_velocity hd ht).kernel (1,1)
  have he := (hf (1,1) by').minor A.fixed_surj _ _ h₀ h₁
  have hw : A.test by' (1,1) A.lost₀ = A.test by' ax A.lost₀ ∧
            A.test by' (1,1) A.lost₁ = A.test by' ax A.lost₁ := by
    have eq (x : Six) (hx : A.Lost x) : A.test by' (1,1) x = A.test by' ax x := by
      have hk : A.ell • u x - A.d • v x - A.letterQ x = 0 := by
        linear_combination (norm := module) -hx.Q
      rw [A.test_eq,A.test_eq by' ax]
      simp only [C,H,ax,wz,hx.P,hk,smul_zero]
    exact ⟨eq _ (A.lost_value hd),eq _ (A.lost_velocity hd ht)⟩
  rw [hw.1,hw.2,A.lost_det hd ht] at he
  have hl : A.ell ≠ 0 := by
    intro h₀
    exact A.rn (by unfold contact at ht; rw [h₀] at ht; linear_combination -ht)
  by_contra hn
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ A.rn) (pow_ne_zero _ hn))
    (pow_ne_zero _ (A.bad_ne hd))) hl he

lemma aligned_case (hf : A.Fails) (ha : A.Aligned) :
    A.disc ≠ 0 ∨ A.contact ≠ 0 := by
  by_contra! he
  obtain ⟨hd,ht⟩ := he
  have hg := A.gap_zero hf hd ht
  have hh := A.bad_ne hd
  have hp := ha.1
  have hq := ha.2
  have h₀ : A.d = A.r*A.t := by unfold gap ell at hg; linear_combination hg - hp
  have h₁ : A.d = -A.k*A.t := by unfold d; linear_combination hq
  have h₂ : A.k = -A.r := by
    have hn : A.t ≠ 0 := fun h => hh (by rw [h₀,h,mul_zero])
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (A.k - -A.r)*A.t = 0 from ?_)).resolve_right hn
    linear_combination h₁ - h₀
  have h₃ : A.d + A.k + 1 = 0 := by
    apply (mul_eq_zero.mp (show (A.d+A.k+1)*A.d = 0 from ?_)).resolve_right hh
    unfold disc at hd
    linear_combination hd + h₀
  unfold gap at hg
  unfold contact at ht
  exact hh (by linear_combination ((2*A.d+A.k)*(h₃-hg) - ht - h₂) / 2)

lemma reverse_of_gap (hd : A.disc = 0) (hg : A.gap = 0) : A.reverse.Aligned := by
  unfold gap ell at hg
  have he : A.t*A.r = A.p + A.d := by linear_combination -hg
  have hr := A.rn
  constructor
  · change A.revP = 0
    unfold revP
    rw [← he,mul_div_cancel_right₀ _ hr,sub_self]
  · change A.revQ = 0
    unfold revQ revK
    unfold disc at hd
    field_simp
    linear_combination -hd + A.d * hg

/-- One orientation has a fixed predecessor point. In that orientation
a lost direction, if present, is simple. -/
theorem orient (hf : A.Fails) (hr : A.reverse.Fails) :
    (A.Aligned ∧ (A.disc ≠ 0 ∨ A.contact ≠ 0)) ∨
    (A.reverse.Aligned ∧ (A.reverse.disc ≠ 0 ∨ A.reverse.contact ≠ 0)) := by
  by_cases ha : A.Aligned
  · exact Or.inl ⟨ha,A.aligned_case hf ha⟩
  have hd := not_not.mp (mt (A.good hf) ha)
  have ht := not_not.mp (mt (A.transverse_source hf hd) ha)
  have h₁ := A.reverse_of_gap hd (A.gap_zero hf hd ht)
  exact Or.inr ⟨h₁,A.reverse.aligned_case hr h₁⟩


lemma aligned_rate (ha : A.Aligned) (j : Bi) : A.rate j ax = 0 := by
  simp [rate,wx,wy,ax,ha.1,ha.2]

lemma aligned_der (ha : A.Aligned) (s : ℂ) :
    A.test (1,s) ax derMode = (-(s^2*(A.r+A.k*s)*A.r)) • ((-A.r*A.t,1) : Bi) := by
  rw [A.der_test,A.aligned_rate ha]
  simp only [wz,ax,line,ha.1,zero_sub,neg_mul]
  module

lemma projected (hf : A.Fails) (ha : A.Aligned)
    (ho : A.disc ≠ 0 ∨ A.contact ≠ 0) {s : ℂ} (hs : s ≠ 0) (hs' : A.r+A.k*s ≠ 0)
    {x : Six} (hx : A.middle (1,s) x = 0) :
    dot (1,A.r*A.t) (A.test (1,s) ax x) = 0 := by
  have hz : A.wz (1,s) ≠ 0 := by simpa [wz] using A.rn
  obtain ⟨L,hL,hD,hk⟩ := A.expanded hf ho (Or.inr hz)
  have hm : A.test (1,s) ax derMode ≠ 0 := by
    rw [A.aligned_der ha]
    refine smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ hs) hs') A.rn)) ?_
    exact fun h => one_ne_zero (congrArg Prod.snd h)
  apply hD.last_combination _ (hk derMode (by simp [middle,derMode])) hm _ (hk x hx)
  · intro p hp
    apply bi_zero
    intro v
    obtain ⟨w,rfl⟩ := hL v
    exact hp w
  · rw [A.aligned_der ha,dot_smul]
    simp only [dot]
    ring

/-- Quadratic part of the covector in (130). -/
def weight (s : ℂ) := s*(A.k - A.r*A.t + s)

lemma weight_wy (ha : A.Aligned) (s : ℂ) : A.wy (1,s) = A.weight s := by
  simp only [wy,weight,ha.1,ha.2]
  ring

lemma weight_ne : ∀ᶠ s in cofinite, A.weight s ≠ 0 := by
  have hn : ∀ᶠ s : ℂ in cofinite, A.k-A.r*A.t + s ≠ 0 := by
    apply ((Scalar.const (A.k-A.r*A.t)).add Scalar.param).generic_ne (u := 1-(A.k-A.r*A.t))
    rw [show A.k - A.r*A.t + (1-(A.k-A.r*A.t)) = 1 by ring]
    exact one_ne_zero
  exact (nonzero_param.and hn).mono (fun _ h => mul_ne_zero h.1 h.2)

def probe (s : ℂ) : Six := ((0,A.r),(0,-A.weight s),0,0)

lemma probe_zero (ha : A.Aligned) (s : ℂ) :
    A.middle (1,s) (A.probe s) = 0 := by
  rw [middle,A.weight_wy ha]
  apply Prod.ext <;> simp only [probe,wz,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,Prod.fst_zero,Prod.snd_zero,smul_eq_mul] <;> ring

lemma aligned_t (ha : A.Aligned) : A.t ≠ 0 := by
  intro ht
  exact A.d_or_t.elim (fun hd => hd (by rw [d,ha.2,ht,mul_zero,sub_zero])) (fun hn => hn ht)

lemma aligned_ny (ha : A.Aligned) (s : ℂ) :
    A.ny (1,s) = -(A.r+A.k*s)*(1+A.t*s) := by
  simp [ny,ha.1,ha.2]
  ring

lemma probe_Q (s : ℂ) :
    A.letterQ (A.probe s) = (A.weight s,-A.k*A.weight s,0) := by
  simp [probe,letterQ,qx,qy]

def cx (s : ℂ) := A.r*(A.r+A.k*s)*A.weight s

def cy (s : ℂ) :=
  A.r*(A.r^2*s - (A.k+A.r*A.t)*s*A.weight s +
    (A.r+A.k*s)*A.k*(A.t-1)*A.weight s)

def hy (s : ℂ) := -A.r*((A.r+A.k*s)*A.r - s*A.weight s)

lemma C_probe (ha : A.Aligned) (s : ℂ) :
    A.C (1,s) ax (A.probe s) = (A.cx s,A.cy s,0) := by
  rw [C,A.aligned_rate ha,A.probe_Q]
  simp only [mul_zero,zero_smul,add_zero,u,v,probe,extB,wz,ax,ell,ha.1,d,ha.2]
  ext <;> simp only [cx,cy,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul] <;> ring

lemma H_probe (ha : A.Aligned) (s : ℂ) :
    A.H (1,s) ax (A.probe s) = (0,A.hy s,0) := by
  rw [H,A.aligned_rate ha]
  simp only [zero_smul,add_zero,u,v,probe,extB,wz,ax]
  ext <;> simp only [hy,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_neg,Prod.snd_neg,smul_eq_mul] <;> ring

def rem (s : ℂ) :=
  -A.r*s^2*(A.r+A.k*s)+(1+A.t*s)*((A.r+A.k*s)^2*A.t*(A.r+A.k) -
    (A.r+A.k*s)*(A.k+A.r*A.t)*s+A.r*s^2)

lemma eval_probe (ha : A.Aligned) (s : ℂ) :
    dot (1,A.r*A.t) (A.test (1,s) ax (A.probe s)) =
      A.r*A.weight s*A.rem s := by
  rw [A.test_eq,A.C_probe ha,A.H_probe ha,output,A.aligned_ny ha]
  simp only [dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,A.firstOut_apply,A.lastOut_apply,nz,nx,cx,cy,hy,rem]
  ring


lemma rem_poly : Scalar A.rem := by
  have h := (Scalar.const A.r).add ((Scalar.const A.k).mul Scalar.param)
  have h₀ := ((Scalar.const (-A.r)).mul (Scalar.param.pow 2)).mul h
  have h₁ := (Scalar.const 1).add ((Scalar.const A.t).mul Scalar.param)
  have h₂ := ((h.pow 2).mul (Scalar.const A.t)).mul (Scalar.const (A.r+A.k))
  have h₃ := (h.mul (Scalar.const (A.k+A.r*A.t))).mul Scalar.param
  exact h₀.add (h₁.mul ((h₂.sub h₃).add ((Scalar.const A.r).mul (Scalar.param.pow 2))))

lemma rem_eq (hf : A.Fails) (ha : A.Aligned) : ∀ s, A.rem s = 0 := by
  have ho := A.aligned_case hf ha
  have hn : ∀ᶠ s in cofinite, A.r+A.k*s ≠ 0 :=
    ((Scalar.const A.r).add ((Scalar.const A.k).mul Scalar.param)).generic_ne
      (u := 0) (by simpa using A.rn)
  apply A.rem_poly.zero_of_generic
  filter_upwards [nonzero_param,hn,A.weight_ne] with s hs hn' hw
  have he := A.projected hf ha ho hs hn' (A.probe_zero ha s)
  rw [A.eval_probe ha] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero A.rn hw)

lemma forced_k (hf : A.Fails) (ha : A.Aligned) : A.k = -A.r := by
  have he := A.rem_eq hf ha 0
  unfold rem at he
  have hz : A.r^2*A.t*(A.r+A.k) = 0 := by linear_combination he
  exact eq_neg_of_add_eq_zero_right
    ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (pow_ne_zero _ A.rn) (A.aligned_t ha)))

def residual (s : ℂ) :=
  -A.r^2*s*(1-s) + (1+A.t*s)*(-A.r^2*(1-s)*(A.t-1)+A.r*s)

lemma rem_factor (hk : A.k = -A.r) (s : ℂ) : A.rem s = s*A.residual s := by
  unfold rem residual
  rw [hk]
  ring

lemma residual_poly : Scalar A.residual := by
  have hs := (Scalar.const 1).sub Scalar.param
  have ht := (Scalar.const 1).add ((Scalar.const A.t).mul Scalar.param)
  have h₁ := ((Scalar.const (-A.r^2)).mul Scalar.param).mul hs
  have h₂ := ((Scalar.const (-A.r^2)).mul hs).mul (Scalar.const (A.t-1))
  exact h₁.add (ht.mul (h₂.add ((Scalar.const A.r).mul Scalar.param)))

lemma forced_t (hf : A.Fails) (ha : A.Aligned) : A.t = 1 := by
  have hk := A.forced_k hf ha
  have h₁ : ∀ᶠ s in cofinite, A.residual s = 0 := by
    filter_upwards [nonzero_param] with s hs
    have he := A.rem_eq hf ha s
    rw [A.rem_factor hk] at he
    exact (mul_eq_zero.mp he).resolve_left hs
  have hh := A.residual_poly.zero_of_generic h₁ 0
  unfold residual at hh
  have he : -(A.r^2)*(A.t-1) = 0 := by linear_combination hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (neg_ne_zero.mpr (pow_ne_zero _ A.rn)))

/-- The surviving coefficient at one is twice a nonzero corner. -/
theorem aligned_impossible (hf : A.Fails) (ha : A.Aligned) : False := by
  have he := A.rem_eq hf ha 1
  rw [A.rem_factor (A.forced_k hf ha),residual,A.forced_t hf ha] at he
  exact A.rn (by linear_combination he / 2)

theorem impossible (hf : A.Fails) (hr : A.reverse.Fails) : False := by
  rcases A.orient hf hr with ⟨ha,_⟩ | ⟨ha,_⟩
  · exact A.aligned_impossible hf ha
  · exact A.reverse.aligned_impossible hr ha

include A in
theorem boundary : dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2 := by
  by_contra! he
  exact A.impossible (A.failure (not_le.mpr he.1)) (A.reverse.failure (not_le.mpr he.2))

end DoubleChart

theorem double_case (D : DoubleSeed h z) (hp : NoPred h) (hs : NoSucc h) :
    dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2 := by
  obtain ⟨A⟩ := D.chart hp hs
  exact A.boundary

end
end PU2.QR3.G10NoPlane
