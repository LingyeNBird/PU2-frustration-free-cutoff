module

public import PU2.QutritRank3G10NoPlaneModelsLift

@[expose] public section


/-!
# The two independent secant parameters

The first cut is the chord iᵀ M(-) j. Applying the nonsquare rows
to j gives a two-dimensional boundary on the next letter. Its second
generator can be chosen using j alone. This is the change of
representatives from (47) to (48), expressed directly on ground spaces.
It avoids an inverse at the intersection of the chord with the binary
line.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Model

variable (M : Model h z)

def left (i : Bi) := i.1 • M.a + i.2 • M.b
def right (i : Bi) := i.1 • M.b + i.2 • M.c
def tail (i : Bi) := i.1 • M.p + i.2 • M.q

def chord (i j : Bi) := i.1 • M.left j + i.2 • M.right j

lemma chord_comm (i j : Bi) : M.chord i j = M.chord j i := by
  unfold chord left right
  module

/-- A column on which the row j vanishes for every binary first letter. -/
def Column (j : Bi) (w : V) : Prop :=
  ∃ r : ℂ, ev w M.e.x • M.left j + ev w M.e.y • M.right j +
    ev w z • M.tail j = r • z

def Clear (i : Bi) : Prop := LinearIndependent ℂ ![M.left i,M.right i,z]

lemma chord_frame {i j : Bi} (hi : i.1 ≠ 0) (hj : j.1 ≠ 0)
    (hd : i.1 * j.2 - i.2 * j.1 ≠ 0) :
    LinearIndependent ℂ ![M.chord i j,M.right i,M.right j] := by
  apply triple_of_cancel
  intro u v w he
  have hg : (u*i.1*j.1) • M.a +
      (u*(i.1*j.2+i.2*j.1)+v*i.1+w*j.1) • M.b +
      (u*i.2*j.2+v*i.2+w*j.2) • M.c = 0 := by
    unfold chord left right at he
    linear_combination (norm := module) he
  obtain ⟨ha,hb,hc⟩ := triple_cancel M.ind hg
  have hu := (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hj)).resolve_right hi
  subst u
  refine ⟨rfl,?_,?_⟩
  · apply (mul_eq_zero.mp (show v * (i.1 * j.2 - i.2 * j.1) = 0 from ?_)).resolve_right hd
    linear_combination j.2 * hb - j.1 * hc
  · apply (mul_eq_zero.mp (show w * (i.1 * j.2 - i.2 * j.1) = 0 from ?_)).resolve_right hd
    linear_combination i.1 * hc - i.2 * hb

lemma chord_cut {i j : Bi} {Ψ : GS h 5} (he : cut h 4 (M.chord i j) Ψ = 0) :
    i.1 • cut h 4 (M.left j) Ψ + i.2 • cut h 4 (M.right j) Ψ = 0 := by
  rwa [chord,cut_add,QSkew.cut_smul,QSkew.cut_smul] at he

lemma combination (j : Bi) (Ψ : GS h 5) :
    cut h 3 M.e.x (cut h 4 (M.left j) Ψ) + cut h 3 M.e.y (cut h 4 (M.right j) Ψ) +
      cut h 3 z (cut h 4 (M.tail j) Ψ) = 0 := by
  simp only [left,right,tail,cut_add,QSkew.cut_smul,map_add,map_smul]
  linear_combination (norm := module) j.1 • row_cut M.tab.fst Ψ + j.2 • row_cut M.tab.snd Ψ

variable {M : Model h z} {i j : Bi} {w : V} {Ψ : GS h 5}

lemma Column.relation (hc : M.Column j w) (Ψ : GS h 5) :
    ev w M.e.x • cut h 3 z (cut h 4 (M.left j) Ψ) +
    ev w M.e.y • cut h 3 z (cut h 4 (M.right j) Ψ) +
    ev w z • cut h 3 z (cut h 4 (M.tail j) Ψ) = 0 := by
  obtain ⟨r,hr⟩ := hc
  have he := congrArg (fun v => cut h 3 z (cut h 4 v Ψ)) hr
  simpa only [cut_add,QSkew.cut_smul,map_add,map_smul,M.square_cut Ψ,smul_zero] using he

lemma Column.on (hc : M.Column j w) (he : cut h 4 (M.chord i j) Ψ = 0) :
    M.On i w (cut h 4 (M.right j) Ψ) := by
  have hx := congrArg (cut h 3 M.e.x) (M.chord_cut he)
  have hz := congrArg (cut h 3 z) (M.chord_cut he)
  simp only [map_add,map_smul,map_zero] at hx hz
  unfold On
  linear_combination (norm := module) (i.1 * ev w z) • M.combination j Ψ -
    i.1 • hc.relation Ψ - ev w z • hx + ev w M.e.x • hz

/-- All second contractions on z give the same tensor up to scale on
the chord. We use this in both directions. -/
lemma share (hc : M.Clear j) (hi : i.1 ≠ 0) (he : cut h 4 (M.chord i j) Ψ = 0)
    (v : V) : ∃ r : ℂ, cut h 3 z (cut h 4 v Ψ) =
        r • cut h 3 z (cut h 4 (M.right j) Ψ) := by
  obtain ⟨u,b,c,hv⟩ := (Frame.mk _ _ _ hc).expansion v
  change v = u • M.left j + b • M.right j + c • z at hv
  have hz := congrArg (cut h 3 z) (M.chord_cut he)
  simp only [map_add,map_smul,map_zero] at hz
  refine ⟨b - u * i.2 / i.1,?_⟩
  rw [hv,cut_add,cut_add,QSkew.cut_smul,QSkew.cut_smul,QSkew.cut_smul]
  simp only [map_add,map_smul,M.square_cut Ψ,smul_zero,add_zero]
  apply smul_right_injective _ hi
  dsimp only
  rw [smul_smul,mul_sub,mul_div_cancel₀ _ hi]
  linear_combination (norm := module) u • hz

def projection (M : Model h z) (i j : Bi) : D h 5 (M.chord i j) →ₗ[ℂ] D h 3 z :=
  ((cut h 3 z).comp ((cut h 4 (M.right j)).comp (D h 5 (M.chord i j)).subtype)).codRestrict
    _ (fun Ψ => LinearMap.mem_ker.mpr (M.square_cut (cut h 4 (M.right j) Ψ.val)))

lemma projection_apply (Ψ : D h 5 (M.chord i j)) :
    (M.projection i j Ψ).val = cut h 3 z (cut h 4 (M.right j) Ψ.val) := rfl

structure Good (M : Model h z) (i : Bi) (w : V) : Prop where
  reg : M.Regular i
  ind : M.Clear i
  col : M.Column i w
  nz : ev w z ≠ 0

variable {v : V}

lemma projection_injective (hi : M.Good i v) (hj : M.Good j w)
    (hd : i.1 * j.2 - i.2 * j.1 ≠ 0) : Function.Injective (M.projection i j) := by
  rw [injective_iff_map_eq_zero]
  intro Ψ he
  have hc : cut h 4 (M.chord i j) Ψ.val = 0 := LinearMap.mem_ker.mp Ψ.property
  have hc' : cut h 4 (M.chord j i) Ψ.val = 0 := by rwa [M.chord_comm]
  have hz : cut h 3 z (cut h 4 (M.right j) Ψ.val) = 0 := congrArg Subtype.val he
  obtain ⟨r,hr⟩ := share hj.ind hi.reg.1 hc (M.right i)
  rw [hz,smul_zero] at hr
  exact Subtype.ext (cut_frame (Frame.mk _ _ _ (M.chord_frame hi.reg.1 hj.reg.1 hd)) hc
    ((hi.col.on hc').inj hj.reg hi.nz hr) ((hj.col.on hc).inj hi.reg hj.nz hz))

def rows (M : Model h z) (i j : Bi) (v w : V) : D h 3 z →ₗ[ℂ] Bi × Bi :=
  ((M.test (M.bin i) w).prod (M.test (M.bin j) v)).comp (D h 3 z).subtype

set_option maxHeartbeats 800000 in
lemma projection_le (hi : M.Good i v) (hj : M.Good j w) :
    LinearMap.range (M.projection i j) ≤ LinearMap.ker (M.rows i j v w) := by
  rintro _ ⟨Ψ,rfl⟩
  have hc : cut h 4 (M.chord i j) Ψ.val = 0 := LinearMap.mem_ker.mp Ψ.property
  have hc' : cut h 4 (M.chord j i) Ψ.val = 0 := by rwa [M.chord_comm]
  rw [LinearMap.mem_ker,rows,LinearMap.comp_apply,LinearMap.prod_apply,Submodule.subtype_apply,
    projection_apply]
  change (M.test (M.bin i) w (cut h 3 z (cut h 4 (M.right j) Ψ.val)),
    M.test (M.bin j) v (cut h 3 z (cut h 4 (M.right j) Ψ.val))) = (0,0)
  rw [(hj.col.on hc).test hi.reg.1]
  obtain ⟨r,hr⟩ := share hi.ind hj.reg.1 hc' (M.right j)
  rw [hr,map_smul,(hi.col.on hc').test hj.reg.1,smul_zero]

lemma four_rows {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (f : S →ₗ[ℂ] Bi × Bi)
    (hs : Function.Surjective f) (he : Module.finrank ℂ S = 6) :
    Module.finrank ℂ (LinearMap.ker f) ≤ 2 := by
  have h₀ := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,he] at h₀
  simp only [Bi,Module.finrank_prod,Module.finrank_self] at h₀
  omega

set_option maxHeartbeats 800000 in
theorem bound (hi : M.Good i v) (hj : M.Good j w) (hd : i.1 * j.2 - i.2 * j.1 ≠ 0)
    (hr : Function.Surjective (M.rows i j v w)) : dim h 5 ≤ 2 := by
  have he := four_rows (E := GS h 3) (D h 3 z) (M.rows i j v w) hr M.tab.sq.D3
  have hh := Submodule.finrank_mono (projection_le hi hj)
  rw [LinearMap.finrank_range_of_inj (projection_injective hi hj hd)] at hh
  exact (dim_le h 5 (M.chord i j)).trans (hh.trans he)


open Filter

section Curves

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

lemma paired {u : ℂ → E} {v : ℂ → F} (hu : Curve u) (hv : Curve v) :
    Curve fun t => (u t,v t) := by
  convert (hu.map (LinearMap.inl ℂ E F)).add (hv.map (LinearMap.inr ℂ E F)) using 1
  funext t
  simp

lemma fst_curve {u : ℂ → E × F} (hu : Curve u) : Curve fun t => (u t).1 :=
  hu.map (LinearMap.fst ℂ E F)

lemma snd_curve {u : ℂ → E × F} (hu : Curve u) : Curve fun t => (u t).2 :=
  hu.map (LinearMap.snd ℂ E F)

lemma fst_param {u : ℂ → Bi} (hu : Curve u) : Scalar fun t => (u t).1 :=
  hu (LinearMap.fst ℂ ℂ ℂ)

lemma snd_param {u : ℂ → Bi} (hu : Curve u) : Scalar fun t => (u t).2 :=
  hu (LinearMap.snd ℂ ℂ ℂ)

lemma stable_nonvanishing {f : E → ℂ}
    (hf : ∀ {x : ℂ → E}, Curve x → Scalar fun t => f (x t)) :
    Stable fun i => f i ≠ 0 := fun _ hx _ he => (hf hx).generic_ne he

lemma stable_intersect {P Q : E → Prop} (hp : Stable P ∧ ∃ i, P i)
    (hq : Stable Q ∧ ∃ i, Q i) : Stable (fun i => P i ∧ Q i) ∧ ∃ i, P i ∧ Q i :=
  ⟨hp.1.and hq.1,hp.1.simultaneous hq.1 hp.2 hq.2⟩

end Curves

variable (M : Model h z)

lemma ev_curve {u : ℂ → V} (hu : Curve u) (r : V) : Scalar fun t => ev (u t) r := by
  simp_rw [ev_comm _ r]
  exact hu (ev r)

lemma det_curve {u : ℂ → V} (hu : Curve u) : Scalar fun t => M.det (u t) :=
  ((ev_curve hu M.a).mul (ev_curve hu M.c)).sub ((ev_curve hu M.b).pow 2)

lemma bin_curve {u : ℂ → Bi} (hu : Curve u) : Curve fun t => M.bin (u t) :=
  ((Curve.smul (fst_param hu) (Curve.const M.e.b)).add
    (Curve.smul (snd_param hu) (Curve.const M.e.a))).add (Curve.const _)

lemma next_curve {u : ℂ → V} (hu : Curve u) : Curve fun t => M.next (u t) :=
  ((Curve.smul (((ev_curve hu M.b).mul (ev_curve hu M.q)).sub
      ((ev_curve hu M.c).mul (ev_curve hu M.p))) (Curve.const M.e.b)).add
    (Curve.smul (((ev_curve hu M.b).mul (ev_curve hu M.p)).sub
      ((ev_curve hu M.a).mul (ev_curve hu M.q))) (Curve.const M.e.a))).add
    (Curve.smul (M.det_curve hu) (Curve.const M.e.d))

lemma adj_curve {E : Type} [AddCommGroup E] [Module ℂ E] {u : ℂ → V}
    {p : ℂ → E × E} (hu : Curve u) (hp : Curve p) : Curve fun t => M.adj (u t) (p t) := by
  simp_rw [M.adj_apply]
  exact paired ((Curve.smul (ev_curve hu M.c) (fst_curve hp)).sub
    (Curve.smul (ev_curve hu M.b) (snd_curve hp)))
    ((Curve.smul (ev_curve hu M.a) (snd_curve hp)).sub
    (Curve.smul (ev_curve hu M.b) (fst_curve hp)))

lemma act_curve {u : ℂ → V} (hu : Curve u) (Z : GS h 3) : Curve fun t => M.act 2 (u t) Z := by
  simp_rw [M.act_expand (u _)]
  exact ((Curve.smul (ev_curve hu M.e.x) (Curve.const _)).add
    (Curve.smul (ev_curve hu M.e.y) (Curve.const _))).add
    (Curve.smul (ev_curve hu z) (Curve.const _))

lemma test_curve {u w : ℂ → V} (hu : Curve u) (hw : Curve w) (Z : GS h 3) :
    Curve fun t => M.test (u t) (w t) Z :=
  ((M.adj_curve (M.next_curve hu)
    ((M.adj_curve hu (M.act_curve hw Z)).map (M.send 1))).map (M.send 0)).map
    ((scalar h).prodMap (scalar h))

/-- A singular binary evaluation gives a binary successor, including
when the first column of the matrix vanishes. -/
lemma singular {u : V} (hd : M.det u = 0) :
    ∃ v : V, v ≠ 0 ∧ ev z v = 0 ∧ tensorVecQ u v ∈ opKerQ h := by
  unfold det at hd
  by_cases ha : ev u M.a = 0
  · have hb : ev u M.b = 0 := by
      rw [ha,zero_mul,zero_sub,neg_eq_zero] at hd
      exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hd
    refine ⟨M.e.b,M.e.nb,M.e.zb,?_⟩
    rw [M.edge,M.e.bx,M.e.by0,M.e.bz,ha,hb]
    simp
  refine ⟨M.bin (-ev u M.b,ev u M.a),M.e.point_ne (Or.inr (Or.inl ha)),
    (ev_comm _ _).trans (M.bin_z _),?_⟩
  rw [M.edge,bin_x,bin_y,bin_z]
  exact ⟨mul_zero _,by dsimp; ring,by dsimp; linear_combination hd⟩

lemma regular_points :
    ∃ i, M.det (M.bin i) ≠ 0 ∧ M.det (M.next (M.bin i)) ≠ 0 := by
  obtain ⟨u,L⟩ := M.tab.sq.base.last_source
  have hz := M.tab.sq.last_binary L
  have hu : M.det u ≠ 0 := by
    intro he
    obtain ⟨v,hv,hz',hv'⟩ := M.singular he
    exact hv (M.tab.sq.last_free L _ hz' hv')
  have hv : M.next u ≠ 0 := fun he => hu (by rw [← M.next_z,he,ev_comm,map_zero])
  have hw : M.det (M.next u) ≠ 0 := by
    intro he
    obtain ⟨v,hv',_,hh⟩ := M.singular he
    exact L.terminal _ hv (M.edge_next ((ev_comm _ _).trans hz)) ⟨v,hv',hh⟩
  let i : Bi := (ev u M.e.x,ev u M.e.y)
  have he : M.bin i = u := by
    apply QSkew.frame_eq M.e.forms
    · exact (ev_comm _ _).trans ((M.bin_x i).trans (ev_comm _ _))
    · exact (ev_comm _ _).trans ((M.bin_y i).trans (ev_comm _ _))
    · exact (ev_comm _ _).trans ((M.bin_z i).trans hz.symm)
  exact ⟨i,he.symm ▸ hu,by rw [he]; exact hw⟩

lemma regular_open : Stable M.Regular ∧ ∃ i, M.Regular i := by
  have ha : Stable fun i : Bi => i.1 ≠ 0 := Stable.ne (LinearMap.fst ℂ ℂ ℂ)
  have hb : Stable fun i => M.det (M.bin i) ≠ 0 :=
    stable_nonvanishing (fun h => M.det_curve (M.bin_curve h))
  have hc : Stable fun i => M.det (M.next (M.bin i)) ≠ 0 :=
    stable_nonvanishing (fun h => M.det_curve (M.next_curve (M.bin_curve h)))
  exact stable_intersect ⟨ha,(1,0),one_ne_zero⟩ ⟨hb.and hc,M.regular_points⟩

/-- The homogeneous quadratic specifying the binary boundary in
the predecessor parametrization. -/
def planeForm (a b c : ℂ) (i : Bi) := a * i.2 ^ 2 - b * i.1 * i.2 + c * i.1 ^ 2

lemma clear_of_form {a b c : ℂ} (hz : z = a • M.a + b • M.b + c • M.c)
    (hi : i.1 ≠ 0) (hf : planeForm a b c i ≠ 0) : M.Clear i := by
  apply triple_of_cancel
  intro x y t he
  have ht : (x*i.1+t*a) • M.a + (x*i.2+y*i.1+t*b) • M.b + (y*i.2+t*c) • M.c = 0 := by
    unfold left right at he
    linear_combination (norm := module) he - t • hz
  obtain ⟨h₁,h₂,h₃⟩ := triple_cancel M.ind ht
  have ht' : t = 0 := by
    apply (mul_eq_zero.mp (show t * planeForm a b c i = 0 from ?_)).resolve_right hf
    unfold planeForm
    linear_combination i.2^2 * h₁ - i.1*i.2 * h₂ + i.1^2 * h₃
  subst t
  simp only [zero_mul,add_zero] at h₁ h₂
  have hx := (mul_eq_zero.mp h₁).resolve_right hi
  rw [hx,zero_mul,zero_add] at h₂
  exact ⟨hx,(mul_eq_zero.mp h₂).resolve_right hi,rfl⟩

lemma clear_open : ∃ P : Bi → Prop, (Stable P ∧ ∃ i, P i) ∧ ∀ i, P i → M.Clear i := by
  obtain ⟨a,b,c,hz⟩ := M.frame.expansion z
  change z = a • M.a + b • M.b + c • M.c at hz
  have hf : Stable fun i => planeForm a b c i ≠ 0 := by
    apply stable_nonvanishing
    intro x hx
    exact (((Scalar.const a).mul ((snd_param hx).pow 2)).sub
      (((Scalar.const b).mul (fst_param hx)).mul (snd_param hx))).add
      ((Scalar.const c).mul ((fst_param hx).pow 2))
  have hn : ∃ i, planeForm a b c i ≠ 0 := by
    by_contra! he
    have ha := he (0,1)
    have hb := he (1,1)
    have hc := he (1,0)
    simp only [planeForm,one_pow,zero_pow (by decide : 2 ≠ 0),mul_one,mul_zero,
      sub_zero,add_zero,zero_add] at ha hb hc
    have hb' : b = 0 := by linear_combination ha + hc - hb
    exact M.tab.sq.nz (by simpa [ha,hb',hc] using hz)
  refine ⟨fun i => i.1 ≠ 0 ∧ planeForm a b c i ≠ 0,
    stable_intersect ⟨Stable.ne (LinearMap.fst ℂ ℂ ℂ),(1,0),one_ne_zero⟩ ⟨hf,hn⟩,
    fun _ hi => M.clear_of_form hz hi.1 hi.2⟩

/-- Polynomial choice of the second generator of the chord boundary. -/
structure Columns (M : Model h z) where
  w : Bi → V
  col : ∀ j, M.Column j (w j)
  poly : ∀ {x : ℂ → Bi}, Curve x → Curve fun t => w (x t)
  nz : ∃ j, ev (w j) z ≠ 0

namespace Columns
variable {M : Model h z} (C : M.Columns)

abbrev pair (i j : Bi) : D h 3 z →ₗ[ℂ] Bi × Bi := M.rows i j (C.w i) (C.w j)

lemma pair_apply (i j : Bi) (Z : D h 3 z) : C.pair i j Z =
    (M.test (M.bin i) (C.w j) Z.val, M.test (M.bin j) (C.w i) Z.val) := by
  rw [pair,rows,LinearMap.comp_apply,LinearMap.prod_apply,Submodule.subtype_apply]
  rfl

lemma good_points : ∃ P : Bi → Prop, (Stable P ∧ ∃ i, P i) ∧ ∀ i, P i → M.Good i (C.w i) := by
  obtain ⟨P,hP,hc⟩ := M.clear_open
  have ht : Stable fun j => ev (C.w j) z ≠ 0 :=
    stable_nonvanishing (fun hx => ev_curve (C.poly hx) z)
  exact ⟨_,stable_intersect M.regular_open (stable_intersect hP ⟨ht,C.nz⟩),
    fun i hi => ⟨hi.1,hc i hi.2.1,C.col i,hi.2.2⟩⟩

lemma stable_subspace {E : Type} [AddCommGroup E] [Module ℂ E] (S : Submodule ℂ E)
    (f : Bi × Bi → S →ₗ[ℂ] Bi × Bi)
    (hf : ∀ {x : ℂ → Bi × Bi}, Curve x → Family fun t => f (x t)) :
    Stable fun v => Function.Surjective (f v) := Stable.surj hf

lemma family {x : ℂ → Bi × Bi} (hx : Curve x) (Z : D h 3 z) :
    Curve fun t => C.pair (x t).1 (x t).2 Z := by
  simp_rw [pair_apply]
  exact paired (M.test_curve (M.bin_curve (fst_curve hx)) (C.poly (snd_curve hx)) Z.val)
    (M.test_curve (M.bin_curve (snd_curve hx)) (C.poly (fst_curve hx)) Z.val)

lemma choose_pair {P : Bi → Prop} (hs : Stable P) (k : Bi) (hk : P k)
    (Q : Bi × Bi → Prop) (hq : Stable Q) (hn : ∃ p, Q p) :
    ∃ i j : Bi, P i ∧ P j ∧ i.1 * j.2 - i.2 * j.1 ≠ 0 ∧ Q (i,j) := by
  have ha : Stable (fun p : Bi × Bi => P p.1 ∧ P p.2) :=
    (hs.pull (f := Prod.fst) fst_curve).and (hs.pull (f := Prod.snd) snd_curve)
  have hd : Stable fun p : Bi × Bi => p.1.1 * p.2.2 - p.1.2 * p.2.1 ≠ 0 := by
    apply stable_nonvanishing
    intro x hx
    exact ((fst_param (fst_curve hx)).mul (snd_param (snd_curve hx))).sub
      ((snd_param (fst_curve hx)).mul (fst_param (snd_curve hx)))
  have he := stable_intersect ⟨ha,(k,k),hk,hk⟩ ⟨hd,((1,0),(0,1)),by norm_num⟩
  obtain ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hd'⟩,ht⟩ := he.1.simultaneous hq he.2 hn
  exact ⟨u,v,hu,hv,hd',ht⟩

lemma use_pair {E : Type} [AddCommGroup E] [Module ℂ E] (S : Submodule ℂ E)
    (f : Bi → Bi → S →ₗ[ℂ] Bi × Bi)
    (hf : ∀ {x : ℂ → Bi × Bi}, Curve x → ∀ Z : S, Curve fun t => f (x t).1 (x t).2 Z)
    {P : Bi → Prop} (hs : Stable P) (k : Bi) (hk : P k) (i j : Bi)
    (hr : Function.Surjective (f i j)) :
    ∃ u v : Bi, P u ∧ P v ∧ u.1 * v.2 - u.2 * v.1 ≠ 0 ∧ Function.Surjective (f u v) :=
  choose_pair hs k hk _ (stable_subspace S (fun p => f p.1 p.2) (fun hx Z => hf hx Z)) ⟨(i,j),hr⟩

/-- A rank witness at *any* specialization gives the fifth boundary bound. -/
theorem specialize (i j : Bi) (hr : Function.Surjective (C.pair i j)) : dim h 5 ≤ 2 := by
  obtain ⟨P,⟨hs,k,hk⟩,hc⟩ := C.good_points
  obtain ⟨u,v,hu,hv,hd,ht⟩ :=
    use_pair (E := GS h 3) (D h 3 z) C.pair C.family hs k hk i j hr
  exact bound (hc u hu) (hc v hv) hd ht

end Columns
end Model

end
end PU2.QR3.G10NoPlane
