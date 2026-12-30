module

public import PU2.QutritRank3G10NoPlaneModelsRank

@[expose] public section


/-!
# Specializing a pencil after dividing a vanishing row

Polynomial families admit exact divided differences. At a point
where one whole row vanishes, we can divide that row by the parameter
and specialize again. We state this for arbitrary inputs, so both
binary modes and products with prescribed middle contraction can be
used in the same rank test.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

open Filter

section Curves

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]

lemma poly_neg {f : ℂ → ℂ} (h : Scalar f) : Scalar fun t => -f t := by
  simpa only [neg_one_mul] using (Scalar.const (-1)).mul h

lemma poly_div {f : ℂ → ℂ} (h : Scalar f) (v : ℂ) : Scalar fun t => f t / v := by
  simp_rw [div_eq_mul_inv]
  exact h.mul (Scalar.const _)

lemma curve_neg {f : ℂ → E} (h : Curve f) : Curve fun t => -f t := by
  simp only [Curve,map_neg]
  exact fun g => poly_neg (h g)

lemma curve_two {f g : ℂ → ℂ} (hf : Scalar f) (hg : Scalar g) :
    Curve fun t => (f t,g t) :=
  Model.paired (Curve.of_fun hf) (Curve.of_fun hg)

/-- The coefficient of the first power, with the entire remainder
retained as a polynomial curve. -/
def Jet (f : ℂ → E) (a b : E) : Prop :=
  ∃ g : ℂ → E, Curve g ∧ g 0 = b ∧ ∀ t, f t = a + t • g t

namespace Jet
variable {f g : ℂ → E} {a b c d : E}

lemma const (x : E) : Jet (fun _ => x) x 0 :=
  ⟨fun _ => 0,Curve.const _,rfl,fun _ => by rw [smul_zero,add_zero]⟩

lemma param : Jet (fun t : ℂ => t) 0 1 :=
  ⟨fun _ => 1,Curve.const _,rfl,fun t => by simp⟩

lemma value (h : Jet f a b) : f 0 = a := by
  obtain ⟨_,_,_,he⟩ := h
  rw [he,zero_smul,add_zero]

lemma curve (h : Jet f a b) : Curve f := by
  obtain ⟨g,hg,_,he⟩ := h
  rw [funext he]
  exact (Curve.const a).add (Curve.smul Scalar.param hg)

lemma of_scalar {u : ℂ → ℂ} {i j : ℂ} (h : Jet u i j) : Scalar u :=
  h.curve (LinearMap.id : ℂ →ₗ[ℂ] ℂ)

lemma add (hf : Jet f a b) (hg : Jet g c d) : Jet (fun t => f t + g t) (a+c) (b+d) := by
  obtain ⟨F,hF,rfl,hf⟩ := hf
  obtain ⟨G,hG,rfl,hg⟩ := hg
  exact ⟨_,hF.add hG,rfl,fun t => by dsimp only; rw [hf,hg]; module⟩

lemma sub (hf : Jet f a b) (hg : Jet g c d) : Jet (fun t => f t - g t) (a-c) (b-d) := by
  obtain ⟨F,hF,rfl,hf⟩ := hf
  obtain ⟨G,hG,rfl,hg⟩ := hg
  exact ⟨_,hF.sub hG,rfl,fun t => by dsimp only; rw [hf,hg]; module⟩

lemma neg (hf : Jet f a b) : Jet (fun t => -f t) (-a) (-b) := by
  simpa only [zero_sub] using (const (0 : E)).sub hf

lemma scale {u : ℂ → ℂ} {x y : ℂ} (hu : Jet u x y) (hf : Jet f a b) :
    Jet (fun t => u t • f t) (x • a) (y • a + x • b) := by
  have h := hf.curve
  have h₀ := hf.value
  obtain ⟨U,hU,rfl,hu⟩ := hu
  obtain ⟨F,hF,rfl,hf⟩ := hf
  refine ⟨fun t => U t • f t + x • F t,
    (Curve.smul (hU (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) h).add
      (Curve.smul (Scalar.const x) hF),by dsimp only; rw [h₀],?_⟩
  intro t
  dsimp only
  rw [hu,hf,smul_eq_mul]
  module

lemma mul {u v : ℂ → ℂ} {i j k l : ℂ} (hu : Jet u i j) (hv : Jet v k l) :
    Jet (fun t => u t * v t) (i*k) (j*k+i*l) := hu.scale hv

lemma sq {u : ℂ → ℂ} {i j : ℂ} (hu : Jet u i j) :
    Jet (fun t => u t ^ 2) (i^2) (2*i*j) := by
  simp_rw [pow_two,show 2*i*j = j*i+i*j by ring]
  exact hu.mul hu

lemma map (hf : Jet f a b) (L : E →ₗ[ℂ] F) : Jet (fun t => L (f t)) (L a) (L b) := by
  obtain ⟨G,hG,rfl,hf⟩ := hf
  exact ⟨_,hG.map L,rfl,fun t => by dsimp only; rw [hf,map_add,map_smul]⟩

lemma pair {v : ℂ → F} {e k : F} (hf : Jet f a b) (hv : Jet v e k) :
    Jet (fun t => (f t,v t)) (a,e) (b,k) := by
  obtain ⟨G,hG,rfl,hf⟩ := hf
  obtain ⟨H,hH,rfl,hv⟩ := hv
  exact ⟨_,Model.paired hG hH,rfl,fun t => by dsimp only; rw [hf,hv]; rfl⟩

lemma congr {a' b' : E} (hf : Jet f a b) (he : ∀ t, f t = g t)
    (ha : a = a') (hb : b = b') : Jet g a' b' := by
  rwa [← funext he,← ha,← hb]

lemma affine (x y : E) : Jet (fun t : ℂ => x + t • y) x y :=
  ⟨fun _ => y,Curve.const _,rfl,fun _ => rfl⟩

lemma quad (x y z : E) :
    Jet (fun t : ℂ => x + t • y + t^2 • z) x y := by
  refine ⟨_,(Curve.const y).add (Curve.smul Scalar.param (Curve.const z)),?_,?_⟩
  · rw [zero_smul,add_zero]
  intro t
  dsimp only
  module

lemma vanish [FiniteDimensional ℂ E] (hf : Jet f 0 b) (hh : ∀ᶠ t in cofinite, f t = 0) : b = 0 := by
  obtain ⟨g,hg,rfl,he⟩ := hf
  by_contra hn
  obtain ⟨t,ht,h₁,h₂⟩ := (hh.and ((Scalar.param.generic_ne (u := 1) one_ne_zero).and
    (Stable.nonzero (E := E) hg 0 hn))).exists
  rw [he,zero_add] at ht
  exact (smul_ne_zero h₁ h₂) ht

lemma cubic (x y z w : E) :
    Jet (fun t : ℂ => x + t • y + t^2 • z + t^3 • w) x y := by
  refine ⟨_,((Curve.const y).add (Curve.smul Scalar.param (Curve.const z))).add
    (Curve.smul (Scalar.param.pow 2) (Curve.const w)),?_,?_⟩
  · rw [zero_smul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero]
  intro t
  dsimp only
  module

lemma poly_one {x y z w : E} {f : ℂ → E}
    (hf : ∀ t, f t = x + t • y + t^2 • z + t^3 • w) : Jet f x y :=
  (cubic x y z w).congr (fun t => (hf t).symm) rfl rfl

lemma dot_const {f : ℂ → Bi} {a b : Bi} (hf : Jet f a b) (p : Bi) :
    Jet (fun t => dot p (f t)) (dot p a) (dot p b) := by
  let L : Bi →ₗ[ℂ] ℂ := p.1 • LinearMap.fst ℂ ℂ ℂ + p.2 • LinearMap.snd ℂ ℂ ℂ
  exact hf.map L

end Jet
end Curves


section Rows
variable {X : Type} {f g : X → Bi}

lemma Dep.scale_right {a : ℂ} (ha : a ≠ 0) (H : Dep f (fun t => a • g t)) : Dep f g :=
  (H.flip.scale_left ha).flip

lemma Dep.untwist (H : Dep f g) (q : X → ℂ) (s : ℂ) {a : ℂ} (ha : a ≠ 0)
    (he : ∀ x, (f x).1 + s*(f x).2 = a*q x) :
    Dep (fun x => (q x,(f x).2)) g := by
  obtain ⟨p,r,h,h'⟩ := H
  refine ⟨(a*p.1,p.2-s*p.1),r,h.imp ?_ id,fun x => ?_⟩
  · intro hn hh
    have hp := (mul_eq_zero.mp (show a*p.1 = 0 from congrArg Prod.fst hh)).resolve_left ha
    have hq : p.2-s*p.1 = 0 := congrArg Prod.snd hh
    rw [hp,mul_zero,sub_zero] at hq
    exact hn (Prod.ext hp hq)
  · specialize h' x
    simp only [dot] at h' ⊢
    linear_combination h' - p.1 * he x

/-- Differentiation of the inactive row at a rank-one specialization. -/
lemma first_derivative {F G : ℂ → X → Bi} {f₀ f₁ : X → Bi} (s : ℂ)
    (hf : ∀ x, Jet (fun t => F t x) (f₀ x) (f₁ x))
    (hg : ∀ x, Curve (fun t => G t x)) (hd : ∀ᶠ t in cofinite, Dep (F t) (G t))
    (hz : ∀ x, (f₀ x).1 + s*(f₀ x).2 = 0) :
    Dep (fun x => ((f₁ x).1+s*(f₁ x).2,(f₀ x).2)) (G 0) := by
  have hh (x : X) : ∃ q : ℂ → ℂ, Scalar q ∧ q 0 = (f₁ x).1+s*(f₁ x).2 ∧
      ∀ t, (F t x).1 + s*(F t x).2 = t*q t := by
    obtain ⟨p,hp,h₁,h₂⟩ := hf x
    refine ⟨fun t => (p t).1+s*(p t).2,(Model.fst_param hp).add
      ((Scalar.const s).mul (Model.snd_param hp)),by dsimp only; rw [h₁],?_⟩
    intro t
    dsimp only at h₂ ⊢
    rw [h₂]
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination hz x
  choose q hq he ht using hh
  have hn : ∀ᶠ t in cofinite, Dep (fun x => (q x t,(F t x).2)) (G t) := by
    filter_upwards [hd,Scalar.param.generic_ne (u := 1) one_ne_zero] with t h h'
    exact h.untwist _ s h' (fun x => ht x t)
  have hi := specialize_dep (F := fun t x => (q x t,(F t x).2)) (G := G)
    (fun x => curve_two (hq x) (Model.snd_param (hf x).curve)) hg hn 0
  exact hi.transfer (fun x => by rw [he,(hf x).value]) (fun _ => rfl)

lemma Dep.row_zero (H : Dep f g)
    (h₂ : ∀ p q, (∀ x, p*(f x).2 + dot q (g x) = 0) → p = 0 ∧ q = 0)
    (u : X) (hu : (f u).2 = 0) (hv : g u = 0) : (f u).1 = 0 := by
  obtain ⟨p,q,h,h'⟩ := H
  have hp : p.1 ≠ 0 := by
    intro he
    have hn := h₂ p.2 q (fun x => by simpa only [dot,he,zero_mul,zero_add] using h' x)
    exact (h.resolve_right (not_not.mpr hn.2)) (Prod.ext he hn.1)
  have hh := h' u
  rw [hv,dot_zero,add_zero,dot,hu,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hp

lemma Dep.last_combination (H : Dep f g)
    (hf : ∀ p, (∀ x, dot p (f x) = 0) → p = 0)
    {a : X} (ha : f a = 0) (hb : g a ≠ 0)
    {p : Bi} (hp : dot p (g a) = 0) {x : X} (hx : f x = 0) :
    dot p (g x) = 0 := by
  obtain ⟨v,w,h,he⟩ := H
  have hw : w ≠ 0 := by
    intro hh
    apply h.resolve_right (not_not.mpr hh)
    exact hf v (fun y => by simpa only [hh,zero_dot,add_zero] using he y)
  have hv : dot w (g a) = 0 := by simpa only [ha,dot_zero,zero_add] using he a
  obtain ⟨k,rfl⟩ := parallel hw (same_kernel hb hv hp)
  have hz : dot w (g x) = 0 := by simpa only [hx,dot_zero,zero_add] using he x
  rw [smul_dot,hz,mul_zero]

lemma Dep.contains (H : Dep f g)
    (hf : ∀ p, (∀ x, dot p (f x) = 0) → p = 0)
    {a : X} (ha : f a = 0) (hb : g a ≠ 0) {p : Bi} (hp : dot p (g a) = 0) :
    ∃ q, ∀ x, dot p (g x) = dot q (f x) := by
  obtain ⟨v,w,h,he⟩ := H
  have hw : w ≠ 0 := by
    intro hh
    apply h.resolve_right (not_not.mpr hh)
    exact hf v (fun y => by simpa only [hh,zero_dot,add_zero] using he y)
  have hv : dot w (g a) = 0 := by simpa only [ha,dot_zero,zero_add] using he a
  obtain ⟨k,rfl⟩ := parallel hw (same_kernel hb hv hp)
  refine ⟨(-k) • v,fun x => ?_⟩
  rw [smul_dot,smul_dot]
  linear_combination k * he x

end Rows

lemma wedge_left_add (x y z : Bi) : wedge (x+y) z = wedge x z + wedge y z := by
  simp only [wedge,Prod.fst_add,Prod.snd_add]
  ring

lemma wedge_right_add (x y z : Bi) : wedge x (y+z) = wedge x y + wedge x z := by
  simp only [wedge,Prod.fst_add,Prod.snd_add]
  ring

lemma wedge_zero_left (x : Bi) : wedge 0 x = 0 := by simp [wedge]
lemma wedge_zero_right (x : Bi) : wedge x 0 = 0 := by simp [wedge]
lemma wedge_self (x : Bi) : wedge x x = 0 := by unfold wedge; ring

lemma Jet.fst {f : ℂ → Bi} {a b : Bi} (hf : Jet f a b) :
    Jet (fun t => (f t).1) a.1 b.1 := hf.map (LinearMap.fst ℂ ℂ ℂ)

lemma Jet.snd {f : ℂ → Bi} {a b : Bi} (hf : Jet f a b) :
    Jet (fun t => (f t).2) a.2 b.2 := hf.map (LinearMap.snd ℂ ℂ ℂ)

lemma Jet.area {f g : ℂ → Bi} {a b c d : Bi} (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => wedge (f t) (g t)) (wedge a c) (wedge b c + wedge a d) := by
  refine ((hf.fst.mul hg.snd).sub (hf.snd.mul hg.fst)).congr (fun _ => rfl) rfl ?_
  unfold wedge
  ring

lemma Jet.contact {f g : ℂ → Bi} {a b c d : Bi} (hf : Jet f a b) (hg : Jet g c d)
    (h : ∀ᶠ t in cofinite, wedge (f t) (g t) = 0) :
    wedge a c = 0 ∧ wedge b c + wedge a d = 0 := by
  have hs := hf.area hg
  have he := hs.value.symm.trans (hs.of_scalar.zero_of_generic h 0)
  exact ⟨he,(he ▸ hs : Jet (fun t => wedge (f t) (g t)) 0 _).vanish h⟩

lemma bi_curve_zero {f : ℂ → Bi} (hf : Curve f) (hh : ∀ᶠ t in cofinite, f t = 0)
    (t : ℂ) : f t = 0 :=
  Prod.ext ((Model.fst_param hf).zero_of_generic (hh.mono fun _ h => congrArg Prod.fst h) t)
    ((Model.snd_param hf).zero_of_generic (hh.mono fun _ h => congrArg Prod.snd h) t)

lemma linear_pair {a b c d : Bi} (hh : ∀ t : ℂ, a + t • b = c + t • d) :
    a = c ∧ b = d := by
  have h₀ := hh 0
  rw [zero_smul,zero_smul,add_zero,add_zero] at h₀
  have h₁ := hh 1
  rw [one_smul,one_smul,h₀] at h₁
  exact ⟨h₀,add_left_cancel h₁⟩

lemma independent_pair {u v : Bi} (hd : wedge u v ≠ 0) {x y : ℂ} (he : x • u + y • v = 0) :
    x = 0 ∧ y = 0 := by
  have h₁ := congrArg (fun t => wedge t v) he
  have h₂ := congrArg (wedge u) he
  simp only [wedge_left_add,wedge_right_add,wedge_smul_left,wedge_smul_right,wedge_self,
    mul_zero,zero_add,add_zero,wedge_zero_left,wedge_zero_right] at h₁ h₂
  exact ⟨(mul_eq_zero.mp h₁).resolve_right hd,(mul_eq_zero.mp h₂).resolve_right hd⟩

/-- A nonzero polynomial in a pair of homogeneous parameters may be
tested along any affine line joining a given point to a witness. -/
lemma specialize_zero {E : Type} [AddCommGroup E] [Module ℂ E] {f g : E → ℂ}
    (hf : ∀ {x : ℂ → E}, Curve x → Scalar fun t => f (x t))
    (hg : ∀ {x : ℂ → E}, Curve x → Scalar fun t => g (x t))
    (hn : ∃ u, f u ≠ 0) (hh : ∀ v, f v ≠ 0 → g v = 0) (x : E) :
    g x = 0 := by
  obtain ⟨u,hu⟩ := hn
  have hc := Curve.line x u
  have he := (hf hc).generic_ne (u := 1) (by simpa using hu)
  simpa using (hg hc).zero_of_generic (he.mono fun _ ht => hh _ ht) 0

lemma nonzero_param : ∀ᶠ t : ℂ in cofinite, t ≠ 0 :=
  Scalar.param.generic_ne (u := 1) one_ne_zero

lemma zero_of_product {f g : ℂ → ℂ} (hf : Scalar f) (hg : Scalar g)
    (he : ∀ u, f u * g u = 0) :
    (∀ u, f u = 0) ∨ ∀ u, g u = 0 := by
  by_cases hh : ∀ u, f u = 0
  · exact Or.inl hh
  obtain ⟨a,ha⟩ := not_forall.mp hh
  exact Or.inr (hg.zero_of_generic ((hf.generic_ne ha).mono fun t ht =>
    (mul_eq_zero.mp (he t)).resolve_left ht))

lemma poly_two {a b : ℂ} (h : ∀ x : ℂ, a + x*b = 0) : a = 0 ∧ b = 0 :=
  ⟨by simpa using h 0,by linear_combination h 1 - h 0⟩

lemma poly_three {a b c : ℂ} (h : ∀ x : ℂ, a + x*b + x^2*c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨by simpa using h 0,?_,?_⟩
  · linear_combination (h 1 - h (-1)) / 2
  · linear_combination (h 1 + h (-1)) / 2 - h 0

lemma poly_four {a b c d : ℂ} (h : ∀ x : ℂ, a + x*b + x^2*c + x^3*d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine ⟨by simpa using h 0,?_,?_,?_⟩
  · linear_combination (8 * h 1 - 8 * h (-1) - h 2 + h (-2)) / 12
  · linear_combination (h 1 + h (-1)) / 2 - h 0
  · linear_combination (h 2 - 2 * h 1 + 2 * h (-1) - h (-2)) / 12

end
end PU2.QR3.G10NoPlane
