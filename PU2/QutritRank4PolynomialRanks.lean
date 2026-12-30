module

public import PU2.QutritRank4MiddleVertices
public import Mathlib.Order.Filter.Finite

@[expose] public section


/-!
# Simultaneous rank tests by elementary polynomial restriction

A curve has polynomial evaluations under every linear functional. Along
such a curve, an injectivity or surjectivity test that succeeds at one
parameter succeeds outside a finite set. We use determinants of square
left or right inverse tests to avoid choosing minors. All quantifiers
refer to actual complex points.
-/

namespace PU2
namespace QPoly
open Filter Polynomial
open scoped BigOperators Matrix Polynomial

noncomputable section

def Scalar (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], ∀ t, p.eval t = f t

namespace Scalar

variable {f g : ℂ → ℂ}

lemma const (c : ℂ) : Scalar fun _ => c := ⟨C c,fun _ => eval_C⟩

lemma param : Scalar fun t => t := ⟨X,fun _ => eval_X⟩

lemma add (hf : Scalar f) (hg : Scalar g) : Scalar fun t => f t + g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun t => by rw [eval_add,hp,hq]⟩

lemma mul (hf : Scalar f) (hg : Scalar g) : Scalar fun t => f t * g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun t => by rw [eval_mul,hp,hq]⟩

lemma sub (hf : Scalar f) (hg : Scalar g) : Scalar fun t => f t - g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun t => by rw [eval_sub,hp,hq]⟩

lemma pow (hf : Scalar f) (n : ℕ) : Scalar fun t => f t ^ n := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^n,fun t => by rw [eval_pow,hp]⟩

lemma sum {ι : Type} [Fintype ι] {a : ι → ℂ → ℂ} (ha : ∀ i, Scalar (a i)) :
    Scalar fun t => ∑ i, a i t := by
  classical
  unfold Scalar at ha
  choose p hp using ha
  exact ⟨∑ i, p i,fun t => by rw [eval_finsetSum]; simp only [hp]⟩

lemma det {ι : Type} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ}
    (ha : ∀ i j, Scalar fun t => A t i j) : Scalar fun t => (A t).det := by
  unfold Scalar at ha
  choose p hp using ha
  let B : Matrix ι ι ℂ[X] := Matrix.of p
  refine ⟨B.det,fun t => ?_⟩
  have he : B.map (evalRingHom t) = A t := by
    ext i j
    exact hp i j t
  change evalRingHom t B.det = _
  rw [RingHom.map_det]
  exact congrArg Matrix.det he

lemma generic_ne (hf : Scalar f) {u : ℂ} (hu : f u ≠ 0) :
    ∀ᶠ t in cofinite, f t ≠ 0 := by
  obtain ⟨p,hp⟩ := hf
  have hn : p ≠ 0 := by intro he; apply hu; rw [← hp,he,eval_zero]
  exact (eventually_eval_ne_zero_cofinite hn).mono (fun t ht => (hp t) ▸ ht)

lemma zero_of_generic (hf : Scalar f) (hz : ∀ᶠ t in cofinite, f t = 0) :
    ∀ t, f t = 0 := by
  intro u
  by_contra hu
  obtain ⟨_,he,hn⟩ := (hz.and (hf.generic_ne hu)).exists
  exact hn he

end Scalar

variable {E F G : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

def Curve (x : ℂ → E) : Prop := ∀ f : Module.Dual ℂ E, Scalar fun t => f (x t)

namespace Curve
variable {x y : ℂ → E}

lemma const (a : E) : Curve fun _ => a := fun f => Scalar.const (f a)

lemma add (hx : Curve x) (hy : Curve y) : Curve fun t => x t + y t := by
  intro f
  simp only [map_add]
  exact (hx f).add (hy f)

lemma sub (hx : Curve x) (hy : Curve y) : Curve fun t => x t - y t := by
  intro f
  simp only [map_sub]
  exact (hx f).sub (hy f)

lemma smul {c : ℂ → ℂ} (hc : Scalar c) (hx : Curve x) : Curve fun t => c t • x t := by
  intro f
  simp only [map_smul,smul_eq_mul]
  exact hc.mul (hx f)

lemma map (hx : Curve x) (L : E →ₗ[ℂ] F) : Curve fun t => L (x t) :=
  fun f => hx (f.comp L)

lemma line (a b : E) : Curve fun t : ℂ => (1-t) • a + t • b :=
  (smul ((Scalar.const 1).sub Scalar.param) (const a)).add (smul Scalar.param (const b))

lemma coord {ι : Type} {v : ℂ → ι → ℂ} (hv : Curve v) (i : ι) :
    Scalar fun t => v t i := hv (LinearMap.proj i)

lemma of_coord {ι : Type} [Fintype ι] {v : ℂ → ι → ℂ}
    (hv : ∀ i, Scalar fun t => v t i) : Curve v := by
  classical
  intro f
  have he (t : ℂ) : f (v t) = ∑ i : ι, v t i * f (Pi.single i 1) := by
    have h : v t = ∑ i : ι, v t i • Pi.single i 1 := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [h,map_sum]
    simp only [map_smul,smul_eq_mul]
  simp_rw [he]
  exact Scalar.sum (a := fun i t => v t i * f (Pi.single i 1))
    (fun i => (hv i).mul (Scalar.const _))

lemma bilinear [FiniteDimensional ℂ E] (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hx : Curve x) {y : ℂ → F} (hy : Curve y) : Curve fun t => B (x t) (y t) := by
  let b := Module.finBasis ℂ E
  intro f
  have he (t : ℂ) : f (B (x t) (y t)) =
      ∑ i, b.repr (x t) i * f (B (b i) (y t)) := by
    conv_lhs => rw [← b.sum_repr (x t)]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp_rw [he]
  exact Scalar.sum (a := fun i t => b.repr (x t) i * f (B (b i) (y t)))
    (fun i => (hx (b.coord i)).mul (hy (f.comp (B (b i)))))

end Curve

def Family (L : ℂ → E →ₗ[ℂ] F) : Prop := ∀ x : E, Curve fun t => L t x

namespace Family
variable {L : ℂ → E →ₗ[ℂ] F}

lemma post (h : Family L) (g : F →ₗ[ℂ] G) : Family fun t => g.comp (L t) :=
  fun x => (h x).map g

lemma pre (h : Family L) (g : G →ₗ[ℂ] E) : Family fun t => (L t).comp g :=
  fun x => h (g x)

lemma det [FiniteDimensional ℂ E] {A : ℂ → E →ₗ[ℂ] E} (h : Family A) :
    Scalar fun t => (A t).det := by
  let b := Module.finBasis ℂ E
  simp_rw [← LinearMap.det_toMatrix b]
  apply Scalar.det (A := fun t => LinearMap.toMatrix b b (A t))
  intro i j
  simp only [LinearMap.toMatrix_apply]
  exact h (b j) (b.coord i)

lemma generic_end [FiniteDimensional ℂ E] {A : ℂ → E →ₗ[ℂ] E} (h : Family A)
    {u : ℂ} (hu : A u = LinearMap.id) : ∀ᶠ t in cofinite, Function.Injective (A t) := by
  have hn : (A u).det ≠ 0 := by rw [hu]; simp
  filter_upwards [h.det.generic_ne hn] with t ht
  exact LinearMap.ker_eq_bot.mp (by
    by_contra he
    exact ht (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr he))

lemma generic_inj [FiniteDimensional ℂ E] (h : Family L) {u : ℂ}
    (hu : Function.Injective (L u)) : ∀ᶠ t in cofinite, Function.Injective (L t) := by
  obtain ⟨g,hg⟩ := (L u).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  filter_upwards [(h.post g).generic_end (u := u) hg] with t ht
  exact fun x y he => ht (congrArg g he)

lemma generic_surj [FiniteDimensional ℂ F] (h : Family L) {u : ℂ}
    (hu : Function.Surjective (L u)) : ∀ᶠ t in cofinite, Function.Surjective (L t) := by
  obtain ⟨g,hg⟩ := (L u).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hu)
  filter_upwards [(h.pre g).generic_end (u := u) hg] with t ht
  intro y
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp ht y
  exact ⟨g x,hx⟩

lemma generic_rank [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (h : Family L) (u : ℂ) :
    ∀ᶠ t in cofinite, Module.finrank ℂ (LinearMap.range (L u)) ≤
      Module.finrank ℂ (LinearMap.range (L t)) := by
  let P := (L u).rangeRestrict
  obtain ⟨g,hg⟩ := P.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  have hi : Function.Injective ((L u).comp g) := by
    intro x y he
    have hh : P (g x) = P (g y) := Subtype.ext he
    simpa only [← LinearMap.comp_apply,hg,LinearMap.id_apply] using hh
  filter_upwards [(h.pre g).generic_inj (u := u) hi] with t ht
  have hl := Submodule.finrank_mono (LinearMap.range_comp_le_range g (L t))
  rwa [LinearMap.finrank_range_of_inj ht] at hl

lemma generic_nullity [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (h : Family L) (u : ℂ) :
    ∀ᶠ t in cofinite, Module.finrank ℂ (LinearMap.ker (L t)) ≤
      Module.finrank ℂ (LinearMap.ker (L u)) := by
  filter_upwards [h.generic_rank u] with t ht
  have h₁ := LinearMap.finrank_range_add_finrank_ker (L t)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (L u)
  omega

end Family

/-- Polynomial nonvanishing tests on a vector parameter. -/
def Stable (P : E → Prop) : Prop :=
  ∀ ⦃x : ℂ → E⦄, Curve x → ∀ u, P (x u) → ∀ᶠ t in cofinite, P (x t)

namespace Stable
variable {P Q : E → Prop}

lemma and (hp : Stable P) (hq : Stable Q) : Stable fun x => P x ∧ Q x :=
  fun _ h u hu => (hp h u hu.1).and (hq h u hu.2)

lemma or (hp : Stable P) (hq : Stable Q) : Stable fun x => P x ∨ Q x := by
  intro x h u hu
  rcases hu with hu|hu
  · exact (hp h u hu).mono (fun _ he => Or.inl he)
  · exact (hq h u hu).mono (fun _ he => Or.inr he)

lemma simultaneous (hp : Stable P) (hq : Stable Q) (h₁ : ∃ a, P a) (h₂ : ∃ b, Q b) :
    ∃ x, P x ∧ Q x := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have h := Curve.line a b
  obtain ⟨t,hp',hq'⟩ := ((hp h 0 (by simpa using ha)).and (hq h 1 (by simpa using hb))).exists
  exact ⟨_,hp',hq'⟩

lemma pull {R : F → Prop} (hr : Stable R) {f : E → F}
    (hf : ∀ {x : ℂ → E}, Curve x → Curve fun t => f (x t)) : Stable fun v => R (f v) :=
  fun _ h u hu => hr (hf h) u hu

lemma ne (f : E →ₗ[ℂ] ℂ) : Stable fun v => f v ≠ 0 :=
  fun _ h _ hu => (h f).generic_ne hu

lemma nonzero [FiniteDimensional ℂ E] : Stable fun x : E => x ≠ 0 := by
  intro x h u hu
  let b := Module.finBasis ℂ E
  have hn : b.repr (x u) ≠ 0 := fun he => hu (b.repr.map_eq_zero_iff.mp he)
  obtain ⟨i,hi⟩ : ∃ i, b.repr (x u) i ≠ 0 := by
    by_contra! he
    exact hn (Finsupp.ext he)
  filter_upwards [(h (b.coord i)).generic_ne (u := u) hi] with t ht
  intro he
  exact ht (by rw [he,map_zero])

lemma finite_all {ι : Type} {s : Set ι} (hs : s.Finite)
    {A : ι → E → Prop} (ha : ∀ i ∈ s, Stable (A i)) :
    Stable fun x => ∀ i ∈ s, A i x := by
  intro x h u hu
  exact (eventually_all_finite hs).mpr (fun i hi => ha i hi h u (hu i hi))

lemma finite_meet {ι : Type} {s : Set ι} (hs : s.Finite)
    {A : ι → E → Prop} (ha : ∀ i ∈ s, Stable (A i)) (he : ∀ i ∈ s, ∃ x, A i x) :
    ∃ x, ∀ i ∈ s, A i x := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s hn hs ih =>
    have hi (i) (h : i ∈ s) : i ∈ insert a s := Set.mem_insert_of_mem _ h
    have h₀ := Set.mem_insert a s
    have st : ∀ i ∈ s, Stable (A i) := fun i h => ha i (hi i h)
    obtain ⟨x,hx,hy⟩ := simultaneous (ha a h₀) (finite_all hs st) (he _ h₀)
      (ih st (fun i h => he i (hi i h)))
    exact ⟨x,by simpa using And.intro hx hy⟩

lemma inj [FiniteDimensional ℂ F] {L : E → F →ₗ[ℂ] G}
    (hl : ∀ {x : ℂ → E}, Curve x → Family fun t => L (x t)) :
    Stable fun v => Function.Injective (L v) := fun _ h _ hu => (hl h).generic_inj hu

lemma surj [FiniteDimensional ℂ G] {L : E → F →ₗ[ℂ] G}
    (hl : ∀ {x : ℂ → E}, Curve x → Family fun t => L (x t)) :
    Stable fun v => Function.Surjective (L v) := fun _ h _ hu => (hl h).generic_surj hu

lemma nullity [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] {L : E → F →ₗ[ℂ] G}
    (hl : ∀ {x : ℂ → E}, Curve x → Family fun t => L (x t)) (n : ℕ) :
    Stable fun v => Module.finrank ℂ (LinearMap.ker (L v)) ≤ n := by
  intro x h u hu
  exact ((hl h).generic_nullity u).mono fun _ he => he.trans hu

end Stable

lemma Curve.of_subtype {S : Submodule ℂ E} {x : ℂ → ↥S}
    (h : Curve fun t => (x t).val) : Curve x := by
  intro f
  obtain ⟨g,hg⟩ := f.exists_extend
  rw [← hg]
  exact h g

lemma Curve.of_fun {x : ℂ → ℂ} (h : Scalar x) : Curve x := by
  intro f
  have he (t : ℂ) : f (x t) = x t * f 1 := by
    simpa only [smul_eq_mul,mul_one] using map_smul f (x t) (1 : ℂ)
  simp_rw [he]
  exact h.mul (Scalar.const _)

end
end QPoly
end PU2
