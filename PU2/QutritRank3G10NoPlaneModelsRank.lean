module

public import PU2.QutritRank3G10NoPlaneModelsChord

@[expose] public section


/-!
# Rank tests and specialization on the six input coordinates

We express a failure of the four-row test by two covectors, allowing
the inputs to be given by any spanning family. Polynomial dependence
can be specialized after a row operation at generic parameters. The
identities below include the pole calculation for two distinguished
inputs with independent output directions.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

open Filter

def dot (u v : Bi) := u.1*v.1 + u.2*v.2
def wedge (u v : Bi) := u.1*v.2 - u.2*v.1
def normal (u : Bi) : Bi := (-u.2,u.1)

lemma dot_zero (p : Bi) : dot p 0 = 0 := by simp [dot]
lemma zero_dot (p : Bi) : dot 0 p = 0 := by simp [dot]
lemma dot_smul (p v : Bi) (a : ℂ) : dot p (a • v) = a * dot p v := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma smul_dot (p v : Bi) (a : ℂ) : dot (a • p) v = a * dot p v := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma dot_add (p u v : Bi) : dot p (u+v) = dot p u + dot p v := by
  simp only [dot,Prod.fst_add,Prod.snd_add]
  ring

lemma dot_normal (p v : Bi) : dot (normal p) v = wedge p v := by
  simp only [dot,normal,wedge]
  ring

lemma normal_ne {p : Bi} (hp : p ≠ 0) : normal p ≠ 0 := by
  intro he
  have h₁ : -p.2 = 0 := congrArg Prod.fst he
  exact hp (Prod.ext (congrArg Prod.snd he) (neg_eq_zero.mp h₁))

lemma bi_zero {p : Bi} (h : ∀ v, dot p v = 0) : p = 0 := by
  apply Prod.ext
  · simpa [dot] using h (1,0)
  · simpa [dot] using h (0,1)

lemma annihilate {p u v : Bi} (hd : wedge u v ≠ 0) (hu : dot p u = 0) (hv : dot p v = 0) :
    p = 0 := by
  unfold wedge at hd
  unfold dot at hu hv
  apply Prod.ext
  · apply (mul_eq_zero.mp (show p.1 * (u.1*v.2 - u.2*v.1) = 0 from ?_)).resolve_right hd
    linear_combination v.2 * hu - u.2 * hv
  · apply (mul_eq_zero.mp (show p.2 * (u.1*v.2 - u.2*v.1) = 0 from ?_)).resolve_right hd
    linear_combination u.1 * hv - v.1 * hu

lemma parallel {p v : Bi} (hp : p ≠ 0) (he : wedge p v = 0) : ∃ t : ℂ, v = t • p := by
  unfold wedge at he
  by_cases h : p.1 = 0
  · have hn : p.2 ≠ 0 := fun he => hp (Prod.ext h he)
    rw [h,zero_mul,zero_sub,neg_eq_zero] at he
    refine ⟨v.2/p.2,Prod.ext ?_ ?_⟩
    · simp [h,(mul_eq_zero.mp he).resolve_left hn]
    · exact (div_mul_cancel₀ _ hn).symm
  refine ⟨v.1/p.1,Prod.ext (div_mul_cancel₀ _ h).symm ?_⟩
  change v.2 = v.1/p.1 * p.2
  field_simp
  linear_combination he

lemma same_kernel {p q v : Bi} (hv : v ≠ 0) (hp : dot p v = 0) (hq : dot q v = 0) :
    wedge p q = 0 := by
  by_contra hn
  apply hv
  apply annihilate hn
  · unfold dot at *
    linear_combination hp
  · unfold dot at *
    linear_combination hq

lemma perp_line {p q v : Bi} (hv : v ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (he : dot p v = 0) (hf : dot q v = 0) : ∃ t : ℂ, t ≠ 0 ∧ q = t • p := by
  obtain ⟨t,rfl⟩ := parallel hp (same_kernel hv he hf)
  exact ⟨t,fun h => hq (by rw [h,zero_smul]),rfl⟩

section Dependence
variable {E : Type}

/-- A nontrivial linear dependence of two pairs of rows. -/
def Dep (f g : E → Bi) : Prop :=
  ∃ p q : Bi, (p ≠ 0 ∨ q ≠ 0) ∧ ∀ t, dot p (f t) + dot q (g t) = 0

variable {f g : E → Bi}

lemma Dep.flip (H : Dep f g) : Dep g f := by
  obtain ⟨p,q,h,h'⟩ := H
  exact ⟨q,p,h.symm,fun t => (add_comm _ _).trans (h' t)⟩

lemma Dep.pull {F : Type} (H : Dep f g) (a : F → E) :
    Dep (fun t => f (a t)) (fun t => g (a t)) := by
  obtain ⟨p,q,h,h'⟩ := H
  exact ⟨p,q,h,fun t => h' (a t)⟩

lemma Dep.scale_left {a : ℂ} (ha : a ≠ 0) (H : Dep (fun t => a • f t) g) : Dep f g := by
  obtain ⟨p,q,h,h'⟩ := H
  refine ⟨a • p,q,h.imp (smul_ne_zero ha) id,fun t => ?_⟩
  rw [smul_dot,← dot_smul]
  exact h' t

lemma Dep.pivot (H : Dep f g) (hf : Function.Surjective f) :
    ∃ p q : Bi, q ≠ 0 ∧ ∀ t, dot p (f t) + dot q (g t) = 0 := by
  obtain ⟨p,q,h,h'⟩ := H
  refine ⟨p,q,?_,h'⟩
  intro he
  apply (h.resolve_right (not_not.mpr he))
  apply bi_zero
  intro v
  obtain ⟨t,rfl⟩ := hf v
  simpa only [he,zero_dot,add_zero] using h' t

lemma Dep.minor (H : Dep f g) (hf : Function.Surjective f)
    (u v : E) (hu : f u = 0) (hv : f v = 0) : wedge (g u) (g v) = 0 := by
  obtain ⟨p,q,hq,he⟩ := H.pivot hf
  by_contra hm
  exact hq (annihilate hm (by simpa only [hu,dot_zero,zero_add] using he u)
    (by simpa only [hv,dot_zero,zero_add] using he v))

lemma Dep.fixed (H : Dep f g) (hf : Function.Surjective f)
    (u : E) (hu : f u = 0) (hg : g u ≠ 0) {q : Bi} (hq : q ≠ 0)
    (hc : dot q (g u) = 0) : ∃ p : Bi, ∀ t, dot q (g t) = dot p (f t) := by
  obtain ⟨p,r,hr,he⟩ := H.pivot hf
  have ha : dot r (g u) = 0 := by simpa only [hu,dot_zero,zero_add] using he u
  obtain ⟨k,_,hk⟩ := perp_line hg hr hq ha hc
  refine ⟨(-k) • p,fun t => ?_⟩
  rw [hk,smul_dot,smul_dot]
  linear_combination k * he t

lemma dot_pair (p q : Bi) : ∃ φ : Module.Dual ℂ (Bi × Bi),
    ∀ v, φ v = dot p v.1 + dot q v.2 := by
  refine ⟨⟨⟨fun v => dot p v.1 + dot q v.2,?_⟩,?_⟩,fun _ => rfl⟩
  · intro x y
    simp only [Prod.fst_add,Prod.snd_add,dot_add]
    ring
  · intro a x
    simp only [Prod.smul_fst,Prod.smul_snd,dot_smul,
      RingHom.id_apply,smul_eq_mul]
    ring

lemma dual_pair (φ : Module.Dual ℂ (Bi × Bi)) :
    ∃ p q : Bi, ∀ v, φ v = dot p v.1 + dot q v.2 := by
  let a : Bi × Bi := ((1,0),0)
  let b : Bi × Bi := ((0,1),0)
  let c : Bi × Bi := (0,(1,0))
  let d : Bi × Bi := (0,(0,1))
  refine ⟨(φ a,φ b),(φ c,φ d),fun v => ?_⟩
  have hv : v = v.1.1 • a + v.1.2 • b + v.2.1 • c + v.2.2 • d := by
    ext <;> simp [a,b,c,d]
  conv_lhs => rw [hv]
  simp only [dot,map_add,map_smul,smul_eq_mul]
  ring

lemma dep_iff_span :
    Dep f g ↔ Submodule.span ℂ (Set.range fun x => (f x,g x)) ≠ ⊤ := by
  constructor
  · rintro ⟨p,q,h,h'⟩ he
    obtain ⟨φ,hφ⟩ := dot_pair p q
    have hl : Submodule.span ℂ (Set.range fun x => (f x,g x)) ≤ LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr ((hφ _).trans (h' x))
    rw [he] at hl
    have hz (v : Bi × Bi) : dot p v.1 + dot q v.2 = 0 :=
      (hφ v).symm.trans (LinearMap.mem_ker.mp (hl (Submodule.mem_top)))
    rcases h with h|h
    · exact h (bi_zero fun x => by simpa only [dot_zero,add_zero] using hz (x,0))
    · exact h (bi_zero fun x => by simpa only [dot_zero,zero_add] using hz (0,x))
  · intro hn
    obtain ⟨v,hv⟩ := Set.not_subset.mp (show ¬ (⊤ : Submodule ℂ (Bi × Bi)) ≤
      Submodule.span ℂ (Set.range fun x => (f x,g x)) from fun h => hn (top_unique h))
    obtain ⟨φ,hφ,hk⟩ := Submodule.exists_le_ker_of_notMem hv.2
    obtain ⟨p,q,hpq⟩ := dual_pair φ
    refine ⟨p,q,?_,fun x => ?_⟩
    · by_contra! he
      apply hφ
      rw [hpq,he.1,he.2,zero_dot,zero_dot,add_zero]
    · exact (hpq (f x,g x)).symm.trans (LinearMap.mem_ker.mp (hk (Submodule.subset_span ⟨x,rfl⟩)))


lemma dep_of_map [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] Bi × Bi)
    (ht : ¬ Function.Surjective T) : Dep (fun x => (T x).1) (fun x => (T x).2) := by
  rw [dep_iff_span]
  intro he
  apply ht
  apply LinearMap.range_eq_top.mp
  apply top_unique
  conv_lhs => rw [← he]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact ⟨x,rfl⟩

lemma dep_of_restriction {F : Type} [AddCommGroup F] [Module ℂ F]
    (S : Submodule ℂ F) (T : S →ₗ[ℂ] Bi × Bi) (ht : ¬ Function.Surjective T) :
    Dep (fun x => (T x).1) (fun x => (T x).2) :=
  dep_of_map (E := S) T ht

lemma dep_combination :
    Dep f g ↔ ¬ Function.Surjective (Finsupp.linearCombination ℂ (fun x => (f x,g x))) := by
  rw [dep_iff_span,← LinearMap.range_eq_top,Finsupp.range_linearCombination]

lemma specialize_dep {F G : ℂ → E → Bi}
    (hf : ∀ x, Curve fun t => F t x) (hg : ∀ x, Curve fun t => G t x)
    (he : ∀ᶠ t in cofinite, Dep (F t) (G t)) (u : ℂ) : Dep (F u) (G u) := by
  classical
  let T := fun t => Finsupp.linearCombination ℂ (fun x => (F t x,G t x))
  have ht : Family T := by
    intro a φ
    simp only [T,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul]
    have hs {s : Finset E} : Scalar (fun t => ∑ x ∈ s, a x * φ (F t x,G t x)) := by
      induction s using Finset.induction_on with
      | empty => simpa using Scalar.const 0
      | @insert x s hx ih =>
        simp only [Finset.sum_insert hx]
        exact ((Scalar.const _).mul (Model.paired (hf x) (hg x) φ)).add ih
    exact hs
  rw [dep_combination]
  intro hh
  obtain ⟨t,hd,hr⟩ := (he.and (ht.generic_surj (u := u) hh)).exists
  exact dep_combination.mp hd hr

lemma Dep.transfer {F G : E → Bi} (he : Dep f g) (hf : ∀ x, f x = F x)
    (hg : ∀ x, g x = G x) : Dep F G := by rwa [← funext hf,← funext hg]

end Dependence

namespace Model.Columns
variable {M : Model h z} (C : M.Columns)

/-- The obstruction on genuine restricted triples. -/
theorem failure (hn : ¬ dim h 5 ≤ 2) (i j : Bi) :
    Dep (fun Z : D h 3 z => M.test (M.bin i) (C.w j) Z.val)
        (fun Z : D h 3 z => M.test (M.bin j) (C.w i) Z.val) := by
  have hf := dep_of_restriction (F := GS h 3) (D h 3 z) (C.pair i j)
    (fun hr => hn (C.specialize i j hr))
  exact hf.transfer (fun Z => by rw [C.pair_apply]) (fun Z => by rw [C.pair_apply])

end Model.Columns

section Pole

variable {E : Type} {f g : E → Bi}

/-- Resolving the covector on independent directions. The scalar
form is convenient at singular evaluations since no inverse occurs. -/
lemma resolve_dot (p u v w : Bi) :
    wedge u v * dot p w = dot p u * wedge w v + dot p v * wedge u w := by
  unfold wedge dot
  ring

/-- Rank failure at a fixed target. The kernel input determines the
left row of the second test. Two further inputs recover the row of
the first test, including denominators. -/
lemma Dep.resolve (H : Dep f g) (hf : Function.Surjective f)
    {l a b : E} {q u v : Bi} {s t : ℂ}
    (hl : f l = 0) (hn : g l ≠ 0) (hq : q ≠ 0) (hc : dot q (g l) = 0)
    (ha : f a = s • u) (hb : f b = s • v)
    (ga : dot q (g a) = t) :
    ∀ x, s * wedge u v * dot q (g x) =
      t * wedge (f x) v + dot q (g b) * wedge u (f x) := by
  obtain ⟨p,hp⟩ := H.fixed hf l hl hn hq hc
  rw [hp,ha,dot_smul] at ga
  intro x
  rw [hp,hp b,hb,dot_smul,← ga]
  linear_combination s * resolve_dot p u v (f x)

/-- The same identity, with the two known nonzero outputs already
absorbed into their directions. -/
lemma Dep.pole (H : Dep f g) {l a b : E} {q u v : Bi} {s : ℂ}
    (hl : f l = 0) (hn : g l ≠ 0) (hq : q ≠ 0) (hc : dot q (g l) = 0)
    (ha : f a = s • u) (hb : f b = s • v) (hs : s ≠ 0)
    (hd : wedge u v ≠ 0) :
    ∀ x, s * wedge u v * dot q (g x) =
      dot q (g a) * wedge (f x) v + dot q (g b) * wedge u (f x) := by
  obtain ⟨p,r,hpr,he⟩ := H
  have hr : r ≠ 0 := by
    intro hz
    apply hpr.resolve_right (not_not.mpr hz)
    apply annihilate hd
    · have hh := he a
      rw [hz,zero_dot,add_zero,ha,dot_smul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hs
    · have hh := he b
      rw [hz,zero_dot,add_zero,hb,dot_smul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hs
  have hi : dot r (g l) = 0 := by simpa only [hl,dot_zero,zero_add] using he l
  obtain ⟨k,_,hk⟩ := perp_line hn hr hq hi hc
  have hp (x) : dot q (g x) = -k * dot p (f x) := by
    rw [hk,smul_dot]
    linear_combination k * he x
  intro x
  rw [hp,hp,hp,ha,hb,dot_smul,dot_smul]
  linear_combination -k*s * resolve_dot p u v (f x)

/-- A rank-one specialization can still be used when the other test
is known to separate two kernel inputs. -/
lemma Dep.first_row (H : Dep f g) {a b : E}
    (ha : f a = 0) (hb : f b = 0) (hg : wedge (g a) (g b) ≠ 0) :
    ∃ p : Bi, p ≠ 0 ∧ ∀ x, dot p (f x) = 0 := by
  obtain ⟨p,q,h,h'⟩ := H
  have hq := annihilate (p := q) hg
    (by simpa only [ha,dot_zero,zero_add] using h' a)
    (by simpa only [hb,dot_zero,zero_add] using h' b)
  refine ⟨p,h.resolve_right (not_not.mpr hq),fun x => ?_⟩
  simpa only [hq,zero_dot,add_zero] using h' x

lemma Dep.binary (H : Dep f g) {a b : E} (ha : f a = 0) (hb : f b = 0)
    (hf : ∀ p, (∀ x, dot p (f x) = 0) → p = 0) : wedge (g a) (g b) = 0 := by
  by_contra hn
  obtain ⟨p,hp,hz⟩ := H.first_row ha hb hn
  exact hp (hf _ hz)

end Pole

lemma wedge_smul_left (a : ℂ) (u v : Bi) : wedge (a • u) v = a * wedge u v := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma wedge_smul_right (a : ℂ) (u v : Bi) : wedge u (a • v) = a * wedge u v := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma wedge_swap (u v : Bi) : wedge v u = - wedge u v := by unfold wedge; ring

lemma wedge_curve {u v : ℂ → Bi} (hu : Curve u) (hv : Curve v) :
    Scalar fun t => wedge (u t) (v t) :=
  ((Model.fst_param hu).mul (Model.snd_param hv)).sub
    ((Model.snd_param hu).mul (Model.fst_param hv))

lemma dot_curve {u v : ℂ → Bi} (hu : Curve u) (hv : Curve v) :
    Scalar fun t => dot (u t) (v t) :=
  ((Model.fst_param hu).mul (Model.fst_param hv)).add
    ((Model.snd_param hu).mul (Model.snd_param hv))

end
end PU2.QR3.G10NoPlane
