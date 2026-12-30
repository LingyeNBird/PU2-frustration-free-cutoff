module

public import PU2.SignedMatchingLiftOperator

@[expose] public section


/-!
# Normalizing arbitrary finite systems of signed pair equations

We work on the local solution space, so endpoints reached by following
equations into a ban are automatically zero. Two involutions suffice to
connect the coordinates in each signed class. The choice of enumeration
has no effect on any kernel.
-/
namespace PU2.MatchLift

noncomputable section

/-- Two reflections generate a transitive action on a finite interval. -/
def reflIndex {n : ℕ} (b : Bool) (i : Fin n) : Fin n :=
  if b then ⟨if i.val = 0 then 0 else n-i.val,by split <;> omega⟩
  else ⟨n-1-i.val,by omega⟩

lemma reflIndex_inv {n : ℕ} (b : Bool) (i : Fin n) :
    reflIndex b (reflIndex b i) = i := by
  apply Fin.ext
  cases b
  · simp [reflIndex];omega
  · by_cases hi : i.val = 0
    · simp [reflIndex,hi]
    · simp [reflIndex,hi,show n-i.val ≠ 0 by omega];omega

lemma reflIndex_step {n : ℕ} (i : Fin n) (hi : i.val+1 < n) :
    reflIndex true (reflIndex false i) = ⟨i.val+1,hi⟩ := by
  apply Fin.ext
  simp [reflIndex]
  split <;> omega

lemma refl_constant {n : ℕ} (f : Fin n → ℂ) (h : ∀ b i, f (reflIndex b i) = f i)
    (i j : Fin n) : f i = f j := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have he (k : ℕ) (hk : k < n) : f ⟨k,hk⟩ = f ⟨0,hn⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← reflIndex_step (⟨k,by omega⟩ : Fin n) hk,h,h,ih]
  exact (he _ i.isLt).trans (he _ j.isLt).symm

theorem pair_reflections {A : Type} [Finite A] (R : Setoid A) :
    ∃ F : Bool → A → A,
      (∀ b, Function.Involutive (F b)) ∧ (∀ b x, R.r x (F b x)) ∧
      ∀ f : A → ℂ, (∀ b x, f (F b x) = f x) → ∀ x y, R.r x y → f x = f y := by
  classical
  let tag := Quotient.mk R
  let fiber := fun c => {x // tag x = c}
  let E := fun c => (Finite.equivFin (fiber c))
  let rev := fun b c => fun x : fiber c => (E c).symm (reflIndex b (E c x))
  let F := fun b x => (rev b (tag x) ⟨x,rfl⟩).val
  have he (b c) (x : fiber c) : F b x.val = (rev b c x).val := by
    obtain ⟨x,rfl⟩ := x
    rfl
  refine ⟨F,?_,?_,?_⟩
  · intro b x
    change F b (rev b (tag x) ⟨x,rfl⟩).val = x
    rw [he]
    simp [rev,reflIndex_inv]
  · intro b x
    exact Quotient.exact (rev b (tag x) ⟨x,rfl⟩).property.symm
  · intro f hf x y hxy
    let c := tag y
    let g := fun i => f ((E c).symm i).val
    have hg (b i) : g (reflIndex b i) = g i := by
      have ht := hf b ((E c).symm i).val
      rw [he] at ht
      simpa [rev,g] using ht
    let x' : fiber c := ⟨x,Quotient.sound hxy⟩
    let y' : fiber c := ⟨y,rfl⟩
    simpa [g,x',y'] using refl_constant g hg (E c x') (E c y')

variable {X : Type}

namespace Law

variable (K : Law X)

def Van (p : Pair X) := ∀ v, K.ok v → v p = 0

def Tie (p q : Pair X) (s : ℂ) := ∀ v, K.ok v → v p = s * v q

/-- A presentation by arbitrary signed pair equations and zero coordinates. -/
def Signed := ∀ v, (∀ p, K.Van p → v p = 0) →
    (∀ p q s, Sign s → K.Tie p q s → v p = s * v q) → K.ok v

/-- The unsigned subclass. -/
def Positive := ∀ v, (∀ p, K.Van p → v p = 0) →
    (∀ p q, (∀ w, K.ok w → w p = w q) → v p = v q) → K.ok v

variable {K}

theorem Positive.signed (h : K.Positive) : K.Signed := by
  intro v hz he
  apply h _ hz
  intro p q ht
  simpa using he p q 1 (.inl rfl) (fun w hw => by rw [one_mul,ht w hw])

lemma van_iff {p q s} (hs : Sign s) (he : K.Tie p q s) : K.Van p ↔ K.Van q := by
  constructor
  · intro hp v hv
    exact (mul_eq_zero.mp ((he v hv).symm.trans (hp v hv))).resolve_left hs.nz
  · intro hq v hv
    rw [he v hv,hq v hv,mul_zero]

def orbit (K : Law X) : Setoid (Pair X) where
  r p q := ∃ s, Sign s ∧ K.Tie p q s
  iseqv :=
    { refl := fun p => ⟨1,.inl rfl,fun _ _ => (one_mul _).symm⟩
      symm := by
        rintro p q ⟨s,hs,ht⟩
        exact ⟨s,hs,fun v hv => by rw [ht v hv,← mul_assoc,hs.sq,one_mul]⟩
      trans := by
        rintro p q r ⟨s,hs,ht⟩ ⟨u,hu,hv⟩
        exact ⟨s*u,hs.mul hu,fun v hw => by rw [ht v hw,hv v hw,mul_assoc]⟩ }

variable (K)

def root (p : Pair X) := (Quotient.mk K.orbit p).out

lemma root_rel (p : Pair X) : K.orbit.r p (K.root p) :=
  Quotient.exact (Quotient.out_eq _).symm

lemma root_eq {p q : Pair X} (e : K.orbit.r p q) : K.root p = K.root q :=
  congrArg Quotient.out (Quotient.sound e)

open Classical in
def gauge (p : Pair X) : ℂ :=
  if ∀ v, K.ok v → v p = v (K.root p) then 1 else -1

lemma gauge_sign (p : Pair X) : Sign (K.gauge p) := by
  unfold gauge
  split <;> simp [Sign]

lemma gauge_tie (p : Pair X) : K.Tie p (K.root p) (K.gauge p) := by
  unfold gauge
  split
  · next h => exact fun v hv => by rw [one_mul,h v hv]
  · next hn =>
    obtain ⟨s,hs,ht⟩ := K.root_rel p
    rcases hs with rfl|rfl
    · exact (hn (fun v hv => by simpa using ht v hv)).elim
    · exact ht

lemma gauge_const (p : Pair X) (v) (hv : K.ok v) :
    K.gauge p * v p = v (K.root p) := by
  rw [K.gauge_tie p v hv,← mul_assoc,(K.gauge_sign p).sq,one_mul]

lemma gauge_positive (hp : K.Positive) (p : Pair X) : K.gauge p = 1 := by
  classical
  unfold gauge
  apply ite_eq_left
  obtain ⟨s,hs,he⟩ := K.root_rel p
  by_cases h0 : K.Van p
  · exact fun v hv => (h0 v hv).trans ((van_iff hs he).mp h0 v hv).symm
  let u := fun x => if K.Van x then (0:ℂ) else 1
  have hu : K.ok u := by
    refine hp _ (fun x hx => ite_eq_left hx) ?_
    intro x y hxy
    have eq : K.Van x ↔ K.Van y :=
      ⟨fun h v hv => (hxy v hv).symm.trans (h v hv),fun h v hv => (hxy v hv).trans (h v hv)⟩
    simp [u,eq]
  have e := he u hu
  have hn := mt (van_iff hs he).mpr h0
  simp [u,hn,h0] at e
  exact fun v hv => by rw [he v hv,← e,one_mul]

end Law

structure Selectors (K : Law X) where
  table : Bool → Matching X
  bans : ∀ b p, (table b).ban p ↔ K.Van p
  spec : ∀ v, K.ok v ↔ ∀ b, (table b).law.ok v
  pos : K.Positive → ∀ b, (table b).Positive

/-- The two colors of the normalized presentation. -/
theorem Law.Signed.selectors {K : Law X} [Finite X] (hs : K.Signed) :
    Nonempty (Selectors K) := by
  obtain ⟨F,hi,hf,ht⟩ := pair_reflections K.orbit
  let M : Bool → Matching X := fun b =>
    { ban := K.Van
      mate := F b
      sign := fun p => K.gauge p * K.gauge (F b p)
      inv := hi b
      invariant := by
        intro p
        obtain ⟨_,h,e⟩ := hf b p
        exact (Law.van_iff h e).symm
      signs := fun p => (K.gauge_sign p).mul (K.gauge_sign _)
      same := by intro p; rw [hi b p,mul_comm]
      fixed := fun p h => by rw [h,(K.gauge_sign _).sq] }
  refine ⟨M,fun _ _ => Iff.rfl,?_,?_⟩
  · intro v
    constructor
    · intro hv b
      refine ⟨fun p hz => hz v hv,fun p _ => ?_⟩
      change v p = K.gauge p * K.gauge (F b p) * v (F b p)
      rw [mul_assoc,K.gauge_const _ v hv,← K.root_eq (hf b p),K.gauge_tie p v hv]
    intro hall
    have hz (p) (hp : K.Van p) : v p = 0 := (hall false).1 p hp
    have hconst := ht (fun p => K.gauge p * v p) (by
      intro b p
      by_cases he : K.Van p
      · have he' : K.Van (F b p) := ((M b).invariant p).mpr he
        rw [hz _ he,hz _ he',mul_zero,mul_zero]
      have he' : v p = K.gauge p * K.gauge (F b p) * v (F b p) := (hall b).2 p he
      rw [he',← mul_assoc,← mul_assoc,(K.gauge_sign _).sq,one_mul])
    apply hs _ hz
    intro p q s hsign hrel
    by_cases hq : K.Van q
    · rw [hz _ hq,hz p ((Law.van_iff hsign hrel).mpr hq),mul_zero]
    obtain ⟨w,hw,hwq⟩ : ∃ w, K.ok w ∧ w q ≠ 0 := by
      unfold Law.Van at hq
      push Not at hq
      exact hq
    have hl : K.orbit.r p q := ⟨s,hsign,hrel⟩
    have e : K.gauge p * s = K.gauge q := by
      apply mul_right_cancel₀ hwq
      rw [mul_assoc,← hrel w hw,K.gauge_const _ _ hw,K.gauge_const _ _ hw,K.root_eq hl]
    apply mul_left_cancel₀ (K.gauge_sign p).nz
    rw [hconst _ _ hl,← mul_assoc,e]
  · intro hp b p
    change K.gauge p * K.gauge (F b p) = 1
    rw [K.gauge_positive hp,K.gauge_positive hp,one_mul]

end

end PU2.MatchLift
