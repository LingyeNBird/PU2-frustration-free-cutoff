module

public import PU2.Qutrit2DRecord18Radix

@[expose] public section


/-!
# Sparse elimination certificates

The certificate only gives necessary conditions on solutions. Each pivot is
justified by one original equation and previously justified pivots. In reverse
order the pivot rows force a parametrization by rescaled free coordinates.
-/

namespace PU2.Record18

/-- A homogeneous equation. Level zero designates a free variable. -/
structure Pivot where
  level : ℕ
  lead : ℤ
  tail : Row
  source : ℕ
  factor : ℤ
  mult : ℤ
  deps : Row

def Pivot.full (p : Pivot) (i : ℕ) : Row := (p.lead, i) :: p.tail

/-- The output rows expand each original coordinate in the new parameters.
The section picks the original coordinate supplying each parameter. -/
structure Plan where
  piv : ℕ → Pivot
  out : ℕ → Row
  pick : ℕ → ℕ

def inRange (m : ℕ) (r : Row) : Bool := r.all (fun t => decide (t.2 < m))

def ActBound (m : ℕ) (r : Row) : Prop := ∀ t ∈ r, t.2 < m

lemma inRange_iff {m : ℕ} {r : Row} : inRange m r = true ↔ ActBound m r := by
  simp [inRange, List.all_eq_true, ActBound]

namespace Plan

def freeCheck (p : Plan) (i : ℕ) : Bool :=
  match p.out i with
  | [(a,k)] => a != 0 && p.pick k == i
  | _ => false

def earlier (p : Plan) (n i : ℕ) (r : Row) : Bool :=
  r.all fun t => decide (t.2 < n) && decide (0 < (p.piv t.2).level) &&
    decide ((p.piv t.2).level < (p.piv i).level)

def later (p : Plan) (n i : ℕ) (r : Row) : Bool :=
  r.all fun t => decide (t.2 < n) &&
    ((p.piv t.2).level == 0 || decide ((p.piv i).level < (p.piv t.2).level))

def packed (k : ℕ) (p : Plan) (i : ℕ) : Code :=
  Code.dot (Code.atom k) ((p.piv i).full i)

/-- Test a pivot derivation. The signs are absorbed into the factor of the
original equation. -/
def derived (p : Plan) (k : ℕ) (source : ℕ → Code) (i : ℕ) : Bool :=
  let a := p.piv i
  let all := (a.mult,i) :: a.deps
  Code.check k (((source a.source).times a.factor).plus (Code.dot (packed k p) all))

def annihilates (p : Plan) (k i : ℕ) : Bool :=
  Code.check k (Code.dot (fun j => Code.dot (Code.atom k) (p.out j)) ((p.piv i).full i))

def check (p : Plan) (k n m : ℕ) (source : ℕ → Code) (i : ℕ) : Bool :=
  inRange m (p.out i) &&
  (let a := p.piv i
   if a.level = 0 then p.freeCheck i
   else
     decide (a.level ≤ n) && a.mult != 0 && a.lead != 0 &&
     p.earlier n i a.deps && p.later n i a.tail &&
     p.derived k source i && p.annihilates k i)

def Valid (p : Plan) (k n m : ℕ) (source : ℕ → Code) : Prop :=
  ∀ i, i < n → p.check k n m source i = true

variable {p : Plan} {k n m : ℕ} {src : ℕ → Code}

lemma Valid.out_bound (h : p.Valid k n m src) {i : ℕ} (hi : i < n) :
    ActBound m (p.out i) :=
  inRange_iff.mp (Bool.and_eq_true_iff.mp (h i hi)).1

lemma Valid.pivot (h : p.Valid k n m src) {i : ℕ} (hi : i < n)
    (hn : (p.piv i).level ≠ 0) :
    (p.piv i).level ≤ n ∧ (p.piv i).mult ≠ 0 ∧ (p.piv i).lead ≠ 0 ∧
    p.earlier n i (p.piv i).deps = true ∧ p.later n i (p.piv i).tail = true ∧
    p.derived k src i = true ∧ p.annihilates k i = true := by
  have he := (Bool.and_eq_true_iff.mp (h i hi)).2
  simp only [hn, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc] at he
  exact he

def valueAt (p : Plan) (x : ℕ → ℂ) (i : ℕ) := act x ((p.piv i).full i)

lemma derived_sound {x : ℕ → ℂ} (hs : ∀ j, Code.Rep k x (src j) 0)
    {i : ℕ} (hd : p.derived k src i = true) (hm : (p.piv i).mult ≠ 0)
    (hprev : ∀ t ∈ (p.piv i).deps, p.valueAt x t.2 = 0) :
    p.valueAt x i = 0 := by
  let a := p.piv i
  have h1 := (hs a.source).times a.factor
  have h2 := Code.dot_rep (packed k p) (p.valueAt x)
    (fun j => Code.row_rep k x ((p.piv j).full j)) ((a.mult,i) :: a.deps)
  have hz := (h1.plus h2).sound hd
  have htail : act (p.valueAt x) a.deps = 0 := act_vanish hprev
  rw [mul_zero,zero_add,act,htail,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr hm)

lemma Valid.vanish (h : p.Valid k n m src) {x : ℕ → ℂ}
    (hs : ∀ j, Code.Rep k x (src j) 0) (i : ℕ) (hi : i < n)
    (hn : (p.piv i).level ≠ 0) : p.valueAt x i = 0 := by
  suffices ∀ d, (p.piv i).level ≤ d → p.valueAt x i = 0 from this _ le_rfl
  intro d
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    intro hd
    obtain ⟨_,hm,_,ha,_,hdr,_⟩ := h.pivot hi hn
    refine derived_sound hs hdr hm ?_
    intro t ht
    have ha' := List.all_eq_true.mp ha t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha'
    exact ih t.2 ha'.1.1 (Nat.ne_of_gt ha'.1.2) (by omega)

noncomputable def parameters (p : Plan) (x : ℕ → ℂ) (j : ℕ) : ℂ :=
  x (p.pick j) / (((p.out (p.pick j)).headD (0,0)).1 : ℂ)

lemma free_sound {x : ℕ → ℂ} {i : ℕ} (h : p.freeCheck i = true) :
    act (p.parameters x) (p.out i) = x i := by
  unfold freeCheck at h
  split at h
  next a j he =>
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rw [he, act, act, add_zero]
    unfold parameters
    rw [h.2, he]
    change (a : ℂ) * (x i / a) = x i
    exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr h.1)
  next => contradiction

lemma annihilates_sound (y : ℕ → ℂ) {i : ℕ} (h : p.annihilates k i = true) :
    act (fun j => act y (p.out j)) ((p.piv i).full i) = 0 :=
  (Code.dot_rep _ _ (fun j => Code.row_rep k y (p.out j)) ((p.piv i).full i)).sound h

lemma Valid.expand (h : p.Valid k n m src) {x : ℕ → ℂ}
    (hs : ∀ j, Code.Rep k x (src j) 0) (i : ℕ) (hi : i < n) :
    act (p.parameters x) (p.out i) = x i := by
  have hf : ∀ j, j < n → (p.piv j).level = 0 →
      act (p.parameters x) (p.out j) = x j := by
    intro j hj he
    apply free_sound
    simpa only [he, ↓reduceIte] using (Bool.and_eq_true_iff.mp (h j hj)).2
  suffices ∀ d, n < (p.piv i).level + d → act (p.parameters x) (p.out i) = x i from
    this (n+1) (by omega)
  intro d
  induction d generalizing i with
  | zero =>
    intro hd
    by_cases h0 : (p.piv i).level = 0
    · exact hf i hi h0
    have := (h.pivot hi h0).1
    omega
  | succ d ih =>
    intro hd
    by_cases h0 : (p.piv i).level = 0
    · exact hf i hi h0
    obtain ⟨_,_,ha,_,hl,_,he⟩ := h.pivot hi h0
    have hx := h.vanish hs i hi h0
    have hy := annihilates_sound (p.parameters x) he
    have ht : act (fun j => act (p.parameters x) (p.out j)) (p.piv i).tail =
        act x (p.piv i).tail := by
      apply act_congr
      intro t ht
      have hl' := List.all_eq_true.mp hl t ht
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl'
      rcases hl'.2 with h0' | hlt
      · exact hf _ hl'.1 h0'
      · exact ih _ hl'.1 (by omega)
    simp only [valueAt, Pivot.full, act] at hx hy
    rw [ht] at hy
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr ha : ((p.piv i).lead : ℂ) ≠ 0)
      (add_right_cancel (hy.trans hx.symm))

end Plan

/-- Half-open chunk of independent checks. -/
def runChecks (f : ℕ → Bool) (s : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (s+n) && runChecks f s n

lemma runChecks_sound {f : ℕ → Bool} {s n : ℕ} (h : runChecks f s n = true)
    {i : ℕ} (hi : s ≤ i) (hj : i < s+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [runChecks, Bool.and_eq_true] at h
    by_cases he : i = s+n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

end PU2.Record18
