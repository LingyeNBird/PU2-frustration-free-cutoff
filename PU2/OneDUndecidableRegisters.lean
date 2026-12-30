module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Tactic.IntervalCases

@[expose] public section


/-!
# Finite register programs for the primitive recursive functions

Every assignment writes zero, a copy, a successor or a predecessor. Registers
are named by naturals to permit allocation of scratch space. A fixed program
mentions only finitely many names. The compiler reserves all addresses below
the output address, and works from arbitrary values in the remaining registers.
-/
namespace PU2.Register

open List.Vector

abbrev Store := ℕ → ℕ

inductive Source where
  | zero
  | copy (j : ℕ)
  | inc (j : ℕ)
  | dec (j : ℕ)
  deriving DecidableEq

def Source.read (s : Store) : Source → ℕ
  | .zero => 0
  | .copy j => s j
  | .inc j => s j + 1
  | .dec j => s j - 1

def put (s : Store) (i n : ℕ) := Function.update s i n

@[simp] lemma put_at (s : Store) (i n : ℕ) : put s i n i = n := by
  simp [put]

lemma put_other (s : Store) (i n j : ℕ) (h : j ≠ i) : put s i n j = s j :=
  Function.update_of_ne h _ _

inductive Stmt where
  | skip
  | set (i : ℕ) (src : Source)
  | seq (p q : Stmt)
  | loop (i : ℕ) (p : Stmt)
  deriving DecidableEq

/-- Finite, successful evaluations. A loop tests its register before each iteration. -/
inductive Run : Stmt → Store → Store → Prop
  | skip (s) : Run .skip s s
  | set (s i a) : Run (.set i a) s (put s i (a.read s))
  | seq {p q s t u} : Run p s t → Run q t u → Run (.seq p q) s u
  | stop {i p s} : s i = 0 → Run (.loop i p) s s
  | more {i p s t u} : s i ≠ 0 → Run p s t → Run (.loop i p) t u → Run (.loop i p) s u

def Same (b : ℕ) (s t : Store) := ∀ j < b, t j = s j

variable {b n m : ℕ} {s t u : Store}

lemma Same.trans (h : Same b s t) (k : Same b t u) : Same b s u :=
  fun j hj => (k j hj).trans (h j hj)

lemma Same.weaken (h : Same b s t) (hle : m ≤ b) : Same m s t :=
  fun j hj => h j (hj.trans_le hle)

lemma same_put (s : Store) (v : ℕ) {i : ℕ} (hi : b ≤ i) : Same b s (put s i v) :=
  fun j hj => put_other _ _ _ _ (by omega)

def args (s : Store) (a : Fin n → ℕ) : List.Vector ℕ n :=
  ofFn (fun i => s (a i))

lemma Same.args_eq (h : Same b s t) (a : Fin n → ℕ) (ha : ∀ i, a i < b) :
    args t a = args s a := by
  unfold args
  exact congrArg ofFn (funext fun i => h _ (ha i))

/-- A program computing one output from any placement of the inputs. -/
def Builds (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (a : Fin n → ℕ) (b : ℕ), (∀ i, a i < b) →
    ∃ p, ∀ s, ∃ t, Run p s t ∧ Same b s t ∧ t b = f (args s a)

lemma builds_zero : Builds (n := 0) (fun _ => 0) := by
  intro _ b _
  exact ⟨.set b .zero,fun s => ⟨_,.set s _ _,same_put _ _ le_rfl,put_at _ _ _⟩⟩

lemma builds_succ : Builds (n := 1) (fun v => v.head.succ) := by
  intro a b _
  refine ⟨.set b (.inc (a 0)),fun s => ⟨_,.set s _ _,same_put _ _ le_rfl,?_⟩⟩
  dsimp only
  rw [put_at,← get_zero]
  simp [args,Source.read]

lemma builds_get (i : Fin n) : Builds (fun v => v.get i) := by
  intro a b _
  refine ⟨.set b (.copy (a i)),fun s => ⟨_,.set s _ _,same_put _ _ le_rfl,?_⟩⟩
  simp [args,Source.read]

/-- Materialize the first k outputs of a family into consecutive registers. -/
lemma batch (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Builds (g i))
    (a : Fin m → ℕ) (b : ℕ) (ha : ∀ i, a i < b) (k : ℕ) (hk : k ≤ n) :
    ∃ p, ∀ s, ∃ t, Run p s t ∧ Same b s t ∧
      ∀ i : Fin n, i.val < k → t (b+i.val) = g i (args s a) := by
  induction k with
  | zero => exact ⟨.skip,fun s => ⟨s,.skip _,fun _ _ => rfl,fun _ hi => by omega⟩⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    obtain ⟨q,hq⟩ := hg ⟨k,hk⟩ a (b+k) (fun i => lt_of_lt_of_le (ha i) (by omega))
    refine ⟨.seq p q,fun s => ?_⟩
    obtain ⟨t,ht,hs,he⟩ := hp s
    obtain ⟨u,hu,ht',he'⟩ := hq t
    refine ⟨u,.seq ht hu,hs.trans (ht'.weaken (by omega)),fun i hi => ?_⟩
    by_cases h : i.val = k
    · rw [h,he',hs.args_eq a ha,show (⟨k,hk⟩ : Fin n) = i from Fin.ext h.symm]
    · rw [ht' _ (by omega : b+i.val < b+k),he i (by omega)]

theorem builds_comp {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : Builds f) (hg : ∀ i, Builds (g i)) :
    Builds (fun v => f (ofFn (fun i => g i v))) := by
  intro a b ha
  obtain ⟨p,hp⟩ := batch g hg a b ha n le_rfl
  obtain ⟨q,hq⟩ := hf (fun i => b+i.val) (b+n) (fun i => by omega)
  refine ⟨.seq p (.seq q (.set b (.copy (b+n)))),fun s => ?_⟩
  obtain ⟨t,ht,hs,he⟩ := hp s
  obtain ⟨u,hu,hu',he'⟩ := hq t
  refine ⟨_,.seq ht (.seq hu (.set u _ _)),
    hs.trans ((hu'.weaken (by omega)).trans (same_put _ _ le_rfl)),?_⟩
  rw [put_at]
  exact he'.trans (congrArg f (congrArg ofFn (funext fun i => he i i.isLt)))

def recVal (f : List.Vector ℕ n → ℕ) (g : List.Vector ℕ (n+2) → ℕ)
    (v : List.Vector ℕ n) : ℕ → ℕ :=
  Nat.rec (f v) (fun k y => g (k ::ᵥ y ::ᵥ v))

def inner (a : Fin (n+1) → ℕ) (b : ℕ) : Fin (n+2) → ℕ :=
  Fin.cons (b+1) (Fin.cons b (fun i : Fin n => a i.succ))

lemma inner_lt (a : Fin (n+1) → ℕ) (ha : ∀ i, a i < b) (j) : inner a b j < b+3 := by
  cases j using Fin.cases with
  | zero => change b+1 < b+3;omega
  | succ j =>
    cases j using Fin.cases with
    | zero => change b < b+3;omega
    | succ i => exact (ha i.succ).trans (by omega)

lemma tail_args (s : Store) (a : Fin (n+1) → ℕ) :
    (args s a).tail = args s (fun i : Fin n => a i.succ) := by
  rw [← ofFn_get (args s a).tail]
  unfold args
  congr 1
  funext i
  simp

lemma input_step (s : Store) (a : Fin (n+1) → ℕ) (b : ℕ) :
    args s (inner a b) = s (b+1) ::ᵥ s b ::ᵥ (args s a).tail := by
  rw [tail_args]
  unfold args
  apply List.Vector.ext
  intro i
  cases i using Fin.cases with
  | zero => simp [inner]
  | succ j =>
    cases j using Fin.cases with
    | zero => rw [get_ofFn]; rfl
    | succ i => simp [inner]

def recBody (b : ℕ) (q : Stmt) : Stmt :=
  .seq q (.seq (.set b (.copy (b+3))) (.seq (.set (b+1) (.inc (b+1)))
    (.set (b+2) (.dec (b+2)))))

lemma rec_body_run (q : Stmt) (b : ℕ) (s t : Store) (h : Run q s t) (he : Same (b+3) s t) :
    ∃ u, Run (recBody b q) s u ∧ Same b s u ∧ u b = t (b+3) ∧
      u (b+1) = s (b+1)+1 ∧ u (b+2) = s (b+2)-1 := by
  refine ⟨_,.seq h (.seq (.set t _ _) (.seq (.set _ _ _) (.set _ _ _))),
    (he.weaken (by omega)).trans ((same_put _ _ le_rfl).trans
      ((same_put _ _ (by omega)).trans (same_put _ _ (by omega)))),?_,?_,?_⟩
  all_goals simp [Source.read,put,he _ (by omega : b+1 < b+3),
    he _ (by omega : b+2 < b+3)]

lemma rec_loop_run (f : List.Vector ℕ n → ℕ) (g : List.Vector ℕ (n+2) → ℕ)
    (a : Fin (n+1) → ℕ) (ha : ∀ i, a i < b) (q : Stmt)
    (hq : ∀ s, ∃ t, Run q s t ∧ Same (b+3) s t ∧ t (b+3) = g (args s (inner a b)))
    (s : Store) (r j : ℕ) (hr : s (b+2) = r) (hj : s (b+1) = j)
    (hy : s b = recVal f g (args s a).tail j) :
    ∃ u, Run (.loop (b+2) (recBody b q)) s u ∧ Same b s u ∧
      u b = recVal f g (args s a).tail (j+r) := by
  induction r generalizing s j with
  | zero => exact ⟨s,.stop hr,fun _ _ => rfl,hy⟩
  | succ r ih =>
    obtain ⟨t,ht,he,hv⟩ := hq s
    obtain ⟨u,hu,hs,h0,h1,h2⟩ := rec_body_run q b s t ht he
    rw [hr,Nat.add_sub_cancel] at h2
    rw [hj] at h1
    have hy' : u b = recVal f g (args u a).tail (j+1) := by
      rw [h0,hv,input_step,hj,hy,hs.args_eq a ha]
      rfl
    obtain ⟨w,hw,huw,hb⟩ := ih u (j+1) h2 h1 hy'
    rw [hs.args_eq a ha,show j+1+r=j+(r+1) by omega] at hb
    exact ⟨w,.more (by omega) hu hw,hs.trans huw,hb⟩

theorem builds_prec {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Builds f) (hg : Builds g) :
    Builds (fun v : List.Vector ℕ (n+1) => recVal f g v.tail v.head) := by
  intro a b ha
  obtain ⟨p,hp⟩ := hf (fun i => a i.succ) b (fun i => ha i.succ)
  obtain ⟨q,hq⟩ := hg (inner a b) (b+3) (inner_lt a ha)
  refine ⟨.seq p (.seq (.set (b+1) .zero) (.seq (.set (b+2) (.copy (a 0)))
    (.loop (b+2) (recBody b q)))),fun s => ?_⟩
  obtain ⟨t,ht,he,hv⟩ := hp s
  let u := put t (b+1) 0
  let w := put u (b+2) (u (a 0))
  have hs : Same b s w := he.trans ((same_put t 0 (by omega : b ≤ b+1)).trans
    (same_put u _ (by omega : b ≤ b+2)))
  have hr : w (b+2) = (args s a).head := by
    rw [← get_zero]
    simp only [w,put_at,args,get_ofFn]
    exact (same_put t 0 (by omega : b ≤ b+1) _ (ha 0)).trans (he _ (ha 0))
  have hj : w (b+1) = 0 := by simp [w,u,put,Function.update_apply]
  have hy : w b = recVal f g (args w a).tail 0 := by
    rw [hs.args_eq a ha,tail_args]
    simpa [w,u,put,Function.update_apply,recVal] using hv
  obtain ⟨z,hz,hw,hb⟩ := rec_loop_run f g a ha q hq w _ _ hr hj hy
  rw [hs.args_eq a ha,zero_add] at hb
  exact ⟨z,.seq ht (.seq (.set _ _ _) (.seq (.set _ _ _) hz)),hs.trans hw,hb⟩

/-- Effective register semantics for every mathematical primitive recursive map. -/
theorem builds {f : List.Vector ℕ n → ℕ} (h : Primrec f) : Builds f := by
  have h' := Nat.Primrec'.of_prim h
  clear h
  induction h' with
  | zero => exact builds_zero
  | succ => exact builds_succ
  | get i => exact builds_get i
  | comp g _ _ hf hg => exact builds_comp g hf hg
  | prec _ _ hf hg => exact builds_prec hf hg

end PU2.Register
