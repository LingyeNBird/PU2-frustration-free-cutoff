module

public import PU2.QuditBasic

@[expose] public section


/-!
# Checking linear identities at a single integer

A sparse integral form is evaluated at the powers of a large radix. Alongside
the value we keep a bound on the sum of the absolute values of its terms.
Below the radix, evaluation at zero remainder detects every coefficient,
including when terms are signed or repeated. All checks use exact integers.
-/
namespace PU2.Record18

abbrev Row := List (ℤ × ℕ)

def act (x : ℕ → ℂ) : Row → ℂ
  | [] => 0
  | (a,i) :: t => (a : ℂ) * x i + act x t

@[simp] lemma act_append (x : ℕ → ℂ) (r s : Row) :
    act x (r ++ s) = act x r + act x s := by
  induction r with
  | nil => simp [act]
  | cons a r ih =>
    rcases a with ⟨a,i⟩
    simp [act, ih, add_assoc]

def weight : Row → ℕ
  | [] => 0
  | (a,_) :: r => a.natAbs + weight r

def value (b : ℕ) : Row → ℤ
  | [] => 0
  | (a,i) :: r => a * (b : ℤ)^i + value b r

private def height : Row → ℕ
  | [] => 0
  | (_,i) :: r => max (i+1) (height r)

private def low : Row → ℤ
  | [] => 0
  | (a,0) :: r => a + low r
  | (_, _+1) :: r => low r

private def high : Row → Row
  | [] => []
  | (_,0) :: r => high r
  | (a,i+1) :: r => (a,i) :: high r

private lemma low_abs (r : Row) : (low r).natAbs ≤ weight r := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih =>
    rcases a with ⟨a, _|i⟩
    · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    · exact ih.trans (Nat.le_add_left _ _)

private lemma high_bound (r : Row) : weight (high r) ≤ weight r := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih =>
    rcases a with ⟨a, _|i⟩
    · exact ih.trans (Nat.le_add_left _ _)
    · exact Nat.add_le_add_left ih _

private lemma high_height (r : Row) : height (high r) ≤ height r - 1 := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih =>
    rcases a with ⟨a, _|i⟩ <;> simp only [high, height] <;> omega

private lemma value_split (b : ℕ) (r : Row) :
    value b r = low r + (b : ℤ) * value b (high r) := by
  induction r with
  | nil => simp [value, high, low]
  | cons a r ih =>
    rcases a with ⟨a, _|i⟩ <;>
      simp only [value, high, low, ih, pow_succ, pow_zero] <;> ring

private lemma act_split (x : ℕ → ℂ) (r : Row) :
    act x r = (low r : ℂ) * x 0 + act (fun i => x (i+1)) (high r) := by
  induction r with
  | nil => simp [act, high, low]
  | cons a r ih =>
    rcases a with ⟨a, _|i⟩ <;>
      simp only [act, high, low, ih, Int.cast_add] <;> ring

/-- Zero at a large enough integer implies zero on every complex assignment. -/
lemma radix_sound (b : ℕ) (r : Row) (h : value b r = 0) (ht : weight r < b)
    (x : ℕ → ℂ) : act x r = 0 := by
  suffices ∀ n, height r ≤ n → act x r = 0 from this _ le_rfl
  intro n
  induction n generalizing r x with
  | zero =>
    intro hn
    cases r with
    | nil => rfl
    | cons a r =>
      rcases a with ⟨a,i⟩
      simp [height] at hn
  | succ n ih =>
    intro hn
    have hb : (b : ℤ) ≠ 0 := by omega
    rw [value_split] at h
    have he : low r = -(b : ℤ) * value b (high r) := by linear_combination h
    have hsmall := (low_abs r).trans_lt ht
    have hhi : value b (high r) = 0 := by
      by_contra hne
      have hpos := Int.natAbs_pos.mpr hne
      rw [he, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at hsmall
      exact (Nat.not_lt.mpr (Nat.le_mul_of_pos_right b hpos)) hsmall
    have hlo : low r = 0 := by rw [he, hhi, mul_zero]
    rw [act_split, hlo, Int.cast_zero, zero_mul, zero_add]
    exact ih _ hhi ((high_bound r).trans_lt ht) _ (by have := high_height r; omega)

structure Code where
  val : ℤ
  cost : ℕ

namespace Code

def nil : Code := ⟨0,0⟩
def plus (p q : Code) : Code := ⟨p.val + q.val, p.cost + q.cost⟩
def times (a : ℤ) (p : Code) : Code := ⟨a * p.val, a.natAbs * p.cost⟩
def atom (k i : ℕ) : Code := ⟨((1 : ℕ) <<< (k*i) : ℕ), 1⟩
def check (k : ℕ) (p : Code) : Bool := p.val == 0 && decide (p.cost < 2^k)

/-- The existential row here is used only for the soundness proof. -/
def Rep (k : ℕ) (x : ℕ → ℂ) (p : Code) (w : ℂ) : Prop :=
  ∃ r : Row, value (2^k) r = p.val ∧ weight r = p.cost ∧ act x r = w

variable {k : ℕ} {x : ℕ → ℂ} {p q : Code} {u v : ℂ}

lemma Rep.sound (hp : Rep k x p u) (hcheck : check k p = true) : u = 0 := by
  obtain ⟨r, hv, hw, rfl⟩ := hp
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  exact radix_sound _ _ (hv.trans hcheck.1) (hw.trans_lt hcheck.2) _

lemma nil_rep (k : ℕ) (x : ℕ → ℂ) : Rep k x nil 0 :=
  ⟨[], rfl, rfl, rfl⟩

lemma atom_rep (k : ℕ) (x : ℕ → ℂ) (i : ℕ) : Rep k x (atom k i) (x i) := by
  refine ⟨[(1,i)], ?_, rfl, ?_⟩
  · simp [value, atom, Nat.shiftLeft_eq, pow_mul]
  · simp [act]

lemma Rep.plus (hp : Rep k x p u) (hq : Rep k x q v) :
    Rep k x (p.plus q) (u+v) := by
  obtain ⟨r, hr, er, rfl⟩ := hp
  obtain ⟨s, hs, es, rfl⟩ := hq
  refine ⟨r ++ s, ?_, ?_, act_append x r s⟩
  · simp only [Code.plus, ← hr, ← hs]
    clear hr er
    induction r with
    | nil => simp [value]
    | cons a r ih => rcases a with ⟨a,i⟩; simp [value, ih, add_assoc]
  · simp only [Code.plus, ← er, ← es]
    clear hr er
    induction r with
    | nil => simp [weight]
    | cons a r ih => rcases a with ⟨a,i⟩; simp [weight, ih, add_assoc]

lemma Rep.times (a : ℤ) (hp : Rep k x p u) : Rep k x (p.times a) (a*u) := by
  obtain ⟨r, hr, er, rfl⟩ := hp
  refine ⟨r.map (fun t => (a*t.1,t.2)), ?_⟩
  simp only [Code.times, ← hr, ← er]
  clear hr er
  induction r with
  | nil => simp [value, weight, act]
  | cons b r ih =>
    rcases b with ⟨b,i⟩
    simp only [List.map_cons, value, weight, act, ih.1, ih.2.1, ih.2.2,
      Int.cast_mul, Int.natAbs_mul, mul_add, mul_assoc, and_self]

/-- Linear combination of packed rows. -/
def dot (g : ℕ → Code) : Row → Code
  | [] => nil
  | (a,j) :: r => (times a (g j)).plus (dot g r)

lemma dot_rep (g : ℕ → Code) (y : ℕ → ℂ) (hg : ∀ i, Rep k x (g i) (y i))
    (r : Row) : Rep k x (dot g r) (act y r) := by
  induction r with
  | nil => exact nil_rep k x
  | cons a r ih =>
    rcases a with ⟨a,i⟩
    exact ((hg i).times a).plus ih

lemma row_rep (k : ℕ) (x : ℕ → ℂ) (r : Row) :
    Rep k x (dot (atom k) r) (act x r) :=
  dot_rep _ _ (atom_rep k x) r

end Code

/-- A form vanishes when every term reads a zero coordinate. -/
lemma act_vanish {x : ℕ → ℂ} {r : Row} (h : ∀ a ∈ r, x a.2 = 0) : act x r = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨a,i⟩
    rw [act, show x i = 0 from h _ List.mem_cons_self, mul_zero, zero_add]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma act_congr {x y : ℕ → ℂ} {r : Row} (h : ∀ a ∈ r, x a.2 = y a.2) :
    act x r = act y r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨a,i⟩
    rw [act, act, show x i = y i from h _ List.mem_cons_self]
    exact congrArg _ (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Index translation of a sparse row. -/
def move (s : ℕ) (r : Row) : Row := r.map (fun a => (a.1,s+a.2))

lemma act_move (s : ℕ) (r : Row) (x : ℕ → ℂ) :
    act x (move s r) = act (fun i => x (s+i)) r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨a,i⟩
    simp only [move, List.map_cons, act] at ih ⊢
    rw [ih]

end PU2.Record18
