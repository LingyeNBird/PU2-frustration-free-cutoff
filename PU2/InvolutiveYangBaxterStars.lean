module

public import PU2.InvolutiveYangBaxterWords
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section


/-!
# Products of distinct star transpositions

A single conjugation interchanges neighboring leaf labels. Sliding the
next label down to the first unused index turns a word on distinct leaves
into the ascending adjacent word under the trace.
-/
namespace PU2.YB

noncomputable section

section Abstract

variable {R : Type*} [Monoid R] {s : ℕ → R} {n : ℕ}

/-- Leaf a refers to the physical position a+1. The central position is 0. -/
def leaf (s : ℕ → R) : ℕ → R
  | 0 => s 0
  | k+1 => s (k+1) * leaf s k * s (k+1)

/-- The list is read from the right end of the matrix product. -/
def stars (s : ℕ → R) : List ℕ → R
  | [] => 1
  | i::l => stars s l * leaf s i

lemma stars_append (s : ℕ → R) (l t : List ℕ) :
    stars s (l++t) = stars s t * stars s l := by
  induction l with
  | nil => simp [stars]
  | cons a l ih => simp [stars,ih,mul_assoc]

namespace Relations

variable (h : Relations s n)
include h

lemma commute_rise {a b : ℕ} (ha : a < b) (hb : b+1 < n) :
    s b * rise s 0 a = rise s 0 a * s b := by
  induction a with
  | zero => simp [rise]
  | succ a ih =>
    rw [rise_snoc,zero_add,← mul_assoc,ih (by omega),mul_assoc,← h.far a b ha hb,mul_assoc]

lemma leaf_formula (a : ℕ) (ha : a+1 < n) :
    leaf s a = rise s 0 a * s a * drop s a 0 := by
  induction a with
  | zero => simp [leaf,rise,drop]
  | succ a ih =>
    rw [leaf,ih (by omega),rise_snoc,zero_add,drop_step s (Nat.zero_le a)]
    have hc := h.commute_rise (Nat.lt_succ_self a) ha
    have hd := h.drop_further (Nat.lt_succ_self a) ha 0
    simp only [mul_assoc]
    rw [hd,← mul_assoc (s (a+1)),hc]
    simp only [mul_assoc]
    rw [← mul_assoc (s (a+1)) (s a) (s (a+1) * _),
      ← mul_assoc (s (a+1) * s a) (s (a+1)),← h.braid a ha]
    simp only [mul_assoc]

lemma leaf_rise (a : ℕ) (ha : a+1 < n) :
    leaf s a * rise s 0 a = rise s 0 (a+1) := by
  have hcancel : drop s a 0 * rise s 0 a = 1 := by
    simpa using h.drop_rise (i := 0) (r := a) (by omega)
  rw [h.leaf_formula a ha,mul_assoc,hcancel,mul_one,rise_snoc,zero_add]

lemma leaf_far {a b : ℕ} (ha : a+1 < b) (hb : b+1 < n) :
    s b * leaf s a = leaf s a * s b := by
  rw [h.leaf_formula _ (by omega)]
  have hlt : a < b := by omega
  rw [mul_assoc,mul_assoc,← mul_assoc (s b),h.commute_rise hlt hb,
    mul_assoc,← mul_assoc (s b),← h.far a b ha hb,mul_assoc,← h.drop_further hlt hb]
  simp only [mul_assoc]

lemma leaf_before {i a : ℕ} (hi : i+1 < a) (ha : a+1 < n) :
    s (i+1) * leaf s a = leaf s a * s (i+1) := by
  have hd := h.drop_after (by omega : a < n) (Nat.zero_le i) hi
  have hd1 : drop s a 0 * rise s 0 a = 1 := by
    simpa using h.drop_rise (i := 0) (r := a) (by omega)
  have hd2 : rise s 0 a * drop s a 0 = 1 := by
    simpa using h.rise_drop (i := 0) (r := a) (by omega)
  have hr : s (i+1) * rise s 0 a = rise s 0 a * s i := by
    calc
      _ = (rise s 0 a * drop s a 0) * (s (i+1) * rise s 0 a) := by rw [hd2,one_mul]
      _ = _ := by rw [mul_assoc,← mul_assoc (drop _ _ _),hd,
        mul_assoc (s i),hd1,mul_one]
  rw [h.leaf_formula a ha,← mul_assoc,← mul_assoc,hr,mul_assoc (rise _ _ _) (s i),h.far i a hi ha]
  simp only [mul_assoc,hd]

lemma leaf_swap (i a : ℕ) (hi : i+2 < n) (ha : a+1 < n) :
    s (i+1) * leaf s a = leaf s (Equiv.swap i (i+1) a) * s (i+1) := by
  by_cases e : a = i
  · subst a
    rw [Equiv.swap_apply_left,leaf,mul_assoc,h.square _ hi,mul_one]
  by_cases e' : a = i+1
  · subst a
    rw [Equiv.swap_apply_right,leaf,← mul_assoc,← mul_assoc,h.square _ hi,one_mul]
  rw [Equiv.swap_apply_of_ne_of_ne e e']
  by_cases he : i+1 < a
  · exact h.leaf_before he ha
  · exact h.leaf_far (by omega) hi

lemma stars_swap (i : ℕ) (hi : i+2 < n) (l : List ℕ) (hl : ∀ a ∈ l, a+1 < n) :
    s (i+1) * stars s l = stars s (l.map (Equiv.swap i (i+1))) * s (i+1) := by
  induction l with
  | nil => simp [stars]
  | cons a l ih =>
    rw [stars,List.map_cons,stars,← mul_assoc,ih (fun x hx => hl x (by simp [hx])),
      mul_assoc,h.leaf_swap i a hi (hl _ (by simp)),mul_assoc]

lemma leaf_sq (a : ℕ) (ha : a+1 < n) : leaf s a * leaf s a = 1 := by
  induction a with
  | zero => exact h.square 0 ha
  | succ a ih =>
    rw [leaf,← mul_assoc,← mul_assoc,mul_assoc _ (s (a+1)) (s (a+1)),h.square _ ha,mul_one,
      mul_assoc (s _) (leaf _ _) (leaf _ _),ih (by omega),mul_one,h.square _ ha]

lemma cancel_stars (l : List ℕ) (hL : ∀ a ∈ l, a+1 < n) :
    stars s l.reverse * stars s l = 1 := by
  induction l with
  | nil => simp [stars]
  | cons a l ih =>
    rw [List.reverse_cons,stars_append,stars,stars,stars,one_mul,mul_assoc,
      ← mul_assoc (stars _ _),ih (fun x hx => hL x (by simp [hx])),one_mul,
      h.leaf_sq a (hL a (by simp))]

end Relations

end Abstract

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ → Sq ι} {n : ℕ}

namespace Relations

variable (h : Relations S n)
include h

lemma slide_trace (k i : ℕ) (hk : k ≤ i) (hi : i+2 < n)
    (l : List ℕ) (hl : ∀ a ∈ l, a+1 < n) :
    (stars S l * rise S 0 k).trace =
      (stars S (l.map (Equiv.swap i (i+1))) * rise S 0 k).trace := by
  let t := S (i+1)
  have ht : t*t=1 := h.square _ hi
  calc
    _ = ((t*t)*(stars S l * rise S 0 k)).trace := by rw [ht,one_mul]
    _ = _ := by
      rw [mul_assoc,Matrix.trace_mul_comm t]
      unfold t
      rw [← mul_assoc,h.stars_swap i hi l hl,mul_assoc _ (S _),
        h.commute_rise (by omega : k < i+1) hi,mul_assoc,mul_assoc,h.square _ hi,
        mul_one]

lemma move_head (k a : ℕ) (l : List ℕ)
    (hn : (a::l).Nodup) (hb : ∀ x ∈ a::l, k ≤ x ∧ x+1 < n) :
    ∃ u : List ℕ, u.length = l.length ∧ u.Nodup ∧ (∀ x ∈ u, k+1 ≤ x ∧ x+1 < n) ∧
      (stars S (a::l) * rise S 0 k).trace = (stars S u * rise S 0 (k+1)).trace := by
  induction a using Nat.strong_induction_on generalizing l with
  | ind a ih =>
    have ha := hb _ (List.mem_cons_self ..)
    by_cases he : a = k
    · subst a
      refine ⟨l,rfl,(List.nodup_cons.mp hn).2,?_,?_⟩
      · intro x hx
        have h1 := hb x (List.mem_cons_of_mem _ hx)
        have hn' : x ≠ k := fun e => (List.nodup_cons.mp hn).1 (e ▸ hx)
        exact ⟨by omega,h1.2⟩
      · rw [stars,mul_assoc,h.leaf_rise _ ha.2]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    let e := Equiv.swap i (i+1)
    have heq : ((i+1)::l).map e = i :: l.map e := by simp [e]
    have hs := h.slide_trace k i (by omega) ha.2 ((i+1)::l) (fun x hx => (hb x hx).2)
    change _ = (stars S (((i+1)::l).map e) * _).trace at hs
    rw [heq] at hs
    have hn' : (i :: l.map e).Nodup := heq ▸ hn.map e.injective
    have hb' : ∀ x ∈ i :: l.map e, k ≤ x ∧ x+1 < n := by
      intro x hx
      rw [← heq] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hy' := hb y hy
      by_cases h1 : y = i
      · subst y; simp [e];omega
      by_cases h2 : y = i+1
      · subst y; simp [e];omega
      rw [show e y = y from Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hy'
    obtain ⟨u,hu,hnd,hub,ht⟩ := ih i (by omega) _ hn' hb'
    exact ⟨u,hu.trans (List.length_map _),hnd,hub,hs.trans ht⟩

lemma stars_tail_trace (k : ℕ) (l : List ℕ) (hn : l.Nodup)
    (hb : ∀ x ∈ l, k ≤ x ∧ x+1 < n) :
    (stars S l * rise S 0 k).trace = (rise S 0 (k+l.length)).trace := by
  suffices aux : ∀ t (u : List ℕ), u.length = t → ∀ b : ℕ, u.Nodup →
      (∀ x ∈ u, b ≤ x ∧ x+1 < n) →
      (stars S u * rise S 0 b).trace = (rise S 0 (b+t)).trace from
    aux _ l rfl k hn hb
  intro t
  induction t with
  | zero =>
    intro u hu b _ _
    simp [List.length_eq_zero_iff.mp hu,stars]
  | succ t ih =>
    rintro (_|⟨a,u⟩) hu b hnd hub
    · contradiction
    have hlen : u.length = t := Nat.succ.inj hu
    obtain ⟨w,hw,hwn,hwb,ht⟩ := h.move_head b a u hnd hub
    rw [ht,ih w (hw.trans hlen) _ hwn hwb,show b+1+t=b+(t+1) by omega]

lemma stars_trace (l : List ℕ) (hn : l.Nodup) (hb : ∀ x ∈ l, x+1 < n) :
    (stars S l).trace = (rise S 0 l.length).trace := by
  simpa [rise] using h.stars_tail_trace 0 l hn (fun x hx => ⟨Nat.zero_le x,hb x hx⟩)

end Relations

end

end PU2.YB
