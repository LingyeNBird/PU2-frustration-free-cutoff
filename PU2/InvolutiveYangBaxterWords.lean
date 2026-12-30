module

public import PU2.QuditBasic
public import Mathlib.Tactic.NoncommRing

@[expose] public section


/-!
# Adjacent involutions and their coset words

Generator i exchanges the zero-based positions i and i+1. The word
`drop s k j` moves position j to k, on a prefix of k+1 sites. No group
presentation or classification of representations is used.
-/
namespace PU2.YB

open Finset

noncomputable section

variable {R : Type*} [Monoid R]

structure Relations (s : ℕ → R) (n : ℕ) : Prop where
  square : ∀ i, i+1 < n → s i * s i = 1
  far : ∀ i j, i+1 < j → j+1 < n → s i * s j = s j * s i
  braid : ∀ i, i+2 < n → s i * s (i+1) * s i = s (i+1) * s i * s (i+1)

/-- Descending prefix word, empty at or beyond the last index. -/
def drop (s : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 1
  | k+1, j => if j ≤ k then s k * drop s k j else 1

/-- Increasing suffix word, starting at i and stopping just before i+r. -/
def rise (s : ℕ → R) (i : ℕ) : ℕ → R
  | 0 => 1
  | r+1 => s i * rise s (i+1) r

variable {s : ℕ → R} {n k j i : ℕ}

@[simp] lemma drop_self (s : ℕ → R) (k : ℕ) : drop s k k = 1 := by
  cases k <;> simp [drop]

lemma drop_step (s : ℕ → R) (hj : j ≤ k) :
    drop s (k+1) j = s k * drop s k j := ite_eq_left hj

lemma drop_append (s : ℕ → R) (hj : j < k) :
    drop s k j = drop s k (j+1) * s j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [drop_step s (by omega : j ≤ k)]
    by_cases he : j = k
    · subst j; simp
    · rw [drop_step s (by omega : j+1 ≤ k),ih (by omega),mul_assoc]

lemma rise_snoc (s : ℕ → R) (i r : ℕ) :
    rise s i (r+1) = rise s i r * s (i+r) := by
  induction r generalizing i with
  | zero => simp [rise]
  | succ r ih =>
    rw [rise,ih,rise,mul_assoc,show i+1+r=i+(r+1) by omega]

namespace Relations

variable (h : Relations s n)
include h

lemma shorter {m : ℕ} (hm : m ≤ n) : Relations s m :=
  ⟨fun i hi => h.square i (hi.trans_le hm),
   fun i j hij hj => h.far i j hij (hj.trans_le hm),
   fun i hi => h.braid i (hi.trans_le hm)⟩

lemma drop_further (hk : k < i) (hi : i+1 < n) (j : ℕ) :
    drop s k j * s i = s i * drop s k j := by
  induction k with
  | zero => simp [drop]
  | succ k ih =>
    by_cases he : j ≤ k
    · rw [drop_step s he,mul_assoc,ih (by omega),← mul_assoc,h.far k i hk hi,mul_assoc]
    · simp [drop,he]

lemma drop_before (hk : k < n) (hij : i+1 < j) :
    drop s k j * s i = s i * drop s k j := by
  induction k with
  | zero => simp [drop]
  | succ k ih =>
    by_cases he : j ≤ k
    · rw [drop_step s he,mul_assoc,ih (by omega),← mul_assoc,← h.far i k (by omega) hk,mul_assoc]
    · simp [drop,he]

lemma drop_after (hk : k < n) (hj : j ≤ i) (hi : i+1 < k) :
    drop s k j * s (i+1) = s i * drop s k j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [drop_step s (by omega : j ≤ k),mul_assoc]
    by_cases he : k = i+1
    · subst k
      rw [drop_step s hj,mul_assoc,h.drop_further (by omega : i < i+1) hk j,
        ← mul_assoc,← mul_assoc,← mul_assoc,← h.braid i hk]
      simp only [mul_assoc]
    · rw [ih (by omega) (by omega),← mul_assoc,← h.far i k (by omega) hk,mul_assoc]

lemma drop_cancel (hk : k < n) (hi : i < k) :
    drop s k i * s i = drop s k (i+1) := by
  rw [drop_append _ hi,mul_assoc,h.square i (by omega),mul_one]

lemma drop_rise {r : ℕ} (hi : i+r < n) :
    drop s (i+r) i * rise s i r = 1 := by
  induction r generalizing i with
  | zero => simp [rise]
  | succ r ih =>
    rw [drop_append _ (by omega : i < i+(r+1)),rise,mul_assoc,← mul_assoc (s i),
      h.square i (by omega),one_mul,show i+(r+1)=i+1+r by omega,ih (by omega)]

lemma rise_drop {r : ℕ} (hi : i+r < n) :
    rise s i r * drop s (i+r) i = 1 := by
  induction r generalizing i with
  | zero => simp [rise]
  | succ r ih =>
    rw [drop_append _ (by omega : i < i+(r+1)),rise,mul_assoc,← mul_assoc (rise _ _ _),
      show i+(r+1)=i+1+r by omega,ih (by omega),one_mul,h.square i (by omega)]

lemma drop_comm_rise {r : ℕ} (hk : k < i) (hi : i+r < n) (j : ℕ) :
    drop s k j * rise s i r = rise s i r * drop s k j := by
  induction r generalizing i with
  | zero => simp [rise]
  | succ r ih =>
    rw [rise,← mul_assoc,h.drop_further hk (by omega),mul_assoc,ih (by omega) (by omega),mul_assoc]

/-- Apply any left-invariant test after multiplying the descending words
on the right. This will be used both for a projector and for a metric. -/
lemma slide {B : Type*} (f : R → B)
    (hf : ∀ l, l+1 < k → ∀ x, f (s l * x) = f x)
    (hk : k < n) (hi : i < k) (j : ℕ) (hjle : j ≤ k) :
    f (drop s k j * s i) = f (drop s k (Equiv.swap i (i+1) j)) := by
  by_cases hj : j = i
  · subst j
    rw [Equiv.swap_apply_left,h.drop_cancel hk hi]
  by_cases hj' : j = i+1
  · subst j
    rw [Equiv.swap_apply_right,← drop_append s hi]
  rw [Equiv.swap_apply_of_ne_of_ne hj hj']
  by_cases hlt : i+1 < j
  · rw [h.drop_before hk hlt,hf i (by omega)]
  · cases i with
    | zero => omega
    | succ i => rw [h.drop_after hk (by omega : j ≤ i) hi,hf i hi]

lemma sum_slide {B : Type*} [AddCommMonoid B] (f : R → B)
    (hf : ∀ l, l+1 < k → ∀ x, f (s l * x) = f x)
    (hk : k < n) (hi : i < k) :
    ∑ j ∈ range (k+1), f (drop s k j * s i) = ∑ j ∈ range (k+1), f (drop s k j) := by
  refine Finset.sum_equiv (Equiv.swap i (i+1)) (fun j => ?_) fun j hj =>
    h.slide f hf hk hi j (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [mem_range]
  by_cases hj : j = i
  · subst j;rw [Equiv.swap_apply_left];omega
  by_cases hj' : j = i+1
  · subst j;rw [Equiv.swap_apply_right];omega
  rw [Equiv.swap_apply_of_ne_of_ne hj hj']

end Relations

section Matrices

open scoped Matrix

abbrev Sq (ι : Type) := Matrix ι ι ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ → Sq ι}

/-- Symmetrizer in an arbitrary ambient space. -/
def avg (S : ℕ → Sq ι) : ℕ → Sq ι
  | 0 => 1
  | k+1 => ((k:ℂ)+1)⁻¹ • ∑ j ∈ range (k+1), avg S k * drop S k j

lemma avg_succ_mul (S : ℕ → Sq ι) (k : ℕ) :
    ((k:ℂ)+1) • avg S (k+1) = ∑ j ∈ range (k+1), avg S k * drop S k j := by
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [avg,smul_inv_smul₀ hn]

lemma avg_one (S : ℕ → Sq ι) : avg S 1 = 1 := by
  simp [avg,drop]

lemma drop_fixed {κ : Type} (X : Matrix ι κ ℂ) (hk : ∀ l, l < k → S l * X = X)
    (j : ℕ) : drop S k j * X = X := by
  induction k with
  | zero => simp [drop]
  | succ k ih =>
    by_cases he : j ≤ k
    · rw [drop_step S he,Matrix.mul_assoc,ih (fun l hl => hk l (by omega)),hk k (by omega)]
    · simp [drop,he]

lemma avg_fixed {κ : Type} (X : Matrix ι κ ℂ) (hk : ∀ l, l+1 < k → S l * X = X) :
    avg S k * X = X := by
  induction k with
  | zero => simp [avg]
  | succ k ih =>
    have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    have he (j : ℕ) : avg S k * drop S k j * X = X := by
      rw [Matrix.mul_assoc,drop_fixed X (fun l hl => hk l (by omega)),ih (fun l hl => hk l (by omega))]
    rw [avg,Matrix.smul_mul,Matrix.sum_mul]
    simp only [he,sum_const,card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_add,Nat.cast_one,inv_smul_smul₀ hn]

lemma Relations.avg_right (h : Relations S n) (hk : k ≤ n) (hi : i+1 < k) :
    avg S k * S i = avg S k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    let f := fun A => avg S k * A
    have hf (l) (hl : l+1 < k) (x) : f (S l * x) = f x := by
      unfold f
      rw [← mul_assoc,ih (by omega) hl]
    have hh := h.sum_slide f hf (by omega) (show i < k by omega)
    rw [avg,smul_mul_assoc,Finset.sum_mul]
    simp only [mul_assoc]
    exact congrArg (((k:ℂ)+1)⁻¹ • ·) hh

lemma Relations.transpose (h : Relations S n) : Relations (fun i => (S i)ᵀ) n := by
  constructor
  · intro i hi
    rw [← Matrix.transpose_mul,h.square i hi,Matrix.transpose_one]
  · intro i j hij hj
    rw [← Matrix.transpose_mul,← Matrix.transpose_mul,h.far i j hij hj]
  · intro i hi
    simp only [← Matrix.transpose_mul,← mul_assoc,h.braid i hi]

lemma Relations.avg_left (h : Relations S n) (hk : k ≤ n) (hi : i+1 < k) :
    S i * avg S k = avg S k := by
  let t := fun l => (S l)ᵀ
  have he (l) (hl : l+1 < k) : S l * (avg t k)ᵀ = (avg t k)ᵀ := by
    simpa [t] using congrArg Matrix.transpose (h.transpose.avg_right hk hl)
  have hf (l) (hl : l+1 < k) : t l * (avg S k)ᵀ = (avg S k)ᵀ := by
    simpa [t] using congrArg Matrix.transpose (h.avg_right hk hl)
  have eq : avg S k = (avg t k)ᵀ := by
    have e1 := avg_fixed _ he
    have e2 := congrArg Matrix.transpose (avg_fixed _ hf)
    rw [Matrix.transpose_mul,Matrix.transpose_transpose] at e2
    exact e2.symm.trans e1
  rw [eq,he i hi]

lemma Relations.avg_idem (h : Relations S n) (hk : k ≤ n) :
    avg S k * avg S k = avg S k :=
  avg_fixed _ (fun _ hl => h.avg_left hk hl)

lemma Relations.avg_fixed_iff (h : Relations S n) (hk : k ≤ n) (v : ι → ℂ) :
    avg S k *ᵥ v = v ↔ ∀ i, i+1 < k → S i *ᵥ v = v := by
  constructor
  · intro hv i hi
    rw [← hv,Matrix.mulVec_mulVec,h.avg_left hk hi]
  · intro hv
    let X : Matrix ι Unit ℂ := Matrix.of (fun i _ => v i)
    have he : avg S k * X = X := by
      apply avg_fixed
      intro i hi
      ext j _
      exact congrFun (hv i hi) j
    exact funext fun j => congrFun (congrFun he j) ()

end Matrices

end

end PU2.YB
