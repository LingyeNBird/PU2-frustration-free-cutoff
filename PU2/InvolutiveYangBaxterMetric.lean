module

public import PU2.InvolutiveYangBaxterStars

@[expose] public section


/-!
# A positive trace form for a possibly nonunitary involution

An unnormalized congruence average makes the generators unitary for a
new inner product. Positivity of the trace follows by expanding the same
average, with no appeal to a decomposition into simple representations.
-/
namespace PU2.YB

open Finset
open scoped Matrix ComplexOrder

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def metric (S : ℕ → Sq ι) : ℕ → Sq ι
  | 0 => 1
  | k+1 => ∑ j ∈ range (k+1), (drop S k j)ᴴ * metric S k * drop S k j

lemma metric_pos (S : ℕ → Sq ι) (k : ℕ) : (metric S k).PosDef := by
  induction k with
  | zero => exact Matrix.PosDef.one
  | succ k ih =>
    rw [metric,Finset.sum_range_succ,drop_self,Matrix.conjTranspose_one,one_mul,mul_one]
    exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_sum _
      (fun j _ => ih.posSemidef.conjTranspose_mul_mul_same _)) ih

lemma metric_trace (S : ℕ → Sq ι) (k : ℕ) (P : Sq ι) (hp : P.PosSemidef) :
    0 ≤ (P * metric S k).trace := by
  induction k generalizing P with
  | zero => rw [metric,mul_one]; exact hp.trace_nonneg
  | succ k ih =>
    rw [metric,Finset.mul_sum,Matrix.trace_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    let D := drop S k j
    change 0 ≤ (P * (Dᴴ * metric S k * D)).trace
    rw [← mul_assoc,Matrix.trace_mul_comm _ D,← mul_assoc,← mul_assoc]
    exact ih _ (hp.mul_mul_conjTranspose_same D)

variable {S : ℕ → Sq ι} {n k : ℕ}

lemma Relations.metric_invariant (h : Relations S n) (hk : k ≤ n)
    (i : ℕ) (hi : i+1 < k) : (S i)ᴴ * metric S k * S i = metric S k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    let f := fun A : Sq ι => Aᴴ * metric S k * A
    have hf (l : ℕ) (hl : l+1 < k) (A) : f (S l * A) = f A := by
      unfold f
      rw [Matrix.conjTranspose_mul,mul_assoc,mul_assoc,← mul_assoc (S l)ᴴ,
        ← mul_assoc ((S l)ᴴ * _),ih (by omega) l hl,mul_assoc]
    have he := h.sum_slide f hf (by omega) (show i < k by omega)
    simp only [metric,Finset.mul_sum,Finset.sum_mul]
    simpa only [f,Matrix.conjTranspose_mul,mul_assoc] using he

/-- The adjoint identity is kept in denominator-free form until taking a trace. -/
def Paired (H X Z : Sq ι) := Xᴴ * H = H * Z

namespace Paired

variable {H A B C D : Sq ι}

omit [DecidableEq ι] in
lemma mul (h : Paired H A B) (g : Paired H C D) : Paired H (A*C) (D*B) := by
  unfold Paired at *
  rw [Matrix.conjTranspose_mul,mul_assoc,h,← mul_assoc,g,mul_assoc]

lemma one (H : Sq ι) : Paired H 1 1 := by simp [Paired]

omit [DecidableEq ι] in
lemma sum {α : Type} (s : Finset α) (a b : α → Sq ι) (h : ∀ i ∈ s, Paired H (a i) (b i)) :
    Paired H (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  unfold Paired
  rw [Matrix.conjTranspose_sum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi)

lemma scale (h : Paired H A B) (z : ℂ) : Paired H (z • A) (star z • B) := by
  unfold Paired at *
  rw [Matrix.conjTranspose_smul,smul_mul_assoc,mul_smul_comm,h]

lemma trace (h : Paired (metric S n) A B) : 0 ≤ (B*A).trace := by
  have hp := metric_pos S n
  have he := metric_trace S n _ (hp.inv.posSemidef.mul_mul_conjTranspose_same A)
  have inv : (metric S n)⁻¹ * metric S n = 1 :=
    by let _ := hp.isUnit.invertible; simp
  unfold Paired at h
  rw [mul_assoc,h,← mul_assoc,mul_assoc A _ (metric S n),inv,mul_one,
    Matrix.trace_mul_comm] at he
  exact he

end Paired

namespace Relations

variable (h : Relations S n)
include h

lemma pair_slot (i : ℕ) (hi : i+1 < n) : Paired (metric S n) (S i) (S i) := by
  have he := congrArg (· * S i) (h.metric_invariant le_rfl i hi)
  rw [mul_assoc,h.square _ hi,mul_one] at he
  exact he

lemma pair_leaf (a : ℕ) (ha : a+1 < n) : Paired (metric S n) (leaf S a) (leaf S a) := by
  induction a with
  | zero => exact h.pair_slot 0 ha
  | succ a ih =>
    rw [leaf]
    have hp := h.pair_slot _ ha
    simpa only [mul_assoc] using (hp.mul (ih (by omega))).mul hp

lemma pair_stars (l : List ℕ) (hl : ∀ a ∈ l, a+1 < n) :
    Paired (metric S n) (stars S l) (stars S l.reverse) := by
  induction l with
  | nil => exact Paired.one _
  | cons a l ih =>
    rw [List.reverse_cons,stars_append,stars,stars,stars,one_mul]
    exact (ih (fun i hi => hl i (by simp [hi]))).mul (h.pair_leaf a (hl a (by simp)))

set_option maxHeartbeats 700000 in
/-- Trace positivity for an arbitrary finite linear combination of star words. -/
lemma star_gram {α : Type} (s : Finset α) (v : α → ℂ) (l : α → List ℕ)
    (hl : ∀ i ∈ s, ∀ a ∈ l i, a+1 < n) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, star (v i) * v j *
      (stars S (l i).reverse * stars S (l j)).trace := by
  have he := Paired.sum s (fun i => v i • stars S (l i))
    (fun i => star (v i) • stars S (l i).reverse)
    (fun i hi => (h.pair_stars _ (hl i hi)).scale _)
  have ht := he.trace
  rw [Finset.sum_mul,Matrix.trace_sum] at ht
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Matrix.trace_sum,
    Matrix.trace_smul,smul_eq_mul] at ht
  simpa only [mul_assoc,mul_left_comm] using ht

end Relations

end

end PU2.YB
