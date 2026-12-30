module

public import PU2.InvolutiveYangBaxterSeries
public import PU2.InvolutiveYangBaxterHankel

@[expose] public section


/-!
# Isolating a reciprocal root of a terminating series

Interpolation is on distinct values, summation is with multiplicities.
The interpolation set also contains the conjugates, so no separate
lemma about conjugation invariance of a multiset is necessary.
-/
namespace PU2.YB

open Finset Polynomial

noncomputable section

variable {m : ℕ}

lemma poly_eval_fin (P : ℂ[X]) (x : ℂ) :
    P.eval x = ∑ i : Fin (P.natDegree+1), P.coeff i.val * x^i.val := by
  rw [eval_eq_sum_range,← Fin.sum_univ_eq_sum_range]

lemma Hankel.polynomial {p : ℕ → ℂ} (hp : Hankel p) (a : Fin m → ℂ)
    (ha : ∀ k, p k = -∑ i, a i^(k+1)) (P : ℂ[X]) :
    (∑ i, (a i * star (P.eval (star (a i))) * P.eval (a i)).re) ≤ 0 := by
  let r := P.natDegree+1
  let z := fun i : Fin r => P.coeff i.val
  have he (i j : Fin r) : star (z i) * z j * p (i.val+j.val) =
      -∑ k, a k * star (z i * (star (a k))^i.val) * (z j * a k^j.val) := by
    rw [ha,mul_neg,Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [pow_add,pow_one,star_mul,star_pow,star_star]
    ring
  have hf : (∑ i, ∑ j, star (z i) * z j * p (i.val+j.val)) =
      -∑ k, a k * star (P.eval (star (a k))) * P.eval (a k) := by
    simp only [he,Finset.sum_neg_distrib]
    congr 1
    conv_lhs =>
      enter [2,i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [poly_eval_fin,poly_eval_fin,star_sum]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  have hn := hp r z
  rw [hf,Complex.neg_re,Complex.re_sum] at hn
  exact neg_nonneg.mp hn

def isolate (s : Finset ℂ) (a : ℂ) : ℂ[X] :=
  ∏ b ∈ s.erase a, (X-C b)*C (a-b)⁻¹

lemma isolate_eval (s : Finset ℂ) (a x : ℂ) (hx : x ∈ s) :
    (isolate s a).eval x = if x=a then 1 else 0 := by
  simp only [isolate,eval_prod,eval_mul,eval_sub,eval_X,eval_C]
  by_cases he : x = a
  · subst x
    rw [ite_eq_left rfl]
    exact Finset.prod_eq_one (fun b hb =>
      mul_inv_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm))
  rw [ite_eq_right he]
  exact Finset.prod_eq_zero (mem_erase.mpr ⟨he,hx⟩) (by simp)

lemma Hankel.no_bad {p : ℕ → ℂ} (hp : Hankel p) (a : Fin m → ℂ)
    (ha : ∀ k, p k = -∑ i, a i^(k+1)) (i : Fin m)
    (hn : a i ≠ 0) : star (a i) = a i ∧ (a i).re ≤ 0 := by
  let s := univ.image a ∪ univ.image (fun j => star (a j))
  have hm (j) : a j ∈ s := mem_union_left _ (mem_image_of_mem a (mem_univ j))
  have hm' (j) : star (a j) ∈ s :=
    mem_union_right _ (mem_image_of_mem (fun t => star (a t)) (mem_univ j))
  have abs (x : ℂ) (hx : x ≠ 0) : 0 < (x * star x).re := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hx
  have hr : star (a i) = a i := by
    by_contra hne
    let P := C (star (a i)) * isolate s (a i) + isolate s (star (a i))
    let w := fun x : ℂ => (x * star (P.eval (star x)) * P.eval x).re
    have hv : P.eval (a i) = star (a i) := by
      unfold P
      rw [eval_add,eval_mul,eval_C,isolate_eval _ _ _ (hm i),isolate_eval _ _ _ (hm i),
        ite_eq_left rfl,ite_eq_right (Ne.symm hne),mul_one,add_zero]
    have hc : P.eval (star (a i)) = 1 := by
      unfold P
      rw [eval_add,eval_mul,eval_C,isolate_eval _ _ _ (hm' i),isolate_eval _ _ _ (hm' i),
        ite_eq_right hne,ite_eq_left rfl,mul_zero,zero_add]
    have hw : 0 < w (a i) := by
      unfold w
      rw [hv,hc,star_one,mul_one]
      exact abs _ hn
    apply not_lt_of_ge (hp.polynomial a ha P)
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,hw⟩
    by_cases he : a j = a i
    · rw [he];exact hw.le
    by_cases he' : a j = star (a i)
    · rw [he',star_star,hv,hc,star_star,mul_one,mul_comm]
      exact (abs _ hn).le
    have hz : P.eval (a j) = 0 := by
      unfold P
      rw [eval_add,eval_mul,isolate_eval _ _ _ (hm j),isolate_eval _ _ _ (hm j),
        ite_eq_right he,ite_eq_right he',mul_zero,zero_add]
    rw [hz,mul_zero,Complex.zero_re]
  refine ⟨hr,?_⟩
  by_contra! hpos
  let P := isolate s (a i)
  have hw : 0 < (a i * star (P.eval (star (a i))) * P.eval (a i)).re := by
    unfold P
    rw [hr,isolate_eval _ _ _ (hm i),ite_eq_left rfl,star_one,mul_one,mul_one]
    exact hpos
  apply not_lt_of_ge (hp.polynomial a ha P)
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,hw⟩
  by_cases he : a j = a i
  · rw [he];exact hw.le
  · have hz : P.eval (a j) = 0 := by simp [P,isolate_eval s _ _ (hm j),he]
    rw [hz,mul_zero,Complex.zero_re]

lemma positive_factors {g : ℕ → ℕ} {p : ℕ → ℂ} (hg : g 0 = 1)
    (hp : Newton (fun k => g k) p) (hn : Hankel p) (hm : g m ≠ 0)
    (hz : ∀ k > m, g k = 0) :
    ∃ a : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (g m : ℝ) = ∏ i, a i ∧
      (g 1 : ℝ) = ∑ i, a i ∧
      2 * (g 2 : ℝ) + ∑ i, a i^2 = (g 1 : ℝ)^2 := by
  obtain ⟨b,hb,he,hf⟩ := finite_newton (fun k => (g k : ℂ)) p (by simp [hg]) hp m
    (by exact_mod_cast hm) (fun k hk => by simp [hz k hk])
  let a := fun i => -(b i).re
  have good (i) := hn.no_bad b hf i (hb i)
  have ha (i) : (a i : ℂ) = -b i := by
    have hi := congrArg Complex.im (good i).1
    simp at hi
    apply Complex.ext
    · simp [a]
    · simp;linarith
  have h1 : (g 1 : ℂ) = p 0 := by simpa [convAt,hg] using hp 0
  have h2 : 2 * (g 2 : ℂ) = p 1 + g 1 * p 0 := by
    rw [← (one_add_one_eq_two : (1:ℂ)+1=2)]
    simpa [convAt,hg,Finset.sum_range_succ] using hp 1
  refine ⟨a,fun i => neg_nonneg.mpr (good i).2,?_,?_,?_⟩
  · apply Complex.ofReal_injective
    simp only [Complex.ofReal_natCast,Complex.ofReal_prod,ha,he]
  · apply Complex.ofReal_injective
    simp [Complex.ofReal_sum,ha,h1,hf]
  · apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_pow,ha,neg_sq]
    rw [h2,← h1,hf 1]
    ring

lemma last_live_bound {g : ℕ → ℕ} {p : ℕ → ℂ} (hg : g 0 = 1)
    (hp : Newton (fun k => g k) p) (hn : Hankel p) (hm : g m ≠ 0)
    (hz : ∀ k > m, g k = 0) :
    m ≤ g 1 ∧ 2 * g 2 + g 1 ≤ (g 1)^2 := by
  obtain ⟨a,ha,he,h1,h2⟩ := positive_factors hg hp hn hm hz
  have he' : 1 ≤ Real.exp ((g 1 : ℝ) - m) := by
    have hprod : (∏ i, a i) ≤ ∏ i, Real.exp (a i - 1) := by
      have aux (s : Finset (Fin m)) :
          (∏ i ∈ s, a i) ≤ ∏ i ∈ s, Real.exp (a i - 1) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [prod_insert hi,prod_insert hi]
          exact mul_le_mul (by simpa using Real.add_one_le_exp (a i - 1)) ih
            (prod_nonneg (fun j _ => ha j)) (Real.exp_pos _).le
      exact aux _
    rw [← Real.exp_sum,Finset.sum_sub_distrib,← h1,← he] at hprod
    simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hprod
    exact le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) hprod
  have hle := sub_nonneg.mp (Real.one_le_exp_iff.mp he')
  have hsq : 2 * (∑ i, a i) ≤ ∑ i, (a i^2+1) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - 1)]
  rw [← h1,Finset.sum_add_distrib] at hsq
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsq
  have hb : 2 * (g 2 : ℝ) + g 1 ≤ (g 1 : ℝ)^2 := by linarith
  exact ⟨by exact_mod_cast hle, by exact_mod_cast hb⟩

end

end PU2.YB
