module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Terminating Hilbert series and reciprocal roots

The recurrence is handled by finite coefficient sums. Factoring off
one linear polynomial subtracts one power sequence from the moments.
-/
namespace PU2.YB

open Polynomial Finset

noncomputable section

def convAt (g p : ℕ → ℂ) (k : ℕ) := ∑ i ∈ range (k+1), g i * p (k-i)

def Newton (g p : ℕ → ℂ) := ∀ k : ℕ, ((k:ℂ)+1) * g (k+1) = convAt g p k

lemma Newton.unique {g p q : ℕ → ℂ} (hg : g 0 = 1)
    (hp : Newton g p) (hq : Newton g q) : p = q := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have he := (hp k).symm.trans (hq k)
    rw [convAt,convAt,sum_range_succ',sum_range_succ',hg,one_mul,one_mul,
      Nat.sub_zero] at he
    have hs : ∑ i ∈ range k, g (i+1) * p (k-(i+1)) = ∑ i ∈ range k, g (i+1) * q (k-(i+1)) := by
      apply sum_congr rfl
      intro i hi
      rw [ih _ (by have := mem_range.mp hi; omega : k-(i+1) < k)]
    rwa [hs,add_right_inj] at he

lemma conv_sub (g p q : ℕ → ℂ) (k) :
    convAt g (fun i => p i - q i) k = convAt g p k - convAt g q k := by
  simp only [convAt,mul_sub,sum_sub_distrib]

/-- Remove the factor with constant coefficient 1 and top coefficient -a. -/
def attach (a : ℂ) (G : ℂ[X]) := (1 - C a * X) * G

@[simp] lemma attach_zero (a : ℂ) (G : ℂ[X]) : (attach a G).coeff 0 = G.coeff 0 := by
  simp [attach]

lemma attach_succ (a : ℂ) (G : ℂ[X]) (k : ℕ) :
    (attach a G).coeff (k+1) = G.coeff (k+1) - a * G.coeff k := by
  rw [attach,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul]

lemma conv_attach (a : ℂ) (G : ℂ[X]) (p : ℕ → ℂ) (k : ℕ) :
    convAt (attach a G).coeff p (k+1) =
      convAt G.coeff p (k+1) - a * convAt G.coeff p k := by
  unfold convAt
  rw [sum_range_succ',sum_range_succ' (fun i => G.coeff i * p (k+1-i))]
  simp only [attach_zero,attach_succ,sub_mul,sum_sub_distrib,Nat.succ_sub_succ_eq_sub,
    Finset.mul_sum,mul_assoc]
  ring

lemma conv_geometric (G : ℂ[X]) (a : ℂ) (k : ℕ) :
    convAt (attach a G).coeff (fun i => a^(i+1)) k = a * G.coeff k := by
  induction k with
  | zero => simp [convAt,mul_comm]
  | succ k ih =>
    unfold convAt at ih ⊢
    rw [sum_range_succ,attach_succ]
    have hstep : ∑ i ∈ range (k+1), (attach a G).coeff i * a^(k+1-i+1) =
        (a * G.coeff k) * a := by
      rw [← ih,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have : k+1-i+1=k-i+1+1 := by have := mem_range.mp hi; omega
      rw [this,pow_succ,mul_assoc]
    rw [hstep,Nat.sub_self]
    ring

lemma newton_attach (G : ℂ[X]) (a : ℂ) (p : ℕ → ℂ) (hp : Newton G.coeff p) :
    Newton (attach a G).coeff (fun i => p i - a^(i+1)) := by
  intro k
  rw [attach_succ,conv_sub,conv_geometric]
  cases k with
  | zero =>
    have he := hp 0
    simp [convAt] at he ⊢
    rw [he]
  | succ k =>
    rw [conv_attach,← hp,← hp,Nat.cast_succ]
    ring

lemma split_one (G : ℂ[X]) (h0 : G.coeff 0 = 1) (k : ℕ) (hk : G.natDegree = k+1) :
    ∃ a : ℂ, ∃ Q : ℂ[X], a ≠ 0 ∧ Q.coeff 0 = 1 ∧ Q.natDegree = k ∧ G = attach a Q := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root G (by
    intro h
    have he := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le
    omega)
  have hn : x ≠ 0 := by
    rintro rfl
    have he : G.eval 0 = 0 := hx
    rw [← coeff_zero_eq_eval_zero,h0] at he
    exact one_ne_zero he
  obtain ⟨P,hp⟩ := dvd_iff_isRoot.mpr hx
  let Q := C (-x) * P
  have he : G = attach x⁻¹ Q := by
    unfold attach Q
    rw [← mul_assoc,sub_mul,one_mul,mul_right_comm (C _) X,← map_mul]
    rw [mul_neg,inv_mul_cancel₀ hn,map_neg,map_neg,map_one,hp]
    ring
  have hq : Q.coeff 0 = 1 := by rwa [he,attach_zero] at h0
  have hq0 : Q ≠ 0 := by intro e; rw [e,coeff_zero] at hq; exact zero_ne_one hq
  have hdeg : (1-C x⁻¹ * X).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_C_mul_X _ (inv_ne_zero hn)]
    rw [natDegree_one,natDegree_C_mul_X _ (inv_ne_zero hn)]
    decide
  have hd : (1-C x⁻¹ * X) ≠ 0 := by intro e; simp [e] at hdeg
  refine ⟨x⁻¹,Q,inv_ne_zero hn,hq,?_,he⟩
  rw [he,attach,natDegree_mul hd hq0,hdeg] at hk
  omega

/-- The α's in this formulation are the reciprocal roots, with sign. -/
theorem factors (G : ℂ[X]) (h0 : G.coeff 0 = 1) (m : ℕ) (hm : G.natDegree = m) :
    ∃ a : Fin m → ℂ, (∀ i, a i ≠ 0) ∧ G = ∏ i, (1-C (a i) * X) ∧
      G.coeff m = ∏ i, -a i ∧ Newton G.coeff (fun k => -∑ i, a i^(k+1)) := by
  induction m generalizing G with
  | zero =>
    have he : G = 1 := by rw [eq_C_of_natDegree_eq_zero hm,h0,map_one]
    subst G
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,by simp,by simp,?_⟩
    intro k
    simp [convAt,Polynomial.coeff_one]
  | succ m ih =>
    obtain ⟨x,Q,hx,hq,hd,rfl⟩ := split_one G h0 m hm
    obtain ⟨b,hb,hprod,hc,hp⟩ := ih Q hq hd
    refine ⟨Fin.cons x b,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hb i
    · simp [Fin.prod_univ_succ,attach,← hprod]
    · rw [attach_succ,coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m+1),
        Fin.prod_univ_succ,hc]
      simp
    · have hn := newton_attach Q x _ hp
      have hfun : (fun k => -∑ i, (Fin.cons x b i)^(k+1)) =
          (fun k : ℕ => (-∑ i, b i^(k+1)) - x^(k+1)) := by
        funext k
        rw [Fin.sum_univ_succ]
        simp
        ring
      rw [hfun]
      exact hn

def series (g : ℕ → ℂ) (m : ℕ) := ∑ i ∈ range (m+1), C (g i) * X^i

lemma series_coeff (g : ℕ → ℂ) (m : ℕ) (hz : ∀ k > m, g k = 0) :
    (series g m).coeff = g := by
  funext k
  by_cases h : k < m+1
  · simp [series,h]
  · simp [series,h,hz k (by omega)]

lemma finite_newton (g p : ℕ → ℂ) (hg : g 0 = 1) (hp : Newton g p) (m : ℕ)
    (hm : g m ≠ 0) (hz : ∀ k > m, g k = 0) :
    ∃ a : Fin m → ℂ, (∀ i, a i ≠ 0) ∧ g m = ∏ i, -a i ∧
      ∀ k, p k = -∑ i, a i^(k+1) := by
  have he := series_coeff g m hz
  have hd : (series g m).natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      rwa [he]
    · rwa [he]
  obtain ⟨a,ha,_,ha',heq⟩ := factors _ (by rw [he,hg]) _ hd
  rw [he] at ha' heq
  exact ⟨a,ha,ha',congrFun (Newton.unique hg hp heq)⟩

end

end PU2.YB
