module

public import PU2.InvolutiveYangBaxterMetric
public import PU2.InvolutiveYangBaxterSplit

@[expose] public section


/-!
# Finite Hankel positivity by copying disjoint leaves

Each summand of each copy uses its own interval of leaves. Thus every
off-diagonal trace is the desired moment, and only identical summands
need the cancellation formula. The diagonal correction is linear in the
number of copies, whereas the moment term is quadratic.
-/
namespace PU2.YB

open Finset
open scoped Matrix ComplexOrder

noncomputable section

/-- Positivity of the real part for all complex test vectors. -/
def Hankel (p : ℕ → ℂ) : Prop :=
  ∀ r : ℕ, ∀ z : Fin r → ℂ,
    0 ≤ (∑ i, ∑ j, star (z i) * z j * p (i.val+j.val)).re

namespace Copies

variable {b r : ℕ}

abbrev Label (b r : ℕ) := Fin b × Fin r

def tag (u : Label b r) : ℕ := u.1.val*r + u.2.val

lemma tag_lt (u : Label b r) : tag u < b*r := by
  have he := Nat.mul_le_mul_right r (show u.1.val+1 ≤ b from u.1.isLt)
  rw [Nat.succ_mul] at he
  unfold tag
  omega

lemma tag_inj : Function.Injective (@tag b r) := by
  intro u v he
  unfold tag at he
  have he' : u.1.val = v.1.val := by
    rcases lt_trichotomy u.1.val v.1.val with h|h|h
    · have : (u.1.val+1)*r ≤ v.1.val*r := Nat.mul_le_mul_right r h
      rw [Nat.succ_mul] at this
      omega
    · exact h
    · have : (v.1.val+1)*r ≤ u.1.val*r := Nat.mul_le_mul_right r h
      rw [Nat.succ_mul] at this
      omega
  rw [he'] at he
  exact Prod.ext (Fin.ext he') (Fin.ext (Nat.add_left_cancel he))

def block (u : Label b r) := (List.range u.2.val).map (fun x => tag u*r+x)

@[simp] lemma length (u : Label b r) : (block u).length = u.2.val := by simp [block]

lemma unique (u : Label b r) : (block u).Nodup :=
  List.nodup_range.map (fun _ _ he => Nat.add_left_cancel he)

lemma bounds {u : Label b r} {a : ℕ} (ha : a ∈ block u) :
    tag u*r ≤ a ∧ a < (tag u+1)*r := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  rw [List.mem_range] at hi
  rw [Nat.succ_mul]
  omega

lemma disjoint {u v : Label b r} (huv : u ≠ v) :
    (block v ++ (block u).reverse).Nodup := by
  refine List.nodup_append.mpr ⟨unique _,by simpa using unique u,?_⟩
  intro a ha a' hb haa
  subst a'
  have hx := bounds ha
  have hy := bounds (List.mem_reverse.mp hb)
  rcases lt_or_gt_of_ne (show tag v ≠ tag u from fun e => huv (tag_inj e.symm)) with h|h
  · have : (tag v+1)*r ≤ tag u*r := Nat.mul_le_mul_right r h
    omega
  · have : (tag u+1)*r ≤ tag v*r := Nat.mul_le_mul_right r h
    omega

def size (b r : ℕ) := b*r*r+2*r+1

lemma fits (u : Label b r) (a : ℕ) (ha : a ∈ block u) : a+1 < size b r := by
  have h := bounds ha
  have : (tag u+1)*r ≤ b*r*r := Nat.mul_le_mul_right r (tag_lt u)
  unfold size
  omega

lemma off_trace {d : ℕ} (Y : TwoQuditOp d) (h : Relations (slots Y (size b r)) (size b r))
    (u v : Label b r) (hneq : u ≠ v) :
    (stars (slots Y (size b r)) (block u).reverse * stars (slots Y (size b r)) (block v)).trace =
      moment Y (u.2.val+v.2.val) * (d:ℂ)^(size b r - (u.2.val+v.2.val+1)) := by
  have he : ∀ a ∈ block v ++ (block u).reverse, a+1 < size b r := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact fits v a ha
    · exact fits u a (List.mem_reverse.mp ha)
  rw [← stars_append,h.stars_trace _ (disjoint hneq) he,List.length_append,List.length_reverse,
    length,length,add_comm v.2.val]
  exact rise_trace Y _ _ (by unfold size;omega)

def val (d : ℕ) (z : Fin r → ℂ) (u : Label b r) := z u.2 * (d:ℂ)^u.2.val

def kernel (p : ℕ → ℂ) (z : Fin r → ℂ) (i j : Fin r) :=
  star (z i) * z j * p (i.val+j.val)

def correction (d : ℕ) (p : ℕ → ℂ) (z : Fin r → ℂ) (i : Fin r) :=
  star (z i) * z i * (d:ℂ)^(i.val+i.val+1) - kernel p z i i

lemma term {d : ℕ} (Y : TwoQuditOp d) (h : Relations (slots Y (size b r)) (size b r))
    (z : Fin r → ℂ) (u v : Label b r) :
    star (val d z u) * val d z v *
    (stars (slots Y (size b r)) (block u).reverse * stars (slots Y (size b r)) (block v)).trace =
    (d:ℂ)^(size b r-1) * (kernel (moment Y) z u.2 v.2 +
      if u = v then correction d (moment Y) z u.2 else 0) := by
  by_cases he : u = v
  · subst v
    rw [h.cancel_stars _ (fits u)]
    have tr : (1 : Sq (Word d (size b r))).trace = (d:ℂ)^size b r := by simp [Word]
    rw [tr,ite_eq_left rfl,correction,add_sub_cancel]
    have hp : (d:ℂ)^size b r = (d:ℂ)^(size b r-1)*d := by
      rw [← pow_succ,Nat.sub_add_cancel (by unfold size; omega)]
    rw [hp]
    simp only [val,star_mul,star_pow,star_natCast,pow_add,pow_one]
    ring
  rw [off_trace Y h u v he,ite_eq_right he,add_zero]
  have hp : (d:ℂ)^(size b r-1) =
      (d:ℂ)^u.2.val * (d:ℂ)^v.2.val * (d:ℂ)^(size b r-(u.2.val+v.2.val+1)) := by
    rw [← pow_add,← pow_add]
    congr 1
    unfold size
    omega
  rw [hp]
  simp only [val,kernel,star_mul,star_pow,star_natCast]
  ring

lemma tally (K : Fin r → Fin r → ℂ) (E : Fin r → ℂ) (b : ℕ) :
    (∑ u : Label b r, ∑ v : Label b r, (K u.2 v.2 + if u = v then E u.2 else 0)) =
    (b:ℂ) * (b * (∑ i, ∑ j, K i j) + ∑ i, E i) := by
  simp only [sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  ring

lemma large (H E : ℝ) (hp : ∀ b : ℕ, 0 ≤ (b:ℝ)*((b:ℝ)*H + E)) : 0 ≤ H := by
  by_contra! hn
  obtain ⟨b,hb⟩ := exists_nat_gt (max 0 (E / (-H)))
  have h0 := lt_of_le_of_lt (le_max_left _ _) hb
  have he := (div_lt_iff₀ (neg_pos.mpr hn)).mp (lt_of_le_of_lt (le_max_right _ _) hb)
  have hneg : (b:ℝ)*H+E < 0 := by linarith
  exact (not_lt_of_ge (hp b)) (mul_neg_of_pos_of_neg h0 hneg)

end Copies

open Copies

theorem hankel {d : ℕ} (hd : 0 < d) (Y : TwoQuditOp d)
    (hs : Y * Y = 1) (hb : Braid Y) : Hankel (moment Y) := by
  intro r z
  apply Copies.large _ (∑ i, correction d (moment Y) z i).re
  intro b
  have h := slot_relations Y hs hb (Copies.size b r)
  have h0 := h.star_gram (univ : Finset (Label b r)) (val d z) block (fun i _ => fits i)
  simp only [term Y h,← Finset.mul_sum] at h0
  rw [tally,Complex.le_def] at h0
  have h1 := h0.1
  simp only [Complex.zero_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.add_re,zero_mul,sub_zero,← Nat.cast_pow] at h1
  have hp : 0 < ((↑(d^(Copies.size b r-1))) : ℝ) := by positivity
  exact nonneg_of_mul_nonneg_right h1 hp

end

end PU2.YB
