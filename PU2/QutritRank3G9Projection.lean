module

public import PU2.QutritRank3G9Layers

@[expose] public section


/-!
# Exact projection and the first binary dimensions

The first z contraction is injective on the binary kernel. Each
subsequent contraction up to the end of the predecessor path removes
exactly one copy of the corresponding successor-plane space. The lifts
constructed in Chain.extend split these quotients. Counting gives (85),
including the equality with consecutive differences in low degrees.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {k i : ℕ}

def planeSize (h : TwoQuditOp 3) (z : V) (n : ℕ) := Module.finrank ℂ (D h n z)

lemma plane_zero (h : TwoQuditOp 3) (z : V) : planeSize h z 0 = hilb h 0 := by
  rw [planeSize,show D h 0 z = ⊤ from rfl,finrank_top]
  rfl

lemma plane_cost (h : TwoQuditOp 3) (z : V) (n : ℕ) :
    hilb h (n+1) ≤ hilb h n + planeSize h z (n+1) := by
  rw [hilb,← cut_rank_nullity h n z]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

namespace Chain

variable (C : Chain h a z k)

include C in
theorem plane_le (n : ℕ) : planeSize h z n ≤ size h a n := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (hidden h a n) (D h n z)
  rw [C.separate,finrank_bot,add_zero] at he
  have hn : Module.finrank ℂ ↥(hidden h a n ⊔ D h n z) ≤ hilb h n := Submodule.finrank_le _
  rw [he,← hidden_rank h a n] at hn
  exact Nat.le_of_add_le_add_left (hn.trans_eq (Nat.add_comm _ _))

include C in
lemma first_layer (n : ℕ) :
    Module.finrank ℂ (hidden h a (n+1)) = Module.finrank ℂ (layer h a z 1 n) := by
  have he := rank_map_ker (hidden h a (n+1)) (cut h n z)
  rw [← D_succ,C.separate,finrank_bot,add_zero] at he
  rw [← layer_map,layer_zero,he]

include C in
lemma layer_step (hi : i ≤ k) (n : ℕ) :
    Module.finrank ℂ (layer h a z (i+1) (n+1)) =
      Module.finrank ℂ (layer h a z (i+2) n) + planeSize h z (n+1) := by
  have he := rank_map_ker (layer h a z (i+1) (n+1)) (cut h n z)
  rw [layer_map,← D_succ,inf_eq_right.mpr (C.lower hi)] at he
  exact he.symm

include C in
theorem layer_count (hi : i ≤ k) (n : ℕ) :
    Module.finrank ℂ (layer h a z (i+1) n) =
      ∑ j ∈ Finset.range (min (k-i) n + 1), planeSize h z (n-j) := by
  induction n generalizing i with
  | zero =>
    have he := C.lower (m := 0) hi
    have ht := le_antisymm le_top he
    rw [ht]
    rw [Nat.min_zero,show 0+1 = 1 from rfl,Finset.sum_range_one]
    rfl
  | succ n ih =>
    rw [C.layer_step hi]
    by_cases he : i = k
    · subst i
      rw [C.last_layer,finrank_bot,Nat.sub_self,Nat.zero_min,Finset.sum_range_one,
        Nat.sub_zero,zero_add]
    rw [ih (by omega),Finset.sum_range_succ' (fun j => planeSize h z (n+1-j)),Nat.sub_zero,
      show min (k-i) (n+1) = min (k-(i+1)) n + 1 by omega]
    simp only [Nat.add_sub_add_right]

include C in
theorem projection (n : ℕ) :
    size h a (n+1) + (∑ j ∈ Finset.range (min k n + 1), planeSize h z (n-j)) =
      hilb h (n+1) := by
  have he := hidden_rank h a (n+1)
  rw [C.first_layer,C.layer_count (Nat.zero_le k),Nat.sub_zero] at he
  exact he

include C in
theorem early_sum (hn : n ≤ k+1) :
    hilb h n = ∑ j ∈ Finset.range (n+1), planeSize h z (n-j) := by
  induction n with
  | zero => rw [Finset.sum_range_one,Nat.sub_zero,plane_zero]
  | succ n ih =>
    have hp := C.projection n
    rw [min_eq_right (by omega),← ih (by omega)] at hp
    have h₁ := C.plane_le (n+1)
    have h₂ := plane_cost h z n
    rw [Finset.sum_range_succ',Nat.sub_zero]
    simp only [Nat.add_sub_add_right]
    rw [← ih (by omega)]
    omega

include C in
theorem early (hn : n ≤ k) : size h a (n+1) + hilb h n = hilb h (n+1) := by
  have hp := C.projection n
  rwa [min_eq_right hn,← C.early_sum (by omega)] at hp

include C in
theorem early_plane (hn : n ≤ k) : size h a (n+1) = planeSize h z (n+1) := by
  have hp := C.early hn
  have h₁ := C.plane_le (n+1)
  have h₂ := plane_cost h z n
  omega

include C in
theorem two (hk : 1 ≤ k) : size h a 2 = 3 := by
  have he := C.early hk
  have hl : hilb h 1 = 3 := finrank_groundSpace1DOpenQ_one h
  have hr : hilb h 2 = 6 := (finrank_groundSpace1DOpenQ_two_eq_opKerQ h).trans C.fan.base.dimK
  change size h a 2 + hilb h 1 = hilb h 2 at he
  omega

include C in
theorem three (F : Nine h) (hk : 2 ≤ k) : size h a 3 = 3 := by
  have he := C.early hk
  have hl : hilb h 2 = 6 := (finrank_groundSpace1DOpenQ_two_eq_opKerQ h).trans F.dimK
  change size h a 3 + hilb h 2 = hilb h 3 at he
  rw [hl,F.cubic] at he
  omega

include C in
theorem one_sided_five (F : Nine h) (hp : NoPred h) (hk : 5 ≤ k) :
    S h a 6 = ⊥ := by
  have he := C.early hk
  have hu := hilb_growth h 5
  change size h a 6 + hilb h 5 = hilb h 6 at he
  change hilb h 6 ≤ hilb h 5 + dim h 6 at hu
  rw [(F.bounds hp).d6] at hu
  exact S_eq_bot (by omega)

end Chain

end
end PU2.QR3.G9
