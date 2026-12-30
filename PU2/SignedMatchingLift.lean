module

public import PU2.SignedMatchingLiftFunctors
public import PU2.SignedMatchingLiftPadding
public import PU2.SignedMatchingLiftCubes
public import PU2.OneDAckermannPart2
public import Mathlib.Computability.Ackermann

@[expose] public section


/-!
# Exact cutoff lifts without forbidden computational pairs

The signed matching and seam lifts apply to the actual wall-mask
construction. For every primitive recursive bound, the same positive
parent supplies both an open and a periodic counterexample in the
complete matching class. All dimensions below count individual letters.
-/
namespace PU2

open scoped ComplexOrder

noncomputable section

namespace MatchLift

variable {d : ℕ}

theorem diagonal_positive (a : Fin d → Fin d → Bool) : (ofOp (diagOpQ a)).Positive := by
  intro v hz _
  exact (mem_opKerQ_diagOpQ_iff a v).mpr fun i j hij =>
    hz (i,j) (fun w hw => (mem_opKerQ_diagOpQ_iff a w).mp hw _ _ hij)

theorem wall_positive (M : WallLift) {h : TwoQuditOp d}
    (hh : h.PosSemidef) (hp : (ofOp h).Positive) :
    (ofOp (wallMaskLiftOp M h)).Positive := by
  intro v hz he
  change v ∈ opKerQ (wallMaskLiftOp M h)
  rw [mem_opKerQ_wallMaskLiftOp_iff M hh]
  refine ⟨fun a b => ?_,fun s t hs => ?_,fun s t x y hst => ?_⟩
  · exact restrict_pos hp v hz he (fun p =>
      (wallLiftSymEquiv M d (.inr (p.1,a)),wallLiftSymEquiv M d (.inr (p.2,b))))
      (fun w hw => ((mem_opKerQ_wallMaskLiftOp_iff M hh w).mp hw).1 _ _)
  · exact hz _ (fun w hw => ((mem_opKerQ_wallMaskLiftOp_iff M hh w).mp hw).2.1 s t hs)
  · exact he _ _ (fun w hw => ((mem_opKerQ_wallMaskLiftOp_iff M hh w).mp hw).2.2 s t x y hst)

theorem iter_positive (M : WallLift) (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    (ofOp (iterWallMaskLift M k hk t).2).Positive := by
  induction t with
  | zero => exact diagonal_positive _
  | succ t ih => exact wall_positive M (iterWallMaskLift_posSemidef _ _ _ _) ih

/-- The seam dimension and the exact ring index including the two small rings. -/
theorem full_periodic_of_cut (hd : 0 < d) {h : TwoQuditOp d} (hh : h.PosSemidef)
    (hp : (ofOp h).Positive) {m : ℕ} (hm : 2 ≤ m) (hl : IsFF1DOpenQ h (m-1))
    (hn : ¬IsFF1DOpenQ h m) :
    ∃ H : TwoQuditOp (96*d+80), Full H ∧
      (∀ L, 2 ≤ L → L < 2*m+2 → IsFF1DPeriodicQ H L) ∧
      ¬ IsFF1DPeriodicQ H (2*m+2) := by
  obtain ⟨H,hc,hs,he⟩ := signed_matching_lift_periodic hd hh hp
  refine ⟨H,hc,?_,?_⟩
  · intro L h2 hL
    by_cases h4 : L < 4
    · exact hs L h2 h4
    exact (he L (by omega)).mpr (isFF1DOpenQ_mono (by omega) hl)
  · rwa [he (2*m+2) (by omega),show (2*m+2)/2-1=m by omega]

lemma ack_eq (m n : ℕ) : PU2.ack m n = _root_.ack m n := by
  induction m generalizing n with
  | zero => rw [PU2.ack,_root_.ack_zero]
  | succ m ih =>
    induction n with
    | zero => rw [PU2.ack,_root_.ack_succ_zero,ih]
    | succ n ih' => rw [PU2.ack,_root_.ack_succ_succ,ih',ih]

def wallBound (k : ℕ) := 9180^(2^k) * (k+6)

theorem positive_ack (k : ℕ) :
    ∃ d, 2 ≤ d ∧ d ≤ wallBound k ∧ ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (ofOp h).Positive ∧ ∃ m, _root_.ack (k+3) (k+3)+3 < m ∧
        IsFF1DOpenQ h (m-1) ∧ ¬ IsFF1DOpenQ h m := by
  obtain ⟨U,hU,_,_⟩ := ackLift_frustOfBoundedRuns k
  let w := k+6
  have hw : 2 ≤ w := by unfold w;omega
  obtain ⟨N,B,hN,hl,hn⟩ := iterWallMaskLift_ff_and_frust (ackLift_hasPeriodicGS k) hU
    (fun _ hw => two_le_towerStep hw) (towerStep_mono_right k) w hw 1
  obtain ⟨m,hm,_,hff,hno⟩ :=
    exists_exact_cutoff_of_mono (fun h => isFF1DOpenQ_mono h) hl hn
  refine ⟨_,iterWallMaskLift_dim_ge_two (ackLift k) w hw 1,?_,_,
    iterWallMaskLift_posSemidef _ _ _ _,iter_positive _ _ _ _,m,?_,hff,hno⟩
  · apply (iterWallMaskLift_dim_le _ _ _ _).trans
    rw [pow_one]
    exact Nat.mul_le_mul_right w (ackLift_dim_le k)
  · rw [← ack_eq,ack_add_three_eq_towerStep]
    exact lt_of_le_of_lt hN hm

lemma bound_primrec : Primrec (fun k => 96 * wallBound k + 80) := by
  have pw : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 96)
      (Primrec.nat_mul.comp (pw.comp (.const 9180) (pw.comp (.const 2) .id))
        (Primrec.nat_add.comp .id (.const 6)))) (.const 80)

/-- No monotonicity is required of the candidate cutoff function. -/
lemma beats {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ k, ∀ d ≤ 96 * wallBound k + 80, f d < _root_.ack (k+3) (k+3) := by
  obtain ⟨a,ha⟩ := exists_lt_ack_of_nat_primrec (Primrec.nat_iff.mp hf)
  obtain ⟨b,hb⟩ := exists_lt_ack_of_nat_primrec (Primrec.nat_iff.mp bound_primrec)
  let k := max a b
  refine ⟨k,fun d hd => ?_⟩
  calc
    _ < _root_.ack a d := ha d
    _ ≤ _root_.ack a (_root_.ack b k) := ack_mono_right a (hd.trans (hb k).le)
    _ < _root_.ack (max a b+2) k := ack_ack_lt_ack_max_add_two a b k
    _ ≤ _ := ack_le_ack (by unfold k;omega) (by omega)

end MatchLift

open MatchLift

/-- Exact signed matching lift, stated on the canonical
operators. No coordinate, including a diagonal pair, belongs to the row space. -/
theorem zero_forbidden_bigram_signed_matching_lift {d : ℕ} (hd : 0 < d)
    {h : TwoQuditOp d} (hs : (ofOp h).Signed) :
    ∃ H : TwoQuditOp (32*d+16), Full H ∧ H.PosSemidef ∧ NoForbiddenBigram H ∧
      (∀ p, Pi.single p (1:ℂ) ∉ rowSpaceQ H) ∧
      2 * Module.finrank ℂ (rowSpaceQ H) = (32*d+16)^2 ∧
      ((∀ n, IsFF1DOpenQ H n) ↔ ∀ n, IsFF1DOpenQ h n) ∧
      ∀ m, IsFF1DOpenQ h (m-1) → ¬ IsFF1DOpenQ h m →
        IsFF1DOpenQ H (2*m+1) ∧ ¬ IsFF1DOpenQ H (2*m+2) := by
  obtain ⟨H,hc,ha,hb⟩ := signed_matching_lift_open hd hs
  obtain ⟨hp,ho,hr,hk⟩ := hc.properties
  exact ⟨H,hc,hp,ho,hr,by simpa [pow_two] using hk,ha,hb⟩

/-- Primitive recursive dimension bounds fail already for complete signed
matchings, simultaneously in the open and periodic formulations. -/
theorem zero_forbidden_bigram_cutoff_not_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ d e m, f d < m ∧ f e < m ∧
      (∃ H : TwoQuditOp d, Full H ∧ H.PosSemidef ∧ NoForbiddenBigram H ∧
        IsFF1DOpenQ H (m-1) ∧ ¬ IsFF1DOpenQ H m) ∧
      (∃ J : TwoQuditOp e, Full J ∧ J.PosSemidef ∧ NoForbiddenBigram J ∧
        (∀ L, 2 ≤ L → L < m → IsFF1DPeriodicQ J L) ∧ ¬ IsFF1DPeriodicQ J m) := by
  obtain ⟨k,hk⟩ := beats hf
  obtain ⟨d,hd,hu,h,hh,hp,m,hm,hl,hn⟩ := positive_ack k
  obtain ⟨H,hH,_,hcut⟩ := signed_matching_lift_open (by omega : 0 < d) hp.signed
  obtain ⟨J,hJ,hs,ht⟩ := full_periodic_of_cut (by omega) hh hp (by omega) hl hn
  refine ⟨32*d+16,96*d+80,2*m+2,?_,?_,⟨H,hH,hH.properties.1,hH.properties.2.1,?_⟩,
    ⟨J,hJ,hJ.properties.1,hJ.properties.2.1,hs,ht⟩⟩
  · exact (hk _ (by omega)).trans (by omega)
  · exact (hk _ (by omega)).trans (by omega)
  · exact hcut _ hl hn

end

end PU2
