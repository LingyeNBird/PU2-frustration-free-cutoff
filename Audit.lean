module

public import PU2
public import Solution

@[expose] public section

/-!
# Axiom Audit for `PU2` Palomar Compared Theorems

Verifies that all 23 compared theorems in `PU2.Challenge.*` depend only on the three standard
Lean 4 / Mathlib foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero
`sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms.

Run with:
```bash
lake env lean Audit.lean
```
-/

-- Group 1: Exact Qubit (d = 2) Cutoffs
#print axioms PU2.Challenge.qubit_1d_open_cutoff_exact
#print axioms PU2.Challenge.qubit_2d_open_cutoff_exact
#print axioms PU2.Challenge.qubit_1d_periodic_cutoff_exact
#print axioms PU2.Challenge.qubit_2d_periodic_cutoff_exact

-- Group 2: Exact Qutrit (d = 3) 1D Open Cutoff L_min = 14 and QuadAlg
#print axioms PU2.Challenge.qutrit_1d_open_cutoff_exact_14
#print axioms PU2.Challenge.qutrit_1d_open_cutoff_isLeast_14
#print axioms PU2.Challenge.qutrit_1d_open_psd_cutoff_isLeast_14
#print axioms PU2.Challenge.qutrit_quadAlg_nilpotency_cutoff_exact_14
#print axioms PU2.Challenge.qutrit_rank_three_1d_open_cutoff_exact
#print axioms PU2.Challenge.qutrit_rank_four_1d_open_cutoff_exact
#print axioms PU2.Challenge.qutrit_rank_five_1d_open_cutoff_exact
#print axioms PU2.Challenge.qutrit_rank_five_1d_periodic_cutoff_exact

-- Group 3: Dimensional Separation at d = 3
#print axioms PU2.Challenge.qutrit_2d_open_lower_18

-- Group 4: Uncomputability, Undecidability, and Non-Recognizability
#print axioms PU2.Challenge.oneD_open_cutoff_uncomputable
#print axioms PU2.Challenge.oneD_periodic_cutoff_uncomputable
#print axioms PU2.Challenge.twoD_open_and_periodic_cutoff_uncomputable
#print axioms PU2.Challenge.quadAlg_nilpotency_uncomputable
#print axioms PU2.Challenge.zero_forbidden_bigram_1d_cutoff_uncomputable
#print axioms PU2.Challenge.oneD_open_ff_undecidable_and_not_recognizable

-- Group 5: Sharp Decidable Boundaries
#print axioms PU2.Challenge.involutive_yang_baxter_1d_open_cutoff_exact
#print axioms PU2.Challenge.bosonic_and_fermionic_1d_open_cutoff_exact
#print axioms PU2.Challenge.low_rank_and_segre_boundaries
#print axioms PU2.Challenge.golod_shafarevich_and_quantum_shearer
