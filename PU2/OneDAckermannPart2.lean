module

public import PU2.OneDAckermannPart2B
public import PU2.Wave4Records

@[expose] public section


/-!
# PU2.OneDAckermannPart2: Bridge Covariance, Bounded-Run Upper Bound, & Flagship Pentation / Ackermann Theorems

Completes the Wave 5 Track A breakthrough on top of `PU2.OneDAckermannPart2A` (backward collapse)
and `PU2.OneDAckermannPart2B` (forward equal-width lock & `PairStackOk`):
1. **Part 2C — Exact Clock-Rank Reachability & Bridge-Rewrite Covariance (`forward_sim_bridge_eq`)**.
2. **Part 2D — Bounded-Run Frustration Upper Bound (`not_exists_simGroundState_of_boundedRuns`,
   `simLift_frustOfBoundedRuns`)**.
3. **Part 3 — Iterated Functor `ackLift k := simLift^[k] zipWallLift` & All 11 Flagship Pentation
   and Non-Primitive-Recursive Ackermann Theorems** across 1D open, 1D periodic, 1D periodic
   with infinite open separation, 2D open, 2D periodic, and graded quadratic algebras (`QuadAlg`).
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

private lemma simAllowed_pairValid_right {M : WallLift} {x : SimSym M} {b : SimBody M}
    (h : simAllowed M x (Sum.inr b) = true) : b.pairValid M = true := by
  by_contra hne
  have hf : b.pairValid M = false := by cases h' : b.pairValid M; rfl; exact absurd h' hne
  cases x with
  | inl wx =>
    unfold simAllowed at h
    simp only [hf, Bool.not_false, ↓reduceIte] at h
    exact Bool.noConfusion h
  | inr bx =>
    unfold simAllowed at h
    simp only [hf, Bool.not_false, Bool.or_true, ↓reduceIte] at h
    exact Bool.noConfusion h

private lemma simAllowed_pairValid_left {M : WallLift} {a : SimBody M} {y : SimSym M}
    (h : simAllowed M (Sum.inr a) y = true) : a.pairValid M = true := by
  by_contra hne
  have hf : a.pairValid M = false := by cases h' : a.pairValid M; rfl; exact absurd h' hne
  cases y with
  | inl wy =>
    unfold simAllowed at h
    simp only [hf, Bool.not_false, ↓reduceIte] at h
    exact Bool.noConfusion h
  | inr by_ =>
    unfold simAllowed at h
    simp only [hf, Bool.not_false, Bool.true_or, ↓reduceIte] at h
    exact Bool.noConfusion h

def simClockRank (w : ℕ) : SimClock → ℕ
  | .rest => 0
  | .p1aOut d => 1 + d
  | .p1aRet d => w + 1 + d
  | .p1aDone => 2 * w + 1
  | .p1bOut d => 2 * w + 2 + d
  | .p1bRet d => 3 * w + 2 + d
  | .p1bDone => 4 * w + 2
  | .ioGo j => 4 * w + 3 + 12 * (w + 1) * j
  | .ioPickL j pos => 4 * w + 3 + 12 * (w + 1) * j + 1 + (j - 1 - pos)
  | .ioToRL j pos => 4 * w + 3 + 12 * (w + 1) * j + (w + 1) + pos
  | .ioWToR j => 4 * w + 3 + 12 * (w + 1) * j + 2 * (w + 1)
  | .ioToRR j pos => 4 * w + 3 + 12 * (w + 1) * j + 2 * (w + 1) + 1 + pos
  | .ioPair j => 4 * w + 3 + 12 * (w + 1) * j + 3 * (w + 1)
  | .ioRetLR j pos => 4 * w + 3 + 12 * (w + 1) * j + 3 * (w + 1) + 1 + (j - 1 - pos)
  | .ioWToL j => 4 * w + 3 + 12 * (w + 1) * j + 4 * (w + 1)
  | .ioRetLL j pos => 4 * w + 3 + 12 * (w + 1) * j + 4 * (w + 1) + 1 + (j - 1 - pos)
  | .ioDoneL j pos => 4 * w + 3 + 12 * (w + 1) * j + 5 * (w + 1) + pos
  | .ioEndGo => 4 * w + 3 + 12 * (w + 1) * w
  | .ioEndPick pos => 4 * w + 3 + 12 * (w + 1) * w + 1 + (w - 1 - pos)
  | .ioEndL pos => 4 * w + 3 + 12 * (w + 1) * w + (w + 1) + pos
  | .ioEndW => 4 * w + 3 + 12 * (w + 1) * w + 2 * (w + 1)
  | .ioChkR pos => 4 * w + 3 + 12 * (w + 1) * w + 2 * (w + 1) + 1 + pos
  | .oiGo j => 4 * w + 3 + 12 * (w + 1) * j
  | .oiPickL j pos => 4 * w + 3 + 12 * (w + 1) * j + 1 + (w - 1 - j - pos)
  | .oiAtL j => 4 * w + 3 + 12 * (w + 1) * j + (w + 1)
  | .oiToRL j pos => 4 * w + 3 + 12 * (w + 1) * j + (w + 1) + 1 + pos
  | .oiWToR j => 4 * w + 3 + 12 * (w + 1) * j + 2 * (w + 1)
  | .oiToRR j pos => 4 * w + 3 + 12 * (w + 1) * j + 2 * (w + 1) + 1 + pos
  | .oiPair j => 4 * w + 3 + 12 * (w + 1) * j + 3 * (w + 1)
  | .oiRetLR j pos => 4 * w + 3 + 12 * (w + 1) * j + 3 * (w + 1) + 1 + (w - 2 - j - pos)
  | .oiWToL j => 4 * w + 3 + 12 * (w + 1) * j + 4 * (w + 1)
  | .oiRetLL j pos => 4 * w + 3 + 12 * (w + 1) * j + 4 * (w + 1) + 1 + (w - 2 - j - pos)
  | .oiDoneL j pos => 4 * w + 3 + 12 * (w + 1) * j + 5 * (w + 1) + pos
  | .oiEndGo => 4 * w + 3 + 12 * (w + 1) * w
  | .oiEndW => 4 * w + 3 + 12 * (w + 1) * w + 1

lemma simClock_prevStep_some_and_lt {τ : Bool} {w : ℕ} (hw : 1 ≤ w) {c : SimClock}
    (hc : c.valid τ w) (hne : c ≠ .rest) :
    ∃ c' : SimClock, c.prevStep w = some c' ∧ simClockRank w c' < simClockRank w c := by
  cases c with
  | rest => exact absurd rfl hne
  | p1aOut d | p1aRet d | p1bOut d | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep]
    split_ifs <;> exact ⟨_, rfl, by simp only [simClockRank]; omega⟩
  | p1aDone | p1bDone =>
    exact ⟨_, rfl, by simp only [simClockRank]; omega⟩
  | ioGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    by_cases h1 : j = 1
    · subst h1
      exact ⟨.ioWToL 0, by simp [SimClock.prevStep], by simp only [simClockRank]; omega⟩
    · refine ⟨.ioDoneL (j - 1) (j - 2), by simp [SimClock.prevStep, h1], ?_⟩
      simp only [simClockRank]
      have hmul : 12 * (w + 1) * (j - 1) + 12 * (w + 1) = 12 * (w + 1) * j := by
        have : j = (j - 1) + 1 := by omega
        (conv_rhs => rw [this]); ring
      omega
  | oiGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    refine ⟨_, rfl, ?_⟩; simp only [simClockRank]
    have hmul : 12 * (w + 1) * (j - 1) + 12 * (w + 1) = 12 * (w + 1) * j := by
      have : j = (j - 1) + 1 := by omega
      (conv_rhs => rw [this]); ring
    omega
  | ioEndGo =>
    by_cases hw1 : w = 1
    · subst hw1
      exact ⟨.ioWToL 0, by simp [SimClock.prevStep], by simp [simClockRank]⟩
    · refine ⟨.ioDoneL (w - 1) (w - 2), by simp [SimClock.prevStep, hw1], ?_⟩
      simp only [simClockRank]
      have hmul : 12 * (w + 1) * (w - 1) + 12 * (w + 1) = 12 * (w + 1) * w := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hw]
      omega
  | oiEndGo =>
    refine ⟨_, rfl, ?_⟩; simp only [simClockRank]
    have hmul : 12 * (w + 1) * (w - 1) + 12 * (w + 1) = 12 * (w + 1) * w := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hw]
    omega
  | _ =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep]
    (try split_ifs) <;> exact ⟨_, rfl, by simp only [simClockRank]; omega⟩

/-- Embed `simFramedWindow` of equal width `w` onto `[pL, pR]` inside `zStar`. -/
def patchFramed {M : WallLift} {L : ℕ} (zStar : Fin L → SimSym M) (pL : Fin L) (τ : Bool) (w : ℕ)
    (SL SR : ℕ → M.Sym) (c : SimClock) : Fin L → SimSym M :=
  fun k =>
    if pL.val ≤ k.val ∧ k.val ≤ pL.val + (2 * w + 2) then
      simFramedWindow τ w SL SR (.rest (!τ)) c (k.val - pL.val)
    else zStar k

lemma simGS_patchFramed_eq_rest {M : WallLift} {L : ℕ} {mask : Fin L → Bool}
    {φ : (Fin L → SimSym M) → ℂ} (hφ : (simLift M).IsGroundState L mask φ)
    (zStar : Fin L → SimSym M) (pL : Fin L) (τ : Bool) (w : ℕ) (hw : 1 ≤ w)
    (hlim : pL.val + (2 * w + 2) < L) (SL SR : ℕ → M.Sym) (hok : PairStackOk w SL SR)
    (c : SimClock) (hc : c.valid τ w) :
    φ (patchFramed zStar pL τ w SL SR c) = φ (patchFramed zStar pL τ w SL SR .rest) := by
  have haux : ∀ N : ℕ, ∀ c : SimClock, simClockRank w c = N → c.valid τ w →
      φ (patchFramed zStar pL τ w SL SR c) = φ (patchFramed zStar pL τ w SL SR .rest) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro c hN hvc
      by_cases hrest : c = .rest
      · rw [hrest]
      · obtain ⟨c_prev, hprev, hlt⟩ := simClock_prevStep_some_and_lt hw hvc hrest
        obtain ⟨hv_prev, hnext⟩ := simClock_prevStep_valid hw hvc hprev
        obtain ⟨hb_lt, hfwd, hkeep⟩ := simFramedWindow_nextStep_spec hw SL SR (.rest (!τ)) rfl rfl
          hv_prev hnext (fun _ => hok)
        let i : Fin L := ⟨pL.val + c_prev.fwdBond w, by omega⟩
        have hi : i.val + 1 < L := by dsimp only [i]; omega
        have hstep : φ (patchFramed zStar pL τ w SL SR c) = φ (patchFramed zStar pL τ w SL SR c_prev) := by
          refine simGS_step hφ i hi
            (simFramedWindow τ w SL SR (.rest (!τ)) c (c_prev.fwdBond w))
            (simFramedWindow τ w SL SR (.rest (!τ)) c (c_prev.fwdBond w + 1)) ?_ ?_ ?_ ?_
          · simp only [patchFramed, i, show pL.val ≤ pL.val + c_prev.fwdBond w ∧ pL.val + c_prev.fwdBond w ≤ pL.val + (2 * w + 2) by omega,
              show pL.val ≤ pL.val + c_prev.fwdBond w + 1 ∧ pL.val + c_prev.fwdBond w + 1 ≤ pL.val + (2 * w + 2) by omega,
              and_self, ↓reduceIte, Nat.add_sub_cancel_left,
              show pL.val + c_prev.fwdBond w + 1 - pL.val = c_prev.fwdBond w + 1 by omega]
            exact hfwd
          · simp only [patchFramed, i,
              show pL.val ≤ pL.val + c_prev.fwdBond w ∧ pL.val + c_prev.fwdBond w ≤ pL.val + (2 * w + 2) by omega,
              and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          · simp only [patchFramed, i,
              show pL.val ≤ pL.val + c_prev.fwdBond w + 1 ∧ pL.val + c_prev.fwdBond w + 1 ≤ pL.val + (2 * w + 2) by omega,
              and_self, ↓reduceIte, show pL.val + c_prev.fwdBond w + 1 - pL.val = c_prev.fwdBond w + 1 by omega]
          · intro k hk1 hk2
            simp only [patchFramed]
            split_ifs with hin
            · exact hkeep (k.val - pL.val)
                (fun e => hk1 (Fin.ext (by dsimp only [i]; omega)))
                (fun e => hk2 (Fin.ext (by dsimp only [i]; omega)))
            · rfl
        exact hstep.trans (ih (simClockRank w c_prev) (by omega) c_prev rfl hv_prev)
  exact haux (simClockRank w c) c rfl hc

/-- **Bridge Rewrite Covariance on Resting Interior Walls**:
    given equal-width resting wall `wpos` with `PairStackOk w SL SR` and `φ zStar ≠ 0`,
    for ANY active slot `j < w` (`stAtFn SL SR j = false`) and ANY `a', b'` with
    `M.rew (SL j) (SR j) a' b' = true ∨ M.rew a' b' (SL j) (SR j) = true`,
    replacing ONLY `(SL j, SR j) ↦ (a', b')` in `zStar` preserves `φ`! -/
theorem forward_sim_bridge_eq {M : WallLift} {L : ℕ} {mask : Fin L → Bool}
    {φ : (Fin L → SimSym M) → ℂ} (hφ : (simLift M).IsGroundState L mask φ)
    (zStar : Fin L → SimSym M) (hzStar : φ zStar ≠ 0)
    (pL : Fin L) (τ : Bool) (w : ℕ) (hw : 1 ≤ w) (hlim : pL.val + (2 * w + 2) < L)
    (SL SR : ℕ → M.Sym) (hok : PairStackOk w SL SR)
    (hz_eq : zStar = patchFramed zStar pL τ w SL SR .rest)
    (j : ℕ) (hj : j < w) (hst : stAtFn SL SR j = false) (a' b' : M.Sym)
    (hrew : M.rew (SL j) (SR j) a' b' = true ∨ M.rew a' b' (SL j) (SR j) = true) :
    let SL' : ℕ → M.Sym := fun t => if t = j then a' else SL t
    let SR' : ℕ → M.Sym := fun t => if t = j then b' else SR t
    φ (patchFramed zStar pL τ w SL' SR' .rest) = φ zStar := by
  intro SL' SR'
  have hpres : (SL j).isLeft = a'.isLeft ∧ (SR j).isLeft = b'.isLeft := by
    rcases hrew with h | h
    · exact M.hWallPres _ _ _ _ h
    · have := M.hWallPres _ _ _ _ h; exact ⟨this.1.symm, this.2.symm⟩
  have hst_eq : ∀ k, stAtFn SL' SR' k = stAtFn SL SR k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [stAtFn, ih, SL', SR']
      by_cases hkj : k = j
      · subst hkj; simp [hpres.1, hpres.2]
      · simp [hkj]
  -- Pick `cPair := if τ then .oiPair j else .ioPair j` (valid for `j < w`)!
  let cPair : SimClock := if τ then .oiPair j else .ioPair j
  have hcPair : cPair.valid τ w := by cases τ <;> simp [cPair, SimClock.valid, hj]
  -- Step 1: Walk forward from `zStar` to `cPair`!
  have h1 : φ (patchFramed zStar pL τ w SL SR cPair) = φ zStar := by
    conv_rhs => rw [hz_eq]
    exact simGS_patchFramed_eq_rest hφ zStar pL τ w hw hlim SL SR hok cPair hcPair
  -- Step 2: Apply `simBridge` at the `hPair` bond of `cPair` to jump `(SL, SR) → (SL', SR')`!
  have h2 : φ (patchFramed zStar pL τ w SL' SR' cPair) = φ (patchFramed zStar pL τ w SL SR cPair) := by
    cases hτ : τ with
    | false =>
      -- `cPair = .ioPair j`: bond `(pL + w + 1 + j, pL + w + 2 + j)` holds `(wWaitR/srRE, hPair false false (SL j) (SR j))`!
      let i : Fin L := ⟨pL.val + (w + 1 + j), by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      let c_sym := patchFramed zStar pL false w SL SR (.ioPair j) i
      let d_sym : SimSym M := Sum.inr (.hPair false false a' b')
      have hbr : simBridge M (patchFramed zStar pL false w SL SR (.ioPair j) i)
          (patchFramed zStar pL false w SL SR (.ioPair j) ⟨i.val + 1, hi⟩) c_sym d_sym = true := by
        have hR : patchFramed zStar pL false w SL SR (.ioPair j) ⟨i.val + 1, hi⟩ = Sum.inr (.hPair false false (SL j) (SR j)) := by
          simp [patchFramed, i, show pL.val ≤ pL.val + (w + 1 + j) + 1 ∧ pL.val + (w + 1 + j) + 1 ≤ pL.val + (2 * w + 2) by omega,
            show pL.val + (w + 1 + j) + 1 - pL.val = w + 2 + j by omega,
            simFramedWindow, show ¬ (w + 2 + j ≤ w) by omega,
            show w + 2 + j ≠ w + 1 by omega, show w + 2 + j ≤ 2 * w + 1 by omega,
            show w + 2 + j - (w + 2) = j by omega, SimClock.b, hj, simRightCell, hst]
        rw [hR]
        by_cases hj0 : j = 0
        · subst hj0
          have hL : c_sym = Sum.inl (.wWaitR false) := by
            simp [c_sym, patchFramed, i, show pL.val + (w + 1 + 0) ≤ pL.val + (2 * w + 2) by omega,
              simFramedWindow, show ¬ (w + 1 ≤ w) by omega, simWallCell]
          change simBridge M c_sym _ c_sym d_sym = true
          rw [hL]; simp [d_sym, simBridge, hrew]
        · have hL : c_sym = Sum.inr (.srRE (SR (j - 1)) (stAtFn SL SR (j - 1))) := by
            simp [c_sym, patchFramed, i, show pL.val + (w + 1 + j) ≤ pL.val + (2 * w + 2) by omega,
              simFramedWindow, show ¬ (w + 1 + j ≤ w) by omega, hj0,
              show w + 1 + j ≤ 2 * w + 1 by omega,
              show w + 1 + j - (w + 2) = j - 1 by omega, SimClock.b, show j - 1 < w by omega,
              simRightCell, show j - 1 < j by omega]
          change simBridge M c_sym _ c_sym d_sym = true
          rw [hL]; simp [d_sym, simBridge, hrew]
      have heq_cfg : patchFramed zStar pL false w SL' SR' (.ioPair j) =
          setTwoSymSim (patchFramed zStar pL false w SL SR (.ioPair j)) i hi c_sym d_sym := by
        funext k; simp only [setTwoSymSim]
        by_cases hk1 : k = i
        · subst hk1; simp only [↓reduceIte, c_sym, patchFramed, i,
            show pL.val ≤ pL.val + (w + 1 + j) ∧ pL.val + (w + 1 + j) ≤ pL.val + (2 * w + 2) by omega,
            and_self, Nat.add_sub_cancel_left]
          by_cases hj0 : j = 0
          · subst hj0; simp [simFramedWindow, show ¬ (w + 1 ≤ w) by omega, simWallCell]
          · simp [simFramedWindow, show ¬ (w + 1 + j ≤ w) by omega, hj0,
              show w + 1 + j ≤ 2 * w + 1 by omega,
              show w + 1 + j - (w + 2) = j - 1 by omega, SimClock.b, show j - 1 < w by omega,
              simRightCell, show j - 1 < j by omega, SR', show j - 1 ≠ j by omega, hst_eq]
        · by_cases hk2 : k = ⟨i.val + 1, hi⟩
          · subst hk2; simp only [hk1, ↓reduceIte, d_sym, patchFramed, i,
              show pL.val ≤ pL.val + (w + 1 + j) + 1 ∧ pL.val + (w + 1 + j) + 1 ≤ pL.val + (2 * w + 2) by omega,
              and_self, show pL.val + (w + 1 + j) + 1 - pL.val = w + 2 + j by omega,
              simFramedWindow, show w + 2 + j ≠ 0 by omega, show ¬ (w + 2 + j ≤ w) by omega,
              show w + 2 + j ≠ w + 1 by omega, show w + 2 + j ≤ 2 * w + 1 by omega,
              show w + 2 + j - (w + 2) = j by omega, SimClock.b, hj, simRightCell, lt_irrefl, hst_eq, hst, SL', SR']
          · simp only [hk1, hk2, ↓reduceIte, patchFramed]
            split_ifs with hin
            · unfold simFramedWindow
              by_cases h0 : k.val - pL.val = 0
              · simp only [h0, ↓reduceIte]
              · by_cases hw1 : k.val - pL.val ≤ w
                · simp only [h0, hw1, SimClock.a, show w - (k.val - pL.val - 1) ≤ w by omega, ↓reduceIte, simLeftCell]
                  split_ifs with hl1 hl2
                  · simp [SL', show w - 1 - (k.val - pL.val - 1) ≠ j by omega]
                  · rfl
                  · simp [SL', show w - 1 - (k.val - pL.val - 1) ≠ j by omega]
                · by_cases hw2 : k.val - pL.val = w + 1
                  · simp only [h0, hw1, ↓reduceIte]; simp only [hw2, ↓reduceIte, simWallCell]
                  · by_cases hw3 : k.val - pL.val ≤ 2 * w + 1
                    · have hne_j : k.val - pL.val - (w + 2) ≠ j := fun e => hk2 (Fin.ext (by dsimp [i]; omega))
                      simp only [h0, hw1, hw2, hw3, SimClock.b, show k.val - pL.val - (w + 2) < w by omega, ↓reduceIte, simRightCell]
                      split_ifs <;> simp [SR', hne_j, hst_eq]
                    · simp only [h0, hw1, hw2, hw3, ↓reduceIte]
            · rfl
      simpa [cPair, hτ, heq_cfg] using simGS_bridge hφ i hi hbr
    | true =>
      -- `cPair = .oiPair j`: bond `(pL + 2*w + 1 - j, pL + 2*w + 2 - j)` holds `(hPair true false (SL j) (SR j), rest/srLO)`!
      let i : Fin L := ⟨pL.val + (2 * w + 1 - j), by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      let c_sym : SimSym M := Sum.inr (.hPair true false a' b')
      let d_sym := patchFramed zStar pL true w SL SR (.oiPair j) ⟨i.val + 1, hi⟩
      have hbr : simBridge M (patchFramed zStar pL true w SL SR (.oiPair j) i)
          (patchFramed zStar pL true w SL SR (.oiPair j) ⟨i.val + 1, hi⟩) c_sym d_sym = true := by
        have hL : patchFramed zStar pL true w SL SR (.oiPair j) i = Sum.inr (.hPair true false (SL j) (SR j)) := by
          simp [patchFramed, i, show pL.val ≤ pL.val + (2 * w + 1 - j) ∧ pL.val + (2 * w + 1 - j) ≤ pL.val + (2 * w + 2) by omega,
            simFramedWindow, show 2 * w + 1 - j ≠ 0 by omega, show ¬ (2 * w + 1 - j ≤ w) by omega,
            show 2 * w + 1 - j ≠ w + 1 by omega, show 2 * w + 1 - j ≤ 2 * w + 1 by omega,
            show 2 * w + 1 - j - (w + 2) = w - 1 - j by omega, SimClock.b, show w - 1 - j < w by omega,
            simRightCell, hst]
        rw [hL]
        by_cases hj0 : j = 0
        · subst hj0
          have hR : d_sym = Sum.inl (.rest false) := by
            simp [d_sym, patchFramed, i,
              show pL.val ≤ pL.val + (2 * w + 1) + 1 by omega,
              show pL.val + (2 * w + 1) + 1 ≤ pL.val + (2 * w + 2) by omega,
              show pL.val + (2 * w + 1) + 1 - pL.val = 2 * w + 2 by omega,
              simFramedWindow, show ¬ (2 * w + 2 ≤ w) by omega,
              show 2 * w + 2 ≠ w + 1 by omega, show ¬ (2 * w + 2 ≤ 2 * w + 1) by omega]
          change simBridge M _ d_sym c_sym d_sym = true
          rw [hR]; simp [c_sym, simBridge, hrew]
        · have hR : d_sym = Sum.inr (.srLO (SR (j - 1)) (stAtFn SL SR (j - 1))) := by
            simp [d_sym, patchFramed, i, show pL.val ≤ pL.val + (2 * w + 1 - j) + 1 ∧ pL.val + (2 * w + 1 - j) + 1 ≤ pL.val + (2 * w + 2) by omega,
              show pL.val + (2 * w + 1 - j) + 1 - pL.val = 2 * w + 2 - j by omega,
              simFramedWindow, show 2 * w + 2 - j ≠ 0 by omega, show ¬ (2 * w + 2 - j ≤ w) by omega,
              show 2 * w + 2 - j ≠ w + 1 by omega, show 2 * w + 2 - j ≤ 2 * w + 1 by omega,
              show 2 * w + 2 - j - (w + 2) = w - j by omega, SimClock.b, show w - j < w by omega,
              simRightCell, show ¬ (w - j < w - 1 - j) by omega, show w - j ≠ w - 1 - j by omega,
              show w - 1 - (w - j) = j - 1 by omega]
          change simBridge M _ d_sym c_sym d_sym = true
          rw [hR]; simp [c_sym, simBridge, hrew]
      have heq_cfg : patchFramed zStar pL true w SL' SR' (.oiPair j) =
          setTwoSymSim (patchFramed zStar pL true w SL SR (.oiPair j)) i hi c_sym d_sym := by
        funext k; simp only [setTwoSymSim]
        by_cases hk1 : k = i
        · subst hk1; simp only [↓reduceIte, c_sym, patchFramed, i,
            show pL.val ≤ pL.val + (2 * w + 1 - j) ∧ pL.val + (2 * w + 1 - j) ≤ pL.val + (2 * w + 2) by omega,
            and_self, Nat.add_sub_cancel_left,
            simFramedWindow, show 2 * w + 1 - j ≠ 0 by omega, show ¬ (2 * w + 1 - j ≤ w) by omega,
            show 2 * w + 1 - j ≠ w + 1 by omega, show 2 * w + 1 - j ≤ 2 * w + 1 by omega,
            show 2 * w + 1 - j - (w + 2) = w - 1 - j by omega, SimClock.b, show w - 1 - j < w by omega,
            simRightCell, lt_irrefl, hst_eq, hst, SL', SR']
        · by_cases hk2 : k = ⟨i.val + 1, hi⟩
          · subst hk2; simp only [hk1, ↓reduceIte, d_sym, patchFramed, i,
              show pL.val ≤ pL.val + (2 * w + 1 - j) + 1 ∧ pL.val + (2 * w + 1 - j) + 1 ≤ pL.val + (2 * w + 2) by omega,
              and_self, show pL.val + (2 * w + 1 - j) + 1 - pL.val = 2 * w + 2 - j by omega]
            by_cases hj0 : j = 0
            · subst hj0; simp [simFramedWindow, show ¬ (2 * w + 2 ≤ w) by omega,
                show 2 * w + 2 ≠ w + 1 by omega, show ¬ (2 * w + 2 ≤ 2 * w + 1) by omega]
            · simp [simFramedWindow, show 2 * w + 2 - j ≠ 0 by omega, show ¬ (2 * w + 2 - j ≤ w) by omega,
                show 2 * w + 2 - j ≠ w + 1 by omega, show 2 * w + 2 - j ≤ 2 * w + 1 by omega,
                show 2 * w + 2 - j - (w + 2) = w - j by omega, SimClock.b, show w - j < w by omega,
                simRightCell, show ¬ (w - j < w - 1 - j) by omega, show w - j ≠ w - 1 - j by omega,
                SR', show w - 1 - (w - j) ≠ j by omega, hst_eq]
          · simp only [hk1, hk2, ↓reduceIte, patchFramed]
            split_ifs with hin
            · unfold simFramedWindow
              by_cases h0 : k.val - pL.val = 0
              · simp only [h0, ↓reduceIte]
              · by_cases hw1 : k.val - pL.val ≤ w
                · simp only [h0, hw1, SimClock.a, show w - (k.val - pL.val - 1) ≤ w by omega, ↓reduceIte, simLeftCell]
                  split_ifs with hl1 hl2
                  · simp [SL', show k.val - pL.val - 1 ≠ j by omega]
                  · rfl
                  · simp [SL', show k.val - pL.val - 1 ≠ j by omega]
                · by_cases hw2 : k.val - pL.val = w + 1
                  · simp only [h0, hw1, ↓reduceIte]; simp only [hw2, ↓reduceIte, simWallCell]
                  · by_cases hw3 : k.val - pL.val ≤ 2 * w + 1
                    · have hne_j : k.val - pL.val - (w + 2) ≠ w - 1 - j := fun e => hk1 (Fin.ext (by dsimp [i]; omega))
                      simp only [h0, hw1, hw2, hw3, SimClock.b, show k.val - pL.val - (w + 2) < w by omega, ↓reduceIte, simRightCell]
                      split_ifs <;> simp [SR', show w - 1 - (k.val - pL.val - (w + 2)) ≠ j by omega, hst_eq]
                    · simp only [h0, hw1, hw2, hw3, ↓reduceIte]
            · rfl
      simpa [cPair, hτ, heq_cfg] using simGS_bridge hφ i hi hbr
  -- Step 3: `φ (patchFramed SL' SR' cPair) = φ zStar ≠ 0` forces `M.allowed a' b' = true` -> `PairStackOk w SL' SR'`!
  have hne' : φ (patchFramed zStar pL τ w SL' SR' cPair) ≠ 0 := by rw [h2, h1]; exact hzStar
  have hal' : M.allowed a' b' = true := by
    cases hτ : τ with
    | false =>
      have hadj := simGS_allowed hφ hne' ⟨pL.val + (w + 1 + j), by omega⟩ (by dsimp; omega)
      have hR : patchFramed zStar pL false w SL' SR' cPair ⟨(⟨pL.val + (w + 1 + j), by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ =
          Sum.inr (.hPair false false a' b') := by
        simp [cPair, hτ, patchFramed, show pL.val ≤ pL.val + (w + 1 + j) + 1 ∧ pL.val + (w + 1 + j) + 1 ≤ pL.val + (2 * w + 2) by omega,
          show pL.val + (w + 1 + j) + 1 - pL.val = w + 2 + j by omega,
          simFramedWindow, show ¬ (w + 2 + j ≤ w) by omega,
          show w + 2 + j ≠ w + 1 by omega, show w + 2 + j ≤ 2 * w + 1 by omega,
          show w + 2 + j - (w + 2) = j by omega, SimClock.b, hj, simRightCell, hst_eq, hst, SL', SR']
      rw [hτ] at hadj; rw [hR] at hadj
      have hpv := simAllowed_pairValid_right hadj
      simpa [SimBody.pairValid] using hpv
    | true =>
      have hadj := simGS_allowed hφ hne' ⟨pL.val + (2 * w + 1 - j), by omega⟩ (by dsimp; omega)
      have hL : patchFramed zStar pL true w SL' SR' cPair ⟨pL.val + (2 * w + 1 - j), by omega⟩ =
          Sum.inr (.hPair true false a' b') := by
        simp [cPair, hτ, patchFramed, show pL.val + (2 * w + 1 - j) ≤ pL.val + (2 * w + 2) by omega,
          simFramedWindow, show 2 * w + 1 - j ≠ 0 by omega, show ¬ (2 * w + 1 - j ≤ w) by omega,
          show 2 * w + 1 - j ≠ w + 1 by omega, show 2 * w + 1 - j ≤ 2 * w + 1 by omega,
          show 2 * w + 1 - j - (w + 2) = w - 1 - j by omega, SimClock.b, show w - 1 - j < w by omega,
          simRightCell, hst_eq, hst, SL', SR']
      rw [hτ] at hadj; rw [hL] at hadj
      have hpv := simAllowed_pairValid_left hadj
      simpa [SimBody.pairValid] using hpv
  have hok' : PairStackOk w SL' SR' := by
    refine ⟨by rw [hst_eq]; exact hok.1, fun t ht hst_t => ?_⟩
    rw [hst_eq] at hst_t
    by_cases htj : t = j
    · subst htj; simp [SL', SR', hal']
    · simp only [SL', SR', htj, ↓reduceIte]; exact hok.2 t ht hst_t
  -- Step 4: Walk BACKWARD from `(SL', SR', cPair)` to `(SL', SR', .rest)`!
  have h3 := simGS_patchFramed_eq_rest hφ zStar pL τ w hw hlim SL' SR' hok' cPair hcPair
  rw [← h3, h2, h1]


/-! #### Part 2D: Bounded-Run Frustration Upper Bound (`simLift_frustOfBoundedRuns`) -/

private lemma stAtFn_eq_false_iff_p2 {M : WallLift} (SL SR : ℕ → M.Sym) :
    ∀ k : ℕ, stAtFn SL SR k = false ↔ ∀ t < k, (SL t).isLeft = false ∧ (SR t).isLeft = false := by
  intro k
  induction k with
  | zero => simp [stAtFn]
  | succ k ih =>
    simp only [stAtFn, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨⟨hprev, hL⟩, hR⟩ t ht
      by_cases hlt : t < k
      · exact hprev t hlt
      · have heq : t = k := by omega
        subst heq; exact ⟨hL, hR⟩
    · intro hall
      exact ⟨⟨fun t ht => hall t (by omega), (hall k (Nat.lt_succ_self k)).1⟩,
        (hall k (Nat.lt_succ_self k)).2⟩

private lemma iterate_two_mono {U : ℕ → ℕ} (hU2 : ∀ n, 1 ≤ n → 2 ≤ U n) (hUMono : Monotone U) :
    Monotone (fun n => U^[n] 2) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  induction n with
  | zero => exact hU2 2 (by omega)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hUMono ih

/-- **Master Bounded-Run Frustration Upper Bound for `SimLift_v3(M)`**:
    if `M` has bounded-run frustration bound `U` (`Monotone U`, `∀ n ≥ 1, 2 ≤ U n`), then on ANY
    length `L ≥ (U^[wmax] 2 + 5) * (wmax + 1)` and ANY wall-mask avoiding `wmax + 1` consecutive
    body sites, `simLift M` admits NO nonzero ground state! -/
theorem not_exists_simGroundState_of_boundedRuns {M : WallLift} {U : ℕ → ℕ}
    (hU : M.FrustOfBoundedRuns U) (hU2 : ∀ n, 1 ≤ n → 2 ≤ U n) (hUMono : Monotone U)
    {wmax L : ℕ} (hw : 1 ≤ wmax) (hL : (U^[wmax] 2 + 5) * (wmax + 1) ≤ L)
    (mask : Fin L → Bool)
    (hno : ∀ start : ℕ, (hst : start + (wmax + 1) ≤ L) →
      ∃ off : Fin (wmax + 1), mask ⟨start + off.val, by have := off.isLt; omega⟩ = true) :
    ¬ ∃ φ, (simLift M).IsGroundState L mask φ := by
  classical
  rintro ⟨φ, hφ⟩
  -- 1. Extract an initial nonzero support configuration `z₀`.
  have hz0_ex : ∃ z₀ : Fin L → SimSym M, φ z₀ ≠ 0 := by
    by_contra hall; exact hφ.1 (funext fun z₀ => by_contra fun hne => hall ⟨z₀, hne⟩)
  rcases hz0_ex with ⟨z₀, hz₀⟩
  -- 2. Collect wall positions `W` in strictly increasing order `p : Fin W.card ↪o Fin L`.
  let W : Finset (Fin L) := Finset.univ.filter fun i => mask i = true
  let p : Fin W.card ↪o Fin L := W.orderEmbOfFin rfl
  have hp_mask : ∀ m : Fin W.card, mask (p m) = true := by
    intro m
    have hmem : p m ∈ W := Finset.orderEmbOfFin_mem W rfl m
    exact (Finset.mem_filter.mp hmem).2
  have hp_body : ∀ (m : Fin W.card) (hm : m.val + 1 < W.card) (k : Fin L),
      (p m).val < k.val → k.val < (p ⟨m.val + 1, hm⟩).val → mask k = false := by
    intro m hm k hk1 hk2
    cases hMk : mask k
    · rfl
    · exfalso
      have hkW : k ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMk⟩
      have hr : k ∈ Set.range p := by rw [Finset.range_orderEmbOfFin]; exact hkW
      rcases hr with ⟨j, hj⟩
      have hlt1 : m < j := p.lt_iff_lt.mp (by rw [hj]; exact hk1)
      have hlt2 : j < ⟨m.val + 1, hm⟩ := p.lt_iff_lt.mp (by rw [hj]; exact hk2)
      have h1 : m.val < j.val := hlt1
      have h2 : j.val < m.val + 1 := hlt2
      omega
  have hp_gap_lo : ∀ (m : Fin W.card) (hm : m.val + 1 < W.card),
      (p m).val + 2 ≤ (p ⟨m.val + 1, hm⟩).val := by
    intro m hm
    have hlt : (p m).val < (p ⟨m.val + 1, hm⟩).val := p.lt_iff_lt.mpr (by show m.val < m.val + 1; omega)
    by_contra hle
    have heq : (p ⟨m.val + 1, hm⟩).val = (p m).val + 1 := by omega
    have hi : (p m).val + 1 < L := by have := (p ⟨m.val + 1, hm⟩).isLt; omega
    have hok := simGS_allowed hφ hz₀ (p m) hi
    have e : (⟨(p m).val + 1, hi⟩ : Fin L) = p ⟨m.val + 1, hm⟩ := Fin.ext heq.symm
    rw [e] at hok
    have h1 : (z₀ (p m)).isLeft = true := (hφ.2.1 z₀ hz₀ (p m)).trans (hp_mask m)
    have h2 : (z₀ (p ⟨m.val + 1, hm⟩)).isLeft = true :=
      (hφ.2.1 z₀ hz₀ (p ⟨m.val + 1, hm⟩)).trans (hp_mask ⟨m.val + 1, hm⟩)
    cases hz1 : z₀ (p m) with
    | inr _ => rw [hz1] at h1; simp at h1
    | inl w1 =>
      cases hz2 : z₀ (p ⟨m.val + 1, hm⟩) with
      | inr _ => rw [hz2] at h2; simp at h2
      | inl w2 => rw [hz1, hz2] at hok; simp [simAllowed] at hok
  have hp_gap_hi : ∀ (m : Fin W.card) (hm : m.val + 1 < W.card),
      (p ⟨m.val + 1, hm⟩).val - (p m).val ≤ wmax + 1 := by
    intro m hm
    by_contra hgt
    have hst : (p m).val + 1 + (wmax + 1) ≤ L := by have := (p ⟨m.val + 1, hm⟩).isLt; omega
    obtain ⟨off, hoff⟩ := hno ((p m).val + 1) hst
    have hbd := hp_body m hm ⟨(p m).val + 1 + off.val, by have := off.isLt; omega⟩
      (by dsimp; omega) (by dsimp; have := off.isLt; omega)
    rw [hoff] at hbd; cases hbd
  -- 3. Lower bound `U^[wmax] 2 + 5 ≤ W.card` by counting one wall per disjoint block of size `wmax + 1`.
  have hW_card : U^[wmax] 2 + 5 ≤ W.card := by
    have hst_fn : ∀ q : Fin (U^[wmax] 2 + 5), q.val * (wmax + 1) + (wmax + 1) ≤ L := by
      intro q
      have hq : q.val + 1 ≤ U^[wmax] 2 + 5 := q.isLt
      have hmul : (q.val + 1) * (wmax + 1) = q.val * (wmax + 1) + (wmax + 1) := by ring
      nlinarith
    let pick : Fin (U^[wmax] 2 + 5) → {x : Fin L // x ∈ W} := fun q =>
      let off := Classical.choose (hno (q.val * (wmax + 1)) (hst_fn q))
      ⟨⟨q.val * (wmax + 1) + off.val, by have := off.isLt; have := hst_fn q; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hno (q.val * (wmax + 1)) (hst_fn q))⟩⟩
    have hinj : Function.Injective pick := by
      intro q₁ q₂ heq
      have hv : (pick q₁).1.val = (pick q₂).1.val := congr_arg (fun y => y.1.val) heq
      dsimp only [pick] at hv
      set o1 := Classical.choose (hno (q₁.val * (wmax + 1)) (hst_fn q₁))
      set o2 := Classical.choose (hno (q₂.val * (wmax + 1)) (hst_fn q₂))
      have hd1 : (q₁.val * (wmax + 1) + o1.val) / (wmax + 1) = q₁.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt o1.isLt, zero_add]
      have hd2 : (q₂.val * (wmax + 1) + o2.val) / (wmax + 1) = q₂.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt o2.isLt, zero_add]
      exact Fin.ext (by rw [← hd1, hv, hd2])
    have hle := Fintype.card_le_of_injective pick hinj
    simpa [Fintype.card_coe] using hle
  -- 4. Collapse all interior walls `1 ≤ m ≤ W.card - 2` to `.rest` by strong induction on `interiorPot`!
  let interiorPot (z : Fin L → SimSym M) : ℕ :=
    ∑ m : Fin W.card,
      if hm : 0 < m.val ∧ m.val + 1 < W.card then
        simWallPot z (p ⟨m.val - 1, by omega⟩) (p m) (p ⟨m.val + 1, hm.2⟩)
      else 0
  have hcollapse : ∀ N : ℕ, ∀ z : Fin L → SimSym M, interiorPot z = N → φ z ≠ 0 →
      ∃ z' : Fin L → SimSym M, φ z' ≠ 0 ∧
        ∀ m : Fin W.card, 0 < m.val → m.val + 1 < W.card → isRestWallSim (z' (p m)) = true := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro z hN hz
      by_cases hall_rest : ∀ m : Fin W.card, 0 < m.val → m.val + 1 < W.card → isRestWallSim (z (p m)) = true
      · exact ⟨z, hz, hall_rest⟩
      · have ⟨m₀, hm0_lo, hm0_hi, hact0⟩ : ∃ m : Fin W.card, 0 < m.val ∧ m.val + 1 < W.card ∧ ¬ isRestWallSim (z (p m)) = true := by
          by_contra hno; apply hall_rest; intro m h1 h2; by_contra h3; exact hno ⟨m, h1, h2, h3⟩
        have hact0' : isRestWallSim (z (p m₀)) = false := by
          cases h : isRestWallSim (z (p m₀)); rfl; exact absurd h hact0
        let mL : Fin W.card := ⟨m₀.val - 1, by omega⟩
        let mR : Fin W.card := ⟨m₀.val + 1, hm0_hi⟩
        have hmask_z : ∀ k : Fin L, (z k).isLeft = mask k := hφ.2.1 z hz
        obtain ⟨i, hi, c, d, hbwd, hdec, hi_lo, hi_hi, h_pL_fix, h_pR_fix, hL_i, hR_i, hL_i1, hR_i1⟩ :=
          activeWall_bwd_step_sim (simGS_allowed hφ hz) (p mL) (p m₀) (p mR)
            (by simpa [mL, show m₀.val - 1 + 1 = m₀.val by omega] using hp_gap_lo mL (by dsimp [mL]; omega))
            (hp_gap_lo m₀ hm0_hi)
            (by rw [hmask_z, hp_mask]) hact0'
            (by rw [hmask_z, hp_mask]) (by rw [hmask_z, hp_mask])
            (fun k hk1 hk2 => by
              rw [hmask_z]; exact hp_body mL (by dsimp [mL]; omega) k hk1
                (by simpa [mL, show m₀.val - 1 + 1 = m₀.val by omega] using hk2))
            (fun k hk1 hk2 => by rw [hmask_z]; exact hp_body m₀ hm0_hi k hk1 hk2)
        let z' := setTwoSymSim z i hi c d
        have hz' : φ z' ≠ 0 := by rw [simGS_detBwd hφ i hi hbwd]; exact hz
        have hother : ∀ m : Fin W.card, m ≠ m₀ →
            (if hm : 0 < m.val ∧ m.val + 1 < W.card then
              simWallPot z' (p ⟨m.val - 1, by omega⟩) (p m) (p ⟨m.val + 1, hm.2⟩) else 0) =
            (if hm : 0 < m.val ∧ m.val + 1 < W.card then
              simWallPot z (p ⟨m.val - 1, by omega⟩) (p m) (p ⟨m.val + 1, hm.2⟩) else 0) := by
          intro m hne
          by_cases hm : 0 < m.val ∧ m.val + 1 < W.card
          · simp only [hm]
            let pmL := p ⟨m.val - 1, by omega⟩
            let pm := p m
            let pmR := p ⟨m.val + 1, hm.2⟩
            have hgap1 : pmL.val < pm.val := p.lt_iff_lt.mpr (by show m.val - 1 < m.val; omega)
            have hgap2 : pm.val < pmR.val := p.lt_iff_lt.mpr (by show m.val < m.val + 1; omega)
            have hne_val : m.val ≠ m₀.val := fun e => hne (Fin.ext e)
            have hw_eq : z' pm = z pm := by
              by_cases h1 : pm = i
              · simp only [z', setTwoSymSim, h1, ↓reduceIte]
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have hle_pL : pm.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val ≤ m₀.val - 1; omega)
                  have heq_pL : i.val = (p mL).val := by rw [← h1]; omega
                  exact h_pL_fix heq_pL
                · have hge_pR : (p mR).val ≤ pm.val := p.le_iff_le.mpr (by show m₀.val + 1 ≤ m.val; omega)
                  rw [h1] at hge_pR; omega
              · by_cases h2 : pm = ⟨i.val + 1, hi⟩
                · have hne_i : (⟨i.val + 1, hi⟩ : Fin L) ≠ i := fun e => by
                    have := congr_arg Fin.val e; dsimp at this; omega
                  simp only [z', setTwoSymSim, h2, hne_i, ↓reduceIte]
                  rcases lt_or_gt_of_ne hne_val with hlt | hgt
                  · have hle_pL : pm.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val ≤ m₀.val - 1; omega)
                    rw [h2] at hle_pL; dsimp at hle_pL; omega
                  · have hge_pR : (p mR).val ≤ pm.val := p.le_iff_le.mpr (by show m₀.val + 1 ≤ m.val; omega)
                    have heq_pR : i.val + 1 = (p mR).val := by rw [h2] at hge_pR; dsimp at hge_pR; omega
                    exact h_pR_fix heq_pR
                · simp only [z', setTwoSymSim, h1, h2, ↓reduceIte]
            refine simWallPot_eq_of_no_zone_touch z z' pmL pm pmR hgap1 hgap2 hw_eq ?_ ?_
            · intro k hk1 hk2
              by_cases h1 : k = i
              · rw [h1] at hk1 hk2 ⊢; right
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have hle_pL : pm.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val ≤ m₀.val - 1; omega)
                  omega
                · have hge_w : (p m₀).val ≤ pmL.val := p.le_iff_le.mpr (by show m₀.val ≤ m.val - 1; omega)
                  simp only [z', setTwoSymSim, ↓reduceIte]; exact hR_i (by omega) (by omega)
              · by_cases h2 : k = ⟨i.val + 1, hi⟩
                · subst h2; dsimp at hk1 hk2; right
                  rcases lt_or_gt_of_ne hne_val with hlt | hgt
                  · have hle_pL : pm.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val ≤ m₀.val - 1; omega)
                    omega
                  · have hge_w : (p m₀).val ≤ pmL.val := p.le_iff_le.mpr (by show m₀.val ≤ m.val - 1; omega)
                    have hlt_pR : i.val + 1 < (p mR).val := by
                      by_cases hm_adj : m.val = m₀.val + 1
                      · have hpm_eq : pm = p mR := congr_arg p (Fin.ext hm_adj)
                        rw [hpm_eq] at hk2; exact hk2
                      · have hpmL_ge : (p mR).val ≤ pmL.val := p.le_iff_le.mpr (by show m₀.val + 1 ≤ m.val - 1; omega)
                        omega
                    simp only [z', setTwoSymSim, h1, ↓reduceIte]; exact hR_i1 (by omega) hlt_pR
                · left; simp only [z', setTwoSymSim, h1, h2, ↓reduceIte]
            · intro k hk1 hk2
              by_cases h1 : k = i
              · rw [h1] at hk1 hk2 ⊢; right
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have hle_w : pmR.val ≤ (p m₀).val := p.le_iff_le.mpr (by show m.val + 1 ≤ m₀.val; omega)
                  have hgt_pL : (p mL).val < i.val := by
                    by_cases hm_adj : m.val = m₀.val - 1
                    · have hpm_eq : pm = p mL := congr_arg p (Fin.ext hm_adj)
                      rw [hpm_eq] at hk1; exact hk1
                    · have hpmR_le : pmR.val ≤ (p mL).val := p.le_iff_le.mpr (by show m.val + 1 ≤ m₀.val - 1; omega)
                      omega
                  simp only [z', setTwoSymSim, ↓reduceIte]; exact hL_i hgt_pL (by omega)
                · have hge_pR : (p mR).val ≤ pm.val := p.le_iff_le.mpr (by show m₀.val + 1 ≤ m.val; omega)
                  omega
              · by_cases h2 : k = ⟨i.val + 1, hi⟩
                · subst h2; dsimp at hk1 hk2; right
                  rcases lt_or_gt_of_ne hne_val with hlt | hgt
                  · have hle_w : pmR.val ≤ (p m₀).val := p.le_iff_le.mpr (by show m.val + 1 ≤ m₀.val; omega)
                    have hgt_pL : (p mL).val < i.val + 1 := by omega
                    simp only [z', setTwoSymSim, h1, ↓reduceIte]; exact hL_i1 hgt_pL (by omega)
                  · have hge_pR : (p mR).val ≤ pm.val := p.le_iff_le.mpr (by show m₀.val + 1 ≤ m.val; omega)
                    omega
                · left; simp only [z', setTwoSymSim, h1, h2, ↓reduceIte]
          · simp [hm]
        have hlt_pot : interiorPot z' < interiorPot z := by
          apply Finset.sum_lt_sum
          · intro m _
            by_cases hm : m = m₀
            · subst hm; simp only [hm0_lo, hm0_hi, and_self, ↓reduceDIte]; exact le_of_lt hdec
            · exact le_of_eq (hother m hm)
          · refine ⟨m₀, Finset.mem_univ _, ?_⟩
            simp only [hm0_lo, hm0_hi, and_self, ↓reduceDIte]; exact hdec
        exact ih (interiorPot z') (by omega) z' rfl hz'
  obtain ⟨zStar, hzStar, hrest_int⟩ := hcollapse (interiorPot z₀) z₀ rfl hz₀
  -- 5. Extract resting wall types `τAt m` (`1 ≤ m ≤ W.card - 2`) and pure-`uCell` interior segments!
  have hwall_type : ∀ m : Fin W.card, 0 < m.val → m.val + 1 < W.card →
      ∃ τ : Bool, zStar (p m) = Sum.inl (.rest τ) := by
    intro m hm1 hm2
    have hr := hrest_int m hm1 hm2
    cases h : zStar (p m) with
    | inr _ => rw [h] at hr; simp [isRestWallSim] at hr
    | inl w => rw [h] at hr; cases w <;> simp [isRestWallSim] at hr; exact ⟨_, rfl⟩
  let τAt (m : ℕ) (hm1 : 0 < m) (hm2 : m + 1 < W.card) : Bool :=
    Classical.choose (hwall_type ⟨m, by omega⟩ hm1 hm2)
  have hτAt_spec : ∀ m (hm1 : 0 < m) (hm2 : m + 1 < W.card),
      zStar (p ⟨m, by omega⟩) = Sum.inl (.rest (τAt m hm1 hm2)) := fun m hm1 hm2 =>
    Classical.choose_spec (hwall_type ⟨m, by omega⟩ hm1 hm2)
  have hseg_pure : ∀ s (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card),
      simRPar (τAt s (by omega) (by omega)) = simLPar (τAt (s + 1) (by omega) (by omega)) ∧
      ∀ k : Fin L, (p ⟨s, by omega⟩).val < k.val → k.val < (p ⟨s + 1, by omega⟩).val →
        ∃ u : M.Sym, zStar k = Sum.inr (.uCell (simRPar (τAt s (by omega) (by omega))) u) := by
    intro s hs1 hs2
    exact segment_pure_u_of_rest_walls_sim (simGS_allowed hφ hzStar)
      (p ⟨s, by omega⟩) (p ⟨s + 1, by omega⟩) (hp_gap_lo ⟨s, by omega⟩ (by dsimp; omega))
      (τAt s (by omega) (by omega)) (τAt (s + 1) (by omega) (by omega))
      (hτAt_spec s (by omega) (by omega)) (hτAt_spec (s + 1) (by omega) (by omega))
      (fun k hk1 hk2 => by
        have hmask_zStar : ∀ j : Fin L, (zStar j).isLeft = mask j := hφ.2.1 zStar hzStar
        rw [hmask_zStar]; exact hp_body ⟨s, by omega⟩ (by dsimp; omega) k hk1 hk2)
  have hτ_alt : ∀ s (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card),
      τAt (s + 1) (by omega) (by omega) = !(τAt s (by omega) (by omega)) := by
    intro s hs1 hs2
    have hp := (hseg_pure s hs1 hs2).1
    cases h1 : τAt s (by omega) (by omega) <;> cases h2 : τAt (s + 1) (by omega) (by omega) <;>
      (rw [h1, h2] at hp; simp [simRPar, simLPar] at hp ⊢)
  -- 6. Forward verification at every interior wall `2 ≤ m ≤ W.card - 3`: ALL interior segments share width `w` (`1 ≤ w ≤ wmax`)!
  let segWidth (s : ℕ) (hs2 : s + 1 < W.card) : ℕ :=
    (p ⟨s + 1, hs2⟩).val - (p ⟨s, by omega⟩).val - 1
  let segSym (s : ℕ) (r : ℕ) : M.Sym :=
    if hs : 1 ≤ s ∧ s + 2 < W.card then
      if hr : r < (p ⟨s + 1, by omega⟩).val - (p ⟨s, by omega⟩).val - 1 then
        match zStar ⟨(p ⟨s, by omega⟩).val + 1 + r, by have := (p ⟨s + 1, by omega⟩).isLt; omega⟩ with
        | Sum.inr (.uCell _ u) => u
        | _ => Classical.arbitrary M.Sym
      else Classical.arbitrary M.Sym
    else Classical.arbitrary M.Sym
  have hsegSym_eq : ∀ s (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card) r (hr : r < segWidth s (by omega)),
      zStar ⟨(p ⟨s, by omega⟩).val + 1 + r, by have := (p ⟨s + 1, by omega⟩).isLt; dsimp only [segWidth] at hr; omega⟩ =
        Sum.inr (.uCell (simRPar (τAt s (by omega) (by omega))) (segSym s r)) := by
    intro s hs1 hs2 r hr
    obtain ⟨_, hallU⟩ := hseg_pure s hs1 hs2
    obtain ⟨u, hzu⟩ := hallU ⟨(p ⟨s, by omega⟩).val + 1 + r, by have := (p ⟨s + 1, by omega⟩).isLt; dsimp only [segWidth] at hr; omega⟩
      (by dsimp; omega) (by dsimp only [segWidth] at hr; dsimp; omega)
    have hsb : segSym s r = u := by
      simp only [segSym, hs1, hs2, and_self, ↓reduceDIte,
        show r < (p ⟨s + 1, by omega⟩).val - (p ⟨s, by omega⟩).val - 1 from hr, hzu]
    rw [hsb]; exact hzu
  have hwall_eq_w : ∀ m (hm1 : 2 ≤ m) (hm2 : m + 2 < W.card),
      segWidth (m - 1) (by omega) = segWidth m (by omega) := by
    intro m hm1 hm2
    have hm_sub : m - 1 + 1 = m := by omega
    have hτL : τAt (m - 1) (by omega) (by omega) = !(τAt m (by omega) (by omega)) := by
      have := hτ_alt (m - 1) (by omega) (by omega)
      simp only [hm_sub] at this; rw [this, Bool.not_not]
    have hτR : τAt (m + 1) (by omega) (by omega) = !(τAt m (by omega) (by omega)) :=
      hτ_alt m (by omega) hm2
    have hparL : simRPar (τAt (m - 1) (by omega) (by omega)) = simLPar (τAt m (by omega) (by omega)) := by
      simpa [hm_sub] using (hseg_pure (m - 1) (by omega) (by omega)).1
    have hfv := forward_sim_equal_widths_and_pairOk hφ zStar hzStar
      (p ⟨m - 1, by omega⟩) (p ⟨m, by omega⟩) (p ⟨m + 1, by omega⟩)
      (by simpa [hm_sub] using hp_gap_lo ⟨m - 1, by omega⟩ (by dsimp; omega))
      (hp_gap_lo ⟨m, by omega⟩ (by dsimp; omega))
      (τAt m (by omega) (by omega))
      (by rw [hτAt_spec (m - 1) (by omega) (by omega), hτL])
      (hτAt_spec m (by omega) (by omega))
      (by rw [hτAt_spec (m + 1) (by omega) (by omega), hτR])
      (segSym (m - 1)) (segSym m)
      (fun r hr => by
        have hr' : r < segWidth (m - 1) (by omega) := by simp [segWidth, hm_sub]; exact hr
        have h := hsegSym_eq (m - 1) (by omega) (by omega) r hr'
        rwa [hparL] at h)
      (fun r hr => hsegSym_eq m (by omega) hm2 r hr)
    simpa [segWidth, hm_sub] using hfv.1
  let w := segWidth 1 (by omega)
  have hw_lo : 1 ≤ w := by
    have := hp_gap_lo ⟨1, by omega⟩ (by dsimp; omega); dsimp [w, segWidth] at this ⊢; omega
  have hw_hi : w ≤ wmax := by
    have := hp_gap_hi ⟨1, by omega⟩ (by dsimp; omega); dsimp [w, segWidth] at this ⊢; omega
  have hsegW_eq : ∀ {a b} {ha hb}, a = b → segWidth a ha = segWidth b hb := by rintro a _ _ _ rfl; rfl
  have hwidth_const : ∀ s (hs1 : 1 ≤ s) (hs2 : s + 2 < W.card), segWidth s (by omega) = w := by
    intro s hs1 hs2
    have haux : ∀ d (hd : 1 + d + 2 < W.card), segWidth (1 + d) (by omega) = w := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hstep := hwall_eq_w (1 + d + 1) (by omega) (by omega)
        rw [hsegW_eq (a := 1 + d + 1 - 1) (b := 1 + d) (hb := by omega) (by omega)] at hstep
        rw [hsegW_eq (a := 1 + (d + 1)) (b := 1 + d + 1) (hb := by omega) (by omega), ← hstep]
        exact hprev
    rw [hsegW_eq (a := s) (b := 1 + (s - 1)) (hb := by omega) (by omega)]
    exact haux (s - 1) (by omega)
  -- 7. Closed-form interior wall positions `p (s + 1) = pBase + s * (w + 1)` for all `s ≤ K := W.card - 3`!
  let K : ℕ := W.card - 3
  have hK_eq : K + 3 = W.card := by dsimp [K]; omega
  let pBase : ℕ := (p ⟨1, by omega⟩).val
  have hp_pos : ∀ s (hs : s ≤ K), (p ⟨s + 1, by omega⟩).val = pBase + s * (w + 1) := by
    intro s
    induction s with
    | zero => intro _; simp [pBase]
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      have hw_s := hwidth_const (s + 1) (by omega) (by omega)
      have hgap := hp_gap_lo ⟨s + 1, by omega⟩ (by dsimp; omega)
      dsimp only [segWidth] at hw_s
      have hsucc : (p ⟨s + 1 + 1, by omega⟩).val = (p ⟨s + 1, by omega⟩).val + (w + 1) := by omega
      rw [hsucc, hprev]; ring
  have hpEnd_lt : pBase + K * (w + 1) < L := by
    rw [← hp_pos K le_rfl]; exact (p ⟨K + 1, by omega⟩).isLt
  -- 8. Define `embedStack S` and stack ground state `ψ S := φ (embedStack S)` on `Fin K → Fin w → M.Sym`!
  let embedStack (S : Fin K → Fin w → M.Sym) : Fin L → SimSym M := fun k =>
    if hk : pBase < k.val ∧ k.val < pBase + K * (w + 1) then
      let off := k.val - pBase
      let q := off / (w + 1)
      let rem := off % (w + 1)
      if hrem : rem = 0 then zStar k
      else
        have hq : q < K := Nat.div_lt_of_lt_mul (by
          have : off < K * (w + 1) := by dsimp [off]; omega
          rw [mul_comm]; exact this)
        have hrem_lt : rem < w + 1 := Nat.mod_lt _ (by omega)
        have hr_lt : rem - 1 < w := by
          cases hrm : rem with
          | zero => exact absurd hrm hrem
          | succ r => rw [hrm] at hrem_lt; exact Nat.lt_of_succ_lt_succ hrem_lt
        let par := simRPar (τAt (q + 1) (Nat.succ_pos q) (by linarith))
        let slot : Fin w := if par then ⟨w - 1 - (rem - 1), by omega⟩ else ⟨rem - 1, hr_lt⟩
        Sum.inr (.uCell par (S ⟨q, hq⟩ slot))
    else zStar k
  have hembed_wall : ∀ (S : Fin K → Fin w → M.Sym) (s : ℕ) (hs : s ≤ K),
      embedStack S (p ⟨s + 1, by omega⟩) = Sum.inl (.rest (τAt (s + 1) (by omega) (by omega))) := by
    intro S s hs
    have hval := hp_pos s hs
    simp only [embedStack]
    by_cases hk : pBase < (p ⟨s + 1, by omega⟩).val ∧ (p ⟨s + 1, by omega⟩).val < pBase + K * (w + 1)
    · have hrem0 : ((p ⟨s + 1, by omega⟩).val - pBase) % (w + 1) = 0 := by
        rw [hval, Nat.add_sub_cancel_left, Nat.mul_mod_left]
      simp only [hk, and_self, ↓reduceDIte, hrem0]
      exact hτAt_spec (s + 1) (by omega) (by omega)
    · simp only [hk, ↓reduceDIte]
      exact hτAt_spec (s + 1) (by omega) (by omega)
  have hembed_cell : ∀ (S : Fin K → Fin w → M.Sym) (s : Fin K) (r : ℕ) (hr : r < w),
      let par := simRPar (τAt (s.val + 1) (by omega) (by omega))
      embedStack S ⟨pBase + s.val * (w + 1) + 1 + r, by
        have hs1 : s.val + 1 ≤ K := s.isLt
        have : (s.val + 1) * (w + 1) ≤ K * (w + 1) := Nat.mul_le_mul_right _ hs1
        nlinarith⟩ =
        Sum.inr (.uCell par (S s (if par then ⟨w - 1 - r, by omega⟩ else ⟨r, hr⟩))) := by
    intro S s r hr par
    have hlim : pBase + s.val * (w + 1) + 1 + r < pBase + K * (w + 1) := by
      have hs1 : s.val + 1 ≤ K := s.isLt
      have : (s.val + 1) * (w + 1) ≤ K * (w + 1) := Nat.mul_le_mul_right _ hs1
      nlinarith
    have hk : pBase < pBase + s.val * (w + 1) + 1 + r ∧ pBase + s.val * (w + 1) + 1 + r < pBase + K * (w + 1) :=
      ⟨by omega, hlim⟩
    have hoff : pBase + s.val * (w + 1) + 1 + r - pBase = s.val * (w + 1) + (r + 1) := by omega
    have hq_eq : (s.val * (w + 1) + (r + 1)) / (w + 1) = s.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have hrem_eq : (s.val * (w + 1) + (r + 1)) % (w + 1) = r + 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [embedStack, hk, and_self, ↓reduceDIte, hoff, hrem_eq, show r + 1 ≠ 0 by omega, hq_eq,
      Nat.add_sub_cancel, Fin.eta, par]
  -- Helper: for any `S`, `embedStack S` matches `patchFramed (embedStack S) pL τ_w w SL SR .rest` around wall `p (i + 2)`!
  have hembed_patchFramed : ∀ (S : Fin K → Fin w → M.Sym) (i : Fin K) (hi : i.val + 1 < K),
      let pL : Fin L := p ⟨i.val + 1, by omega⟩
      let τw : Bool := τAt (i.val + 2) (by omega) (by omega)
      let SL : ℕ → M.Sym := fun t => if ht : t < w then S i ⟨t, ht⟩ else Classical.arbitrary M.Sym
      let SR : ℕ → M.Sym := fun t => if ht : t < w then S ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym
      embedStack S = patchFramed (embedStack S) pL τw w SL SR .rest := by
    intro S i hi pL τw SL SR
    have hpL_val : pL.val = pBase + i.val * (w + 1) := hp_pos i.val (by omega)
    have hτL : τAt (i.val + 1) (by omega) (by omega) = !τw := by
      have := hτ_alt (i.val + 1) (by omega) (by omega)
      dsimp only [τw]; rw [this, Bool.not_not]
    have hτR : τAt (i.val + 3) (by omega) (by omega) = !τw := hτ_alt (i.val + 2) (by omega) (by omega)
    funext k; simp only [patchFramed]
    split_ifs with hin
    · unfold simFramedWindow
      by_cases h0 : k.val - pL.val = 0
      · simp only [h0, ↓reduceIte]
        have hk_eq : k = p ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [pL] at h0 hin; omega)
        rw [hk_eq, hembed_wall S i.val (by omega), hτL]
      · by_cases hL : k.val - pL.val ≤ w
        · let r := k.val - pL.val - 1
          have hr : r < w := by omega
          simp only [h0, hL, SimClock.a, show ¬ (w - (k.val - pL.val - 1) ≤ 0) by omega, ↓reduceIte]
          have hk_eq : k = ⟨pBase + i.val * (w + 1) + 1 + r, by
              have hs1 : i.val + 1 ≤ K := i.isLt
              have : (i.val + 1) * (w + 1) ≤ K * (w + 1) := Nat.mul_le_mul_right _ hs1
              have : (i.val + 1) * (w + 1) = i.val * (w + 1) + (w + 1) := by ring
              omega⟩ := Fin.ext (by dsimp [r]; omega)
          conv_lhs => rw [hk_eq]; rw [hembed_cell S i r hr]
          have hpar : simRPar (τAt (i.val + 1) (by omega) (by omega)) = simLPar τw := by
            rw [hτL]; cases τw <;> rfl
          simp only [hpar, SL]
          cases hpl : simLPar τw
          · have hr' : k.val - pL.val - 1 < w := hr
            simp only [hr', Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]; rfl
          · have hr' : w - 1 - (k.val - pL.val - 1) < w := by omega
            simp only [hr', ↓reduceIte, ↓reduceDIte]; rfl
        · by_cases hW : k.val - pL.val = w + 1
          · simp only [h0, hL, ↓reduceIte]; simp only [hW, ↓reduceIte, simWallCell]
            have hk_eq : k = p ⟨i.val + 2, by omega⟩ := Fin.ext (by
              have hp2 : (p ⟨i.val + 2, by omega⟩).val = pBase + (i.val + 1) * (w + 1) := hp_pos (i.val + 1) (by omega)
              have : (i.val + 1) * (w + 1) = i.val * (w + 1) + (w + 1) := by ring
              omega)
            rw [hk_eq, hembed_wall S (i.val + 1) (by omega)]
          · by_cases hR : k.val - pL.val ≤ 2 * w + 1
            · let r := k.val - pL.val - (w + 2)
              have hr : r < w := by omega
              simp only [h0, hL, hW, hR, SimClock.b, Nat.not_lt_zero, ↓reduceIte]
              have hk_eq : k = ⟨pBase + (i.val + 1) * (w + 1) + 1 + r, by
                  have hs1 : i.val + 1 + 1 ≤ K := hi
                  have : (i.val + 1 + 1) * (w + 1) ≤ K * (w + 1) := Nat.mul_le_mul_right _ hs1
                  have : (i.val + 1 + 1) * (w + 1) = (i.val + 1) * (w + 1) + (w + 1) := by ring
                  omega⟩ := Fin.ext (by
                have : (i.val + 1) * (w + 1) = i.val * (w + 1) + (w + 1) := by ring
                dsimp [r]; omega)
              conv_lhs => rw [hk_eq]; rw [hembed_cell S ⟨i.val + 1, hi⟩ r hr]
              simp only [SR, τw]
              cases hpr : simRPar (τAt (i.val + 2) (by omega) (by omega))
              · have hr' : k.val - pL.val - (w + 2) < w := hr
                simp only [hr', Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]; rfl
              · have hr' : w - 1 - (k.val - pL.val - (w + 2)) < w := by omega
                simp only [hr', ↓reduceIte, ↓reduceDIte]; rfl
            · simp only [h0, hL, hW, hR, ↓reduceIte]
              have hk_eq : k = p ⟨i.val + 3, by omega⟩ := Fin.ext (by
                have hp3 : (p ⟨i.val + 3, by omega⟩).val = pBase + (i.val + 2) * (w + 1) := hp_pos (i.val + 2) (by omega)
                have : (i.val + 2) * (w + 1) = i.val * (w + 1) + (2 * w + 2) := by ring
                omega)
              rw [hk_eq, hembed_wall S (i.val + 2) (by omega), hτR]
    · rfl
  -- Helper: updating slot `j` in `(SL, SR)` via `patchFramed` equals `embedStack S'`!
  have hembed_patchFramed_upd : ∀ (S : Fin K → Fin w → M.Sym) (i : Fin K) (hi : i.val + 1 < K)
      (j : Fin w) (c d' : M.Sym),
      let pL : Fin L := p ⟨i.val + 1, by omega⟩
      let τw : Bool := τAt (i.val + 2) (by omega) (by omega)
      let SL : ℕ → M.Sym := fun t => if ht : t < w then S i ⟨t, ht⟩ else Classical.arbitrary M.Sym
      let SR : ℕ → M.Sym := fun t => if ht : t < w then S ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym
      let SL' : ℕ → M.Sym := fun t => if t = j.val then c else SL t
      let SR' : ℕ → M.Sym := fun t => if t = j.val then d' else SR t
      let S' : Fin K → Fin w → M.Sym := fun k t =>
        if k = i ∧ t = j then c else if k = ⟨i.val + 1, hi⟩ ∧ t = j then d' else S k t
      patchFramed (embedStack S) pL τw w SL' SR' .rest = embedStack S' := by
    intro S i hi j c d' pL τw SL SR SL' SR' S'
    have hne_i : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; dsimp at this; omega
    have hS'_eq : embedStack S' = patchFramed (embedStack S') pL τw w
        (fun t => if ht : t < w then S' i ⟨t, ht⟩ else Classical.arbitrary M.Sym)
        (fun t => if ht : t < w then S' ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym) .rest :=
      hembed_patchFramed S' i hi
    rw [hS'_eq]
    funext k; simp only [patchFramed]
    split_ifs with hin
    · unfold simFramedWindow
      by_cases h0 : k.val - pL.val = 0
      · simp only [h0, ↓reduceIte]
      · by_cases hL : k.val - pL.val ≤ w
        · let r := k.val - pL.val - 1
          have hr : r < w := by omega
          simp only [h0, hL, SimClock.a, Nat.le_zero, show k.val - pL.val - 1 = r from rfl,
            show w - r ≠ 0 by omega, ↓reduceIte, SL', SL, S']
          cases hpl : simLPar τw
          · simp only [Bool.false_eq_true, ↓reduceIte, hr, ↓reduceDIte]
            by_cases hrj : r = j.val
            · simp [hrj]
            · have hfin : (⟨r, hr⟩ : Fin w) ≠ j := fun e => hrj (congr_arg Fin.val e)
              simp [hrj, hfin]
          · simp only [↓reduceIte, show w - 1 - r < w by omega, ↓reduceDIte]
            by_cases hrj : w - 1 - r = j.val
            · simp [hrj]
            · have hfin : (⟨w - 1 - r, by omega⟩ : Fin w) ≠ j := fun e => hrj (congr_arg Fin.val e)
              simp [hrj, hfin]
        · by_cases hW : k.val - pL.val = w + 1
          · simp only [h0, hL, ↓reduceIte]; simp only [hW, ↓reduceIte, simWallCell]
          · by_cases hR : k.val - pL.val ≤ 2 * w + 1
            · let r := k.val - pL.val - (w + 2)
              have hr : r < w := by omega
              simp only [h0, hL, hW, hR, SimClock.b, Nat.not_lt_zero, ↓reduceIte,
                SR', SR, S', show k.val - pL.val - (w + 2) = r from rfl]
              cases hpr : simRPar τw
              · simp only [Bool.false_eq_true, ↓reduceIte, hr, ↓reduceDIte]
                by_cases hrj : r = j.val
                · simp [hrj, hne_i.symm]
                · have hfin : (⟨r, hr⟩ : Fin w) ≠ j := fun e => hrj (congr_arg Fin.val e)
                  simp [hrj, hfin]
              · simp only [↓reduceIte, show w - 1 - r < w by omega, ↓reduceDIte]
                by_cases hrj : w - 1 - r = j.val
                · simp [hrj, hne_i.symm]
                · have hfin : (⟨w - 1 - r, by omega⟩ : Fin w) ≠ j := fun e => hrj (congr_arg Fin.val e)
                  simp [hrj, hfin]
            · simp only [h0, hL, hW, hR, ↓reduceIte]
    · -- Outside `[pL, pR]`: `embedStack S k = embedStack S' k` since segment `q ∉ {i, i + 1}`!
      have hpL_val : pL.val = pBase + i.val * (w + 1) := hp_pos i.val (by omega)
      simp only [embedStack]
      by_cases hk : pBase < k.val ∧ k.val < pBase + K * (w + 1)
      · simp only [hk, and_self, ↓reduceDIte]
        by_cases hrem : (k.val - pBase) % (w + 1) = 0
        · simp only [hrem, ↓reduceDIte]
        · simp only [hrem, ↓reduceDIte]
          have hq_ne1 : (k.val - pBase) / (w + 1) ≠ i.val := by
            intro heq
            have hdiv := Nat.div_add_mod (k.val - pBase) (w + 1)
            have hmod_lt := Nat.mod_lt (k.val - pBase) (by omega : 0 < w + 1)
            rw [heq, mul_comm] at hdiv
            apply hin; constructor <;> omega
          have hq_ne2 : (k.val - pBase) / (w + 1) ≠ i.val + 1 := by
            intro heq
            have hdiv := Nat.div_add_mod (k.val - pBase) (w + 1)
            have hmod_lt := Nat.mod_lt (k.val - pBase) (by omega : 0 < w + 1)
            rw [heq] at hdiv
            have : (w + 1) * (i.val + 1) = i.val * (w + 1) + (w + 1) := by ring
            apply hin; constructor <;> omega
          have hfin1 : (⟨(k.val - pBase) / (w + 1), by
              exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ : Fin K) ≠ i :=
            fun e => hq_ne1 (congr_arg Fin.val e)
          have hfin2 : (⟨(k.val - pBase) / (w + 1), by
              exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ : Fin K) ≠ ⟨i.val + 1, hi⟩ :=
            fun e => hq_ne2 (congr_arg Fin.val e)
          simp [S', hfin1, hfin2]
      · simp only [hk, ↓reduceDIte]
  -- Helper: whenever `φ (embedStack S) ≠ 0`, wall `p (i + 2)` yields `PairStackOk w SL SR`!
  have hembed_pairOk : ∀ (S : Fin K → Fin w → M.Sym), φ (embedStack S) ≠ 0 →
      ∀ (i : Fin K) (hi : i.val + 1 < K),
        PairStackOk w
          (fun t => if ht : t < w then S i ⟨t, ht⟩ else Classical.arbitrary M.Sym)
          (fun t => if ht : t < w then S ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym) := by
    intro S hneS i hi
    let pL : Fin L := p ⟨i.val + 1, by omega⟩
    let wpos : Fin L := p ⟨i.val + 2, by omega⟩
    let pR : Fin L := p ⟨i.val + 3, by omega⟩
    let τw : Bool := τAt (i.val + 2) (by omega) (by omega)
    have hpL_val : pL.val = pBase + i.val * (w + 1) := hp_pos i.val (by omega)
    have hwpos_val : wpos.val = pBase + (i.val + 1) * (w + 1) := hp_pos (i.val + 1) (by omega)
    have hpR_val : pR.val = pBase + (i.val + 2) * (w + 1) := hp_pos (i.val + 2) (by omega)
    have hτL : τAt (i.val + 1) (by omega) (by omega) = !τw := by
      have := hτ_alt (i.val + 1) (by omega) (by omega)
      dsimp only [τw]; rw [this, Bool.not_not]
    have hτR : τAt (i.val + 3) (by omega) (by omega) = !τw := hτ_alt (i.val + 2) (by omega) (by omega)
    let Lphys : ℕ → M.Sym := fun r =>
      if hr : r < w then S i (if simLPar τw then ⟨w - 1 - r, by omega⟩ else ⟨r, hr⟩)
      else Classical.arbitrary M.Sym
    let Rphys : ℕ → M.Sym := fun r =>
      if hr : r < w then S ⟨i.val + 1, hi⟩ (if simRPar τw then ⟨w - 1 - r, by omega⟩ else ⟨r, hr⟩)
      else Classical.arbitrary M.Sym
    have hstep1 : (i.val + 1) * (w + 1) = i.val * (w + 1) + (w + 1) := by ring
    have hstep2 : (i.val + 2) * (w + 1) = (i.val + 1) * (w + 1) + (w + 1) := by ring
    have hfv := forward_sim_equal_widths_and_pairOk hφ (embedStack S) hneS pL wpos pR
      (by omega) (by omega) τw
      (by rw [hembed_wall S i.val (by omega), hτL])
      (hembed_wall S (i.val + 1) (by omega))
      (by rw [hembed_wall S (i.val + 2) (by omega), hτR])
      Lphys Rphys
      (fun r hr => by
        have hrw : r < w := by omega
        have hk_eq : (⟨pL.val + 1 + r, by omega⟩ : Fin L) =
            ⟨pBase + i.val * (w + 1) + 1 + r, by
              have hs1 : i.val + 1 ≤ K := i.isLt
              have : (i.val + 1) * (w + 1) ≤ K * (w + 1) := Nat.mul_le_mul_right _ hs1
              omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, hembed_cell S i r hrw]
        simp only [Lphys, hrw, ↓reduceDIte, hτL]
        cases τw <;> rfl)
      (fun r hr => by
        have hrw : r < w := by omega
        have hk_eq : (⟨wpos.val + 1 + r, by omega⟩ : Fin L) =
            ⟨pBase + (i.val + 1) * (w + 1) + 1 + r, by
              have hs1 : i.val + 1 + 1 ≤ K := hi
              have : (i.val + 1 + 1) * (w + 1) ≤ K * (w + 1) := Nat.mul_le_mul_right _ hs1
              omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, hembed_cell S ⟨i.val + 1, hi⟩ r hrw]; simp [Rphys, hrw, τw])
    have hwL_eq : wpos.val - pL.val - 1 = w := by omega
    have hwR_eq : pR.val - wpos.val - 1 = w := by omega
    have hok_raw := hfv.2
    rw [hwL_eq, hwR_eq] at hok_raw
    -- Show `SL_fv` and `SR_fv` agree on all `t < w`!
    have hSL_agree : ∀ t < w,
        (if simLPar τw then Lphys (w - 1 - t) else Lphys t) =
        (if ht : t < w then S i ⟨t, ht⟩ else Classical.arbitrary M.Sym) := by
      intro t ht
      cases hτw : τw
      · simp only [hτw, simLPar, Bool.not_false, ↓reduceIte, Lphys, show w - 1 - t < w by omega, ↓reduceDIte, ht]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp [hτw, simLPar, Lphys, ht]
    have hSR_agree : ∀ t < w,
        (if simRPar τw then Rphys (w - 1 - t) else Rphys t) =
        (if ht : t < w then S ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym) := by
      intro t ht
      cases hτw : τw
      · simp [hτw, simRPar, Rphys, ht]
      · simp only [hτw, simRPar, ↓reduceIte, Rphys, show w - 1 - t < w by omega, ↓reduceDIte, ht]
        congr 1; exact Fin.ext (by dsimp; omega)
    have hst_agree : ∀ k ≤ w,
        stAtFn (fun t => if simLPar τw then Lphys (w - 1 - t) else Lphys t)
               (fun t => if simRPar τw then Rphys (w - 1 - t) else Rphys t) k =
        stAtFn (fun t => if ht : t < w then S i ⟨t, ht⟩ else Classical.arbitrary M.Sym)
               (fun t => if ht : t < w then S ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [stAtFn, ih (by omega), hSL_agree k (by omega), hSR_agree k (by omega)]
    refine ⟨by rw [← hst_agree w le_rfl]; exact hok_raw.1, fun j hj hst => ?_⟩
    rw [← hst_agree j (by omega)] at hst
    have hal := hok_raw.2 j hj hst
    dsimp only at hal
    rwa [hSL_agree j hj, hSR_agree j hj] at hal
  -- 9. Verify all 4 clauses of `IsStackGroundState M w K ψ` and contradict `not_exists_stackGroundState_of_frustOfBoundedRuns`!
  let ψ : (Fin K → Fin w → M.Sym) → ℂ := fun S => φ (embedStack S)
  have hψ_stack : IsStackGroundState M w K ψ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Clause 1: `ψ ≠ 0` (witness `S₀` extracted from `zStar`!)
      let S₀ : Fin K → Fin w → M.Sym := fun s slot =>
        if simRPar (τAt (s.val + 1) (by omega) (by omega)) then
          segSym (s.val + 1) (w - 1 - slot.val)
        else
          segSym (s.val + 1) slot.val
      have hembed0 : embedStack S₀ = zStar := by
        funext k; simp only [embedStack]
        by_cases hk : pBase < k.val ∧ k.val < pBase + K * (w + 1)
        · simp only [hk, and_self, ↓reduceDIte]
          by_cases hrem : (k.val - pBase) % (w + 1) = 0
          · simp only [hrem, ↓reduceDIte]
          · simp only [hrem, ↓reduceDIte]
            let off := k.val - pBase
            let q := off / (w + 1)
            let rem := off % (w + 1)
            have hq : q < K := Nat.div_lt_of_lt_mul (by
              have : off < K * (w + 1) := by dsimp [off]; omega
              rw [mul_comm]; exact this)
            have hrem_lt : rem < w + 1 := Nat.mod_lt _ (by omega)
            have hr_lt : rem - 1 < w := by
              cases hrm : rem with
              | zero => exact absurd hrm hrem
              | succ r => rw [hrm] at hrem_lt; exact Nat.lt_of_succ_lt_succ hrem_lt
            have hdiv : q * (w + 1) + rem = off := by rw [mul_comm]; exact Nat.div_add_mod off (w + 1)
            have hk_eq : k = ⟨(p ⟨q + 1, by dsimp [K] at hq; omega⟩).val + 1 + (rem - 1), by
                have hltL := (p ⟨q + 2, by dsimp [K] at hq; omega⟩).isLt
                have h1 := hp_pos q (by omega)
                have h2 := hp_pos (q + 1) (by omega)
                have hmul : (q + 1) * (w + 1) = q * (w + 1) + (w + 1) := by ring
                linarith⟩ := Fin.ext (by
              have h1 := hp_pos q (by omega)
              have hoff_add : pBase + off = k.val := by dsimp only [off]; omega
              have hrem_pos : 1 ≤ rem := Nat.pos_of_ne_zero hrem
              have hrm : 1 + (rem - 1) = rem := Nat.add_sub_of_le hrem_pos
              dsimp only
              linarith)
            have hr_w : rem - 1 < segWidth (q + 1) (by linarith) := by
              rw [hwidth_const (q + 1) (Nat.succ_pos q) (by linarith)]; exact hr_lt
            have hzu := hsegSym_eq (q + 1) (Nat.succ_pos q) (by linarith) (rem - 1) hr_w
            rw [← hk_eq] at hzu
            rw [hzu]
            change Sum.inr (SimBody.uCell (simRPar (τAt (q + 1) (Nat.succ_pos q) (by linarith)))
              (S₀ ⟨q, hq⟩ (if simRPar (τAt (q + 1) (Nat.succ_pos q) (by linarith)) then ⟨w - 1 - (rem - 1), by omega⟩ else ⟨rem - 1, hr_lt⟩))) = _
            dsimp only [S₀]
            cases hpar : simRPar (τAt (q + 1) (Nat.succ_pos q) (by linarith))
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [↓reduceIte]
              congr 3
              exact Nat.sub_sub_self (Nat.le_sub_one_of_lt hr_lt)
        · simp only [hk, ↓reduceDIte]
      intro h0
      have hv := congr_fun h0 S₀
      simp only [ψ, hembed0, Pi.zero_apply] at hv
      exact hzStar hv
    · -- Clause 2: All-body bond vanishes
      intro S i hi hallBody
      by_contra hne
      have hok := hembed_pairOk S hne i hi
      have hf : stAtFn (fun t => if ht : t < w then S i ⟨t, ht⟩ else Classical.arbitrary M.Sym)
          (fun t => if ht : t < w then S ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym) w = false :=
        (stAtFn_eq_false_iff_p2 _ _ w).mpr fun t ht => by simpa [ht] using hallBody ⟨t, ht⟩
      have h1 := hok.1; rw [hf] at h1; exact Bool.noConfusion h1
    · -- Clause 3: Active forbidden pair vanishes
      intro S i hi j hpre hforb
      by_contra hne
      have hok := hembed_pairOk S hne i hi
      have hst : stAtFn (fun t => if ht : t < w then S i ⟨t, ht⟩ else Classical.arbitrary M.Sym)
          (fun t => if ht : t < w then S ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym) j.val = false :=
        (stAtFn_eq_false_iff_p2 _ _ j.val).mpr fun t ht => by
          have := hpre ⟨t, by omega⟩ ht; simpa [show t < w by omega] using this
      have hal := hok.2 j.val j.isLt hst
      simp only [j.isLt, ↓reduceDIte] at hal
      rw [hforb] at hal; exact Bool.noConfusion hal
    · -- Clause 4: Active rewrite invariance
      intro S i hi j hpre c d' hrew
      let S' : Fin K → Fin w → M.Sym := fun k t =>
        if k = i ∧ t = j then c else if k = ⟨i.val + 1, hi⟩ ∧ t = j then d' else S k t
      change ψ S = ψ S'
      let pL : Fin L := p ⟨i.val + 1, by omega⟩
      let τw : Bool := τAt (i.val + 2) (by omega) (by omega)
      have hlim : pL.val + (2 * w + 2) < L := by
        have h1 := hp_pos i.val (by omega)
        have h2 := hp_pos (i.val + 2) (by omega)
        have h3 := (p ⟨i.val + 3, by omega⟩).isLt
        have : (i.val + 2) * (w + 1) = i.val * (w + 1) + (2 * w + 2) := by ring
        dsimp [pL]; omega
      let SL : ℕ → M.Sym := fun t => if ht : t < w then S i ⟨t, ht⟩ else Classical.arbitrary M.Sym
      let SR : ℕ → M.Sym := fun t => if ht : t < w then S ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym
      let SL' : ℕ → M.Sym := fun t => if t = j.val then c else SL t
      let SR' : ℕ → M.Sym := fun t => if t = j.val then d' else SR t
      have hst : stAtFn SL SR j.val = false :=
        (stAtFn_eq_false_iff_p2 SL SR j.val).mpr fun t ht => by
          have := hpre ⟨t, by omega⟩ ht; simpa [SL, SR, show t < w by omega] using this
      by_cases hS : ψ S = 0
      · by_cases hS' : ψ S' = 0
        · rw [hS, hS']
        · exfalso
          have hok' := hembed_pairOk S' hS' i hi
          have hne_i : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; dsimp at this; omega
          let SL_s' : ℕ → M.Sym := fun t => if ht : t < w then S' i ⟨t, ht⟩ else Classical.arbitrary M.Sym
          let SR_s' : ℕ → M.Sym := fun t => if ht : t < w then S' ⟨i.val + 1, hi⟩ ⟨t, ht⟩ else Classical.arbitrary M.Sym
          have hst' : stAtFn SL_s' SR_s' j.val = false :=
            (stAtFn_eq_false_iff_p2 SL_s' SR_s' j.val).mpr fun t ht => by
              have hnej : (⟨t, by omega⟩ : Fin w) ≠ j := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
              have := hpre ⟨t, by omega⟩ ht
              simpa [SL_s', SR_s', S', show t < w by omega, hnej] using this
          have hrew_rev : M.rew (SL_s' j.val) (SR_s' j.val) (S i j) (S ⟨i.val + 1, hi⟩ j) = true ∨
              M.rew (S i j) (S ⟨i.val + 1, hi⟩ j) (SL_s' j.val) (SR_s' j.val) = true := by
            right; simpa [SL_s', SR_s', S', j.isLt, hne_i.symm] using hrew
          have hbr := forward_sim_bridge_eq hφ (embedStack S') hS' pL τw w hw_lo hlim
            SL_s' SR_s' hok' (hembed_patchFramed S' i hi) j.val j.isLt hst'
            (S i j) (S ⟨i.val + 1, hi⟩ j) hrew_rev
          have hback : (fun k t => if k = i ∧ t = j then S i j
              else if k = ⟨i.val + 1, hi⟩ ∧ t = j then S ⟨i.val + 1, hi⟩ j else S' k t) = S := by
            funext k t; dsimp only [S']; split_ifs with h1 h2
            · rw [h1.1, h1.2]
            · rw [h2.1, h2.2]
            · rfl
          have hupd := hembed_patchFramed_upd S' i hi j (S i j) (S ⟨i.val + 1, hi⟩ j)
          dsimp only at hupd; rw [hback] at hupd
          dsimp only [SL_s', SR_s', pL, τw] at hbr
          rw [hupd] at hbr
          exact hS' (hbr.symm.trans hS)
      · have hok := hembed_pairOk S hS i hi
        have hrew_fwd : M.rew (SL j.val) (SR j.val) c d' = true ∨ M.rew c d' (SL j.val) (SR j.val) = true := by
          left; simpa [SL, SR, j.isLt] using hrew
        have hbr := forward_sim_bridge_eq hφ (embedStack S) hS pL τw w hw_lo hlim
          SL SR hok (hembed_patchFramed S i hi) j.val j.isLt hst c d' hrew_fwd
        have hupd := hembed_patchFramed_upd S i hi j c d'
        dsimp only at hupd hbr
        rw [hupd] at hbr
        exact hbr.symm
  have hU_le : U^[w] 2 ≤ K := by
    have hmono : U^[w] 2 ≤ U^[wmax] 2 := iterate_two_mono hU2 hUMono hw_hi
    dsimp [K]; omega
  exact not_exists_stackGroundState_of_frustOfBoundedRuns hU hU2 hUMono w K hU_le ⟨ψ, hψ_stack⟩

/-- **Higher-Order Frustration Upper-Bound Promotion Theorem**:
    If `M : WallLift` satisfies `M.FrustOfBoundedRuns U` (`Monotone U`, `∀ n ≥ 1, 2 ≤ U n`),
    then `simLift M` satisfies `FrustOfBoundedRuns (fun wmax => (U^[wmax] 2 + 5) * (wmax + 1))`! -/
theorem simLift_frustOfBoundedRuns {M : WallLift} {U : ℕ → ℕ}
    (hU : M.FrustOfBoundedRuns U) (hU2 : ∀ n, 1 ≤ n → 2 ≤ U n) (hUMono : Monotone U) :
    (simLift M).FrustOfBoundedRuns (fun wmax => (U^[wmax] 2 + 5) * (wmax + 1)) :=
  fun _ hw _ hL mask hno => not_exists_simGroundState_of_boundedRuns hU hU2 hUMono hw hL mask hno


/-! ### Part 3: Iterated Higher-Order Functor `ackLift` & Flagship Pentation / Ackermann Theorems -/

/-- The `k`-fold iterated `SimLift_v3` hierarchy starting from Wave 4's 306-state zipper (`zipWallLift`):
    - `ackLift 0 = zipWallLift` (`dim = 306`, growth `2^w`)
    - `ackLift 1 = simLift zipWallLift` (`dim = 2,639,273`, growth `tower w`)
    - `ackLift 2 = simLift^[2] zipWallLift` (`growth = pentation w`)
    - `ackLift k = simLift^[k] zipWallLift` (`dim ≤ 9180^(2^k) / 30`, growth `towerStep k w = Ack(k+3, w-3) + 3`)! -/
def ackLift : ℕ → WallLift
  | 0 => zipWallLift
  | k + 1 => simLift (ackLift k)

lemma ackLift_zero : ackLift 0 = zipWallLift := rfl
lemma ackLift_succ (k : ℕ) : ackLift (k + 1) = simLift (ackLift k) := rfl

lemma ackLift_zero_dim : (ackLift 0).dim = 306 := by
  rw [ackLift_zero]
  exact zipWallLift_dim

lemma ackLift_one_dim : (ackLift 1).dim = 2639273 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, ackLift_succ, simLift_dim, ackLift_zero_dim]
  norm_num

lemma ackLift_dim_ge_30 (k : ℕ) : 30 ≤ (ackLift k).dim := by
  induction k with
  | zero => rw [ackLift_zero_dim]; omega
  | succ k ih => exact le_trans ih (simLift_dim_ge (ackLift k))

lemma ackLift_dim_le_exact (k : ℕ) : 30 * (ackLift k).dim ≤ 9180 ^ (2 ^ k) := by
  induction k with
  | zero => rw [ackLift_zero_dim]; norm_num
  | succ k ih =>
    have hstep : (ackLift (k + 1)).dim ≤ 30 * (ackLift k).dim ^ 2 :=
      simLift_dim_le_30 (ackLift k) (ackLift_dim_ge_30 k)
    calc 30 * (ackLift (k + 1)).dim
        ≤ 30 * (30 * (ackLift k).dim ^ 2) := Nat.mul_le_mul_left 30 hstep
      _ = (30 * (ackLift k).dim) ^ 2 := by ring
      _ ≤ (9180 ^ (2 ^ k)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = 9180 ^ (2 ^ k * 2) := (pow_mul 9180 (2 ^ k) 2).symm
      _ = 9180 ^ (2 ^ (k + 1)) := by rw [pow_succ]

lemma ackLift_dim_le (k : ℕ) : (ackLift k).dim ≤ 9180 ^ (2 ^ k) := by
  have := ackLift_dim_le_exact k; omega

/-- Exact periodic ground-state growth `towerStep k` for `ackLift k`. -/
theorem ackLift_hasPeriodicGS (k : ℕ) : (ackLift k).HasPeriodicGS (towerStep k) := by
  induction k with
  | zero => exact zipWallLift_hasPeriodicGS
  | succ k ih =>
    exact simLift_hasPeriodicGS ih (fun _ hw => two_le_towerStep hw) (towerStep_mono_right k)

/-- Existence of a finite monotone bounded-run frustration bound for every `ackLift k`. -/
theorem ackLift_frustOfBoundedRuns (k : ℕ) :
    ∃ U : ℕ → ℕ, (ackLift k).FrustOfBoundedRuns U ∧ (∀ n, 1 ≤ n → 2 ≤ U n) ∧ Monotone U := by
  induction k with
  | zero =>
    refine ⟨fun w => (2 * 2 ^ w + 5) * (w + 1), zipWallLift_frustOfBoundedRuns, ?_, ?_⟩
    · intro n _; have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega); nlinarith
    · intro a b hab
      exact Nat.mul_le_mul (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hab; omega) (by omega)
  | succ k ih =>
    rcases ih with ⟨U, hU, hU2, hUMono⟩
    refine ⟨fun w => (U^[w] 2 + 5) * (w + 1), simLift_frustOfBoundedRuns hU hU2 hUMono, ?_, ?_⟩
    · intro n _; nlinarith
    · intro a b hab
      exact Nat.mul_le_mul (Nat.add_le_add_right (iterate_two_mono hU2 hUMono hab) 5) (by omega)

/-! #### Part 3A: 1D Open Pentation & Non-Primitive-Recursive Ackermann Flagship Theorems -/

/-- **Flagship Theorem 1 (1D Quantum Open Pentation `F_4(Ω(log d))` Cutoff)**:
    For every height `t` and every qudit dimension `d ≥ 2639273^t · 2`, there exists a
    translation-invariant 2-local PSD Hamiltonian `h` on `ℂ^d ⊗ ℂ^d` with an exact finite
    1D open frustration cutoff `M > pentation (t + 1)` — strictly shattering Wave 4's
    tetration barrier `tower(Ω(log d))`! -/
theorem qudit_1d_open_pentation_lower {t d : ℕ} (hd : 2639273 ^ t * 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      pentation (t + 1) < M ∧ IsFF1DOpenQ h (M - 1) ∧ ¬ IsFF1DOpenQ h M := by
  obtain ⟨U, hU, _, _⟩ := ackLift_frustOfBoundedRuns 1
  have hd' : (ackLift 1).dim ^ t * 2 ≤ d := by rw [ackLift_one_dim]; exact hd
  obtain ⟨h, hpsd, M, hM, hMp, hMn⟩ :=
    qudit_1d_open_iterWallMaskLift_lower (ackLift_hasPeriodicGS 1) hU
      (fun _ hw => two_le_towerStep hw) (towerStep_mono_right 1) (t := t) (k := 2) le_rfl hd'
  have hpent : pentation (t + 1) = (towerStep 1)^[t] 2 := by
    change (towerStep 1)^[t + 1] 1 = (towerStep 1)^[t] 2
    rw [Function.iterate_succ_apply, towerStep_one_eval]
  rw [← hpent] at hM
  exact ⟨h, hpsd, M, hM, hMp, hMn⟩

/-- **Flagship Theorem 2 (1D Quantum Open Non-Primitive-Recursive Ackermann Cutoff)**:
    For every Ackermann level `k`, argument `n`, and qudit dimension `d ≥ 9180^(2^k) · (n + 3)`,
    there exists a translation-invariant 2-local PSD Hamiltonian `h` on `ℂ^d ⊗ ℂ^d` with an
    exact finite 1D open frustration cutoff `M > ack (k + 3) n + 3`! -/
theorem qudit_1d_open_ackermann_lower {k n d : ℕ} (hd : 9180 ^ (2 ^ k) * (n + 3) ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      ack (k + 3) n + 3 < M ∧ IsFF1DOpenQ h (M - 1) ∧ ¬ IsFF1DOpenQ h M := by
  obtain ⟨U, hU, _, _⟩ := ackLift_frustOfBoundedRuns k
  have hd' : (ackLift k).dim * (n + 3) ≤ d :=
    le_trans (Nat.mul_le_mul_right (n + 3) (ackLift_dim_le k)) hd
  obtain ⟨h, hpsd, M, hM, hMp, hMn⟩ :=
    qudit_1d_open_wallMaskLift_single_lower (ackLift_hasPeriodicGS k) hU
      (fun _ hw => two_le_towerStep hw) (towerStep_mono_right k) (w := n + 3) (by omega) hd'
  rw [← ack_add_three_eq_towerStep k n] at hM
  exact ⟨h, hpsd, M, hM, hMp, hMn⟩

/-- **Flagship Theorem 3 (1D Quantum Open Diagonal Péter–Ackermann `Ack(Ω(log log d), Ω(log log d))`)**:
    For every `k` and every qudit dimension `d ≥ 9180^(2^k) · (k + 6)`, there exists a
    translation-invariant 2-local PSD Hamiltonian `h` on `ℂ^d ⊗ ℂ^d` with an exact finite
    1D open frustration cutoff `M > ack (k + 3) (k + 3)` — strictly outgrowing EVERY primitive
    recursive function! -/
theorem qudit_1d_open_ackermann_diag_lower {k d : ℕ} (hd : 9180 ^ (2 ^ k) * (k + 6) ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      ack (k + 3) (k + 3) < M ∧ IsFF1DOpenQ h (M - 1) ∧ ¬ IsFF1DOpenQ h M := by
  obtain ⟨h, hpsd, M, hM, hMp, hMn⟩ := qudit_1d_open_ackermann_lower (k := k) (n := k + 3) hd
  exact ⟨h, hpsd, M, by omega, hMp, hMn⟩

/-- **Flagship Theorem 4 (1D Quantum Open Diagonal Wainer Fast-Growing `F_{Ω(log log d)}(Ω(log log d))`)**:
    For every `k ≥ 2` and every qudit dimension `d ≥ 9180^(2^(k+1)) · (k + 2)`, there exists a
    translation-invariant 2-local PSD Hamiltonian `h` on `ℂ^d ⊗ ℂ^d` with an exact finite
    1D open frustration cutoff `M > ackermannDiag (k + 2) = fastGrowing (k + 2) (k + 2)`. -/
theorem qudit_1d_open_fastGrowing_diag_lower {k d : ℕ} (hk : 2 ≤ k)
    (hd : 9180 ^ (2 ^ (k + 1)) * (k + 2) ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      ackermannDiag (k + 2) < M ∧ IsFF1DOpenQ h (M - 1) ∧ ¬ IsFF1DOpenQ h M := by
  obtain ⟨U, hU, _, _⟩ := ackLift_frustOfBoundedRuns (k + 1)
  have hd' : (ackLift (k + 1)).dim * (k + 2) ≤ d :=
    le_trans (Nat.mul_le_mul_right (k + 2) (ackLift_dim_le (k + 1))) hd
  obtain ⟨h, hpsd, M, hM, hMp, hMn⟩ :=
    qudit_1d_open_wallMaskLift_single_lower (ackLift_hasPeriodicGS (k + 1)) hU
      (fun _ hw => two_le_towerStep hw) (towerStep_mono_right (k + 1)) (w := k + 2) (by omega) hd'
  have hfg := fastGrowing_add_two_le_towerStep_succ k (n := k + 2) (by omega)
  exact ⟨h, hpsd, M, lt_of_le_of_lt hfg hM, hMp, hMn⟩

/-! #### Part 3B: 1D Periodic, 1D Periodic + Infinite Open Separation, 2D Open/Periodic, & `QuadAlg` Flagships -/

private lemma two_pow_ne_one_C_p2 {L : ℕ} (hL : 1 ≤ L) : (2 : ℂ) ^ L ≠ 1 := by
  intro h
  have hN : (2 : ℕ) ^ L = 1 := by exact_mod_cast h
  have hge : 2 ≤ (2 : ℕ) ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  omega

private lemma lift_open_to_periodic_exact {d₀ d M₀ : ℕ} (hd₀ : 0 < d₀) (hd : 3 * d₀ + 2 ≤ d)
    (hM₀ : 2 ≤ M₀) {h₀ : TwoQuditOp d₀} (hh₀ : h₀.PosSemidef)
    (hFF : IsFF1DOpenQ h₀ (M₀ - 1)) (hFrust : ¬ IsFF1DOpenQ h₀ M₀) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ L : ℕ, 2 ≤ L → L < M₀ + 1 → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, M₀ + 1 ≤ L → ¬ IsFF1DPeriodicQ h L) := by
  let hBase := seamLiftOp h₀
  have hBase_psd : hBase.PosSemidef := posSemidef_seamLiftOp hh₀
  let h := padOpQ hd hBase
  have h_psd : h.PosSemidef := posSemidef_padOpQ hd hBase_psd
  have hiff : ∀ L : ℕ, 2 ≤ L → (IsFF1DPeriodicQ h L ↔ IsFF1DOpenQ h₀ (L - 1)) := fun L hL =>
    (isFF1DPeriodicQ_padOpQ_iff hd hBase_psd hL).trans (isFF1DPeriodicQ_seamLiftOp_iff hd₀ hL hh₀)
  refine ⟨h, h_psd, ?_, ?_⟩
  · intro L hL2 hLM
    rw [hiff L hL2]
    exact isFF1DOpenQ_mono (by omega : L - 1 ≤ M₀ - 1) hFF
  · intro L hLM hperL
    rw [hiff L (by omega)] at hperL
    exact hFrust (isFF1DOpenQ_mono (by omega : M₀ ≤ L - 1) hperL)

private lemma lift_open_to_periodic_with_open_sep {d₀ d M₀ : ℕ} (hd₀ : 0 < d₀) (hd : 3 * d₀ + 5 ≤ d)
    (hM₀ : 2 ≤ M₀) {h₀ : TwoQuditOp d₀} (hh₀ : h₀.PosSemidef)
    (hFF : IsFF1DOpenQ h₀ (M₀ - 1)) (hFrust : ¬ IsFF1DOpenQ h₀ M₀) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      ∃ M : ℕ, M₀ < M ∧
        (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
        ¬ IsFF1DPeriodicQ h M := by
  classical
  have hdim : (3 * d₀ + 2) + (1 + 2 * 1) ≤ d := by omega
  let hA := seamLiftOp h₀
  have hA_psd : hA.PosSemidef := posSemidef_seamLiftOp hh₀
  let α2 : Fin 1 → Fin 1 → ℂ := fun _ _ => 2
  let hB := perQuadOp 1 1 α2
  have hB_psd : hB.PosSemidef := posSemidef_perQuadOp 1 1 α2
  let hSum := directSumOpQ hA hB
  have hSum_psd : hSum.PosSemidef := posSemidef_directSumOpQ hA_psd hB_psd
  let h := padOpQ hdim hSum
  have h_psd : h.PosSemidef := posSemidef_padOpQ hdim hSum_psd
  have hopen_all : ∀ L : ℕ, IsFF1DOpenQ h L := by
    intro L
    by_cases hL2 : 2 ≤ L
    · exact (isFF1DOpenQ_padOpQ_iff hdim hSum_psd hL2).mpr
        (isFF1DOpenQ_directSumOpQ_of_right hA_psd hB_psd (isFF1DOpenQ_perQuadOp_all le_rfl α2 L))
    · refine ⟨fun _ => 1, fun h0 => by simpa using congr_fun h0 (fun _ => ⟨0, by omega⟩), fun i hi => ?_⟩
      omega
  have hper_le : ∀ L : ℕ, 2 ≤ L → L ≤ M₀ → IsFF1DPeriodicQ h L := by
    intro L hL2 hLle
    rw [isFF1DPeriodicQ_padOpQ_iff hdim hSum_psd hL2, isFF1DPeriodicQ_directSumOpQ_iff hA_psd hB_psd hL2]
    left
    rw [isFF1DPeriodicQ_seamLiftOp_iff hd₀ hL2 hh₀]
    exact isFF1DOpenQ_mono (by omega : L - 1 ≤ M₀ - 1) hFF
  let L_bad : ℕ := if (M₀ + 1) % 2 = 1 then M₀ + 1 else M₀ + 2
  have hLbad_odd : L_bad % 2 = 1 := by dsimp [L_bad]; split_ifs with h1 <;> omega
  have hLbad_ge : M₀ + 1 ≤ L_bad := by dsimp [L_bad]; split_ifs <;> omega
  have hLbad_ge3 : 3 ≤ L_bad := by omega
  have hnot_bad : ¬ IsFF1DPeriodicQ h L_bad := by
    rw [isFF1DPeriodicQ_padOpQ_iff hdim hSum_psd (by omega),
        isFF1DPeriodicQ_directSumOpQ_iff hA_psd hB_psd (by omega)]
    rintro (h1 | h2)
    · rw [isFF1DPeriodicQ_seamLiftOp_iff hd₀ (by omega) hh₀] at h1
      exact hFrust (isFF1DOpenQ_mono (by omega : M₀ ≤ L_bad - 1) h1)
    · rw [isFF1DPeriodicQ_perQuadOp_odd_iff α2 hLbad_ge3 hLbad_odd] at h2
      rcases h2 with ⟨_, _, hpow⟩
      exact two_pow_ne_one_C_p2 (by omega : 1 ≤ L_bad) hpow
  have hex_bad : ∃ L : ℕ, 2 ≤ L ∧ ¬ IsFF1DPeriodicQ h L := ⟨L_bad, by omega, hnot_bad⟩
  let M := Nat.find hex_bad
  have hM_spec : 2 ≤ M ∧ ¬ IsFF1DPeriodicQ h M := Nat.find_spec hex_bad
  have hM_gt : M₀ < M := by
    by_contra hle; exact hM_spec.2 (hper_le M hM_spec.1 (by omega))
  refine ⟨h, h_psd, hopen_all, M, hM_gt, ?_, hM_spec.2⟩
  intro L hL2 hLM
  by_contra hnot
  exact Nat.find_min hex_bad hLM ⟨hL2, hnot⟩

/-- **Flagship Theorem 5 (1D Quantum Periodic Pentation `F_4(Ω(log d))` Cutoff)**:
    For every `t` and every `d ≥ 3 · (2639273^t · 2) + 2`, there exists a translation-invariant
    2-local PSD Hamiltonian `h` on `ℂ^d ⊗ ℂ^d` with an exact finite 1D periodic frustration cutoff
    `M > pentation (t + 1) + 1` (periodic FF on all `2 ≤ L < M` and frustrated on all `L ≥ M`). -/
theorem qudit_1d_periodic_pentation_lower {t d : ℕ} (hd : 3 * (2639273 ^ t * 2) + 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      pentation (t + 1) + 1 < M ∧
      (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, M ≤ L → ¬ IsFF1DPeriodicQ h L) := by
  let d₀ := 2639273 ^ t * 2
  have hd₀ : 0 < d₀ := by have : 1 ≤ 2639273 ^ t := Nat.one_le_pow t 2639273 (by omega); dsimp [d₀]; omega
  obtain ⟨h₀, hh₀, M₀, hM₀, hFF, hFr⟩ := qudit_1d_open_pentation_lower (t := t) (d := d₀) le_rfl
  have hM0_ge2 : 2 ≤ M₀ := by have := two_le_towerStep (k := 2) (w := t + 1) (by omega); simp only [pentation] at hM₀; omega
  obtain ⟨h, hpsd, hper, hfr⟩ := lift_open_to_periodic_exact hd₀ hd hM0_ge2 hh₀ hFF hFr
  exact ⟨h, hpsd, M₀ + 1, by omega, hper, hfr⟩

/-- **Flagship Theorem 6 (1D Quantum Periodic Non-Primitive-Recursive Ackermann Cutoff)**:
    For every `k, n` and every `d ≥ 3 · (9180^(2^k) · (n + 3)) + 2`, there exists a
    translation-invariant 2-local PSD Hamiltonian `h` on `ℂ^d ⊗ ℂ^d` with an exact finite
    1D periodic frustration cutoff `M > ack (k + 3) n + 4`. -/
theorem qudit_1d_periodic_ackermann_lower {k n d : ℕ} (hd : 3 * (9180 ^ (2 ^ k) * (n + 3)) + 2 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧ ∃ M : ℕ,
      ack (k + 3) n + 4 < M ∧
      (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
      (∀ L : ℕ, M ≤ L → ¬ IsFF1DPeriodicQ h L) := by
  let d₀ := 9180 ^ (2 ^ k) * (n + 3)
  have hd₀ : 0 < d₀ := by have : 1 ≤ 9180 ^ (2 ^ k) := Nat.one_le_pow _ 9180 (by omega); dsimp [d₀]; nlinarith
  obtain ⟨h₀, hh₀, M₀, hM₀, hFF, hFr⟩ := qudit_1d_open_ackermann_lower (k := k) (n := n) (d := d₀) le_rfl
  obtain ⟨h, hpsd, hper, hfr⟩ := lift_open_to_periodic_exact hd₀ hd (by omega) hh₀ hFF hFr
  exact ⟨h, hpsd, M₀ + 1, by omega, hper, hfr⟩

/-- **Flagship Theorem 7 (1D Periodic Non-Primitive-Recursive Ackermann WITH Infinite Open Separation)**:
    For every `k, n` and every `d ≥ 3 · (9180^(2^k) · (n + 3)) + 5`, there exists a
    translation-invariant 2-local PSD Hamiltonian `h` on `ℂ^d ⊗ ℂ^d` that is:
    1. 1D open frustration-free on **EVERY** chain length (`∀ L, IsFF1DOpenQ h L`),
    2. 1D periodic frustration-free on EVERY ring `2 ≤ L < M`, and
    3. 1D periodic frustrated at `M > ack (k + 3) n + 3`! -/
theorem qudit_1d_periodic_ackermann_with_open_sep {k n d : ℕ}
    (hd : 3 * (9180 ^ (2 ^ k) * (n + 3)) + 5 ≤ d) :
    ∃ h : TwoQuditOp d, h.PosSemidef ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      ∃ M : ℕ, ack (k + 3) n + 3 < M ∧
        (∀ L : ℕ, 2 ≤ L → L < M → IsFF1DPeriodicQ h L) ∧
        ¬ IsFF1DPeriodicQ h M := by
  let d₀ := 9180 ^ (2 ^ k) * (n + 3)
  have hd₀ : 0 < d₀ := by have : 1 ≤ 9180 ^ (2 ^ k) := Nat.one_le_pow _ 9180 (by omega); dsimp [d₀]; nlinarith
  obtain ⟨h₀, hh₀, M₀, hM₀, hFF, hFr⟩ := qudit_1d_open_ackermann_lower (k := k) (n := n) (d := d₀) le_rfl
  obtain ⟨h, hpsd, hopen, M, hM, hper, hfr⟩ := lift_open_to_periodic_with_open_sep hd₀ hd (by omega) hh₀ hFF hFr
  exact ⟨h, hpsd, hopen, M, by omega, hper, hfr⟩

/-- **Flagship Theorem 8 (2D Quantum Open Non-Primitive-Recursive Ackermann Cutoff)**:
    Setting `hV = 0` lifts `qudit_1d_open_ackermann_lower` directly to 2D open square grids `L × L`. -/
theorem qudit_2d_open_ackermann_lower {k n d : ℕ} (hd : 9180 ^ (2 ^ k) * (n + 3) ≤ d) :
    ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧ ∃ M : ℕ,
      ack (k + 3) n + 3 < M ∧ IsFF2DOpenQ hH hV (M - 1) ∧ ¬ IsFF2DOpenQ hH hV M := by
  obtain ⟨h, hpsd, M, hM, hMp, hMn⟩ := qudit_1d_open_ackermann_lower (k := k) (n := n) hd
  refine ⟨h, 0, hpsd, Matrix.PosSemidef.zero, M, hM, ?_, ?_⟩
  · exact (isFF2DOpenQ_zeroV_iff h (by omega)).mpr hMp
  · exact fun h2 => hMn ((isFF2DOpenQ_zeroV_iff h (by omega)).mp h2)

/-- **Flagship Theorem 9 (2D Quantum Periodic Non-Primitive-Recursive Ackermann Cutoff)**:
    Setting `hV = 0` lifts `qudit_1d_periodic_ackermann_lower` directly to 2D periodic tori `L × L`. -/
theorem qudit_2d_periodic_ackermann_lower {k n d : ℕ} (hd : 3 * (9180 ^ (2 ^ k) * (n + 3)) + 2 ≤ d) :
    ∃ hH hV : TwoQuditOp d, hH.PosSemidef ∧ hV.PosSemidef ∧ ∃ M : ℕ,
      ack (k + 3) n + 4 < M ∧
      (∀ L : ℕ, 2 ≤ L → L < M → IsFF2DPeriodicQ hH hV L) ∧
      (∀ L : ℕ, M ≤ L → ¬ IsFF2DPeriodicQ hH hV L) := by
  obtain ⟨h, hpsd, M, hM, hper, hfr⟩ := qudit_1d_periodic_ackermann_lower (k := k) (n := n) hd
  refine ⟨h, 0, hpsd, Matrix.PosSemidef.zero, M, hM, ?_, ?_⟩
  · intro L hL2 hLM; exact (isFF2DPeriodicQ_zeroV_iff h hL2).mpr (hper L hL2 hLM)
  · intro L hLM h2; exact hfr L hLM ((isFF2DPeriodicQ_zeroV_iff h (by omega)).mp h2)

/-- **Flagship Theorem 10 (Graded Quadratic Algebra Pentation `F_4(Ω(log d))` Nilpotency Index)**:
    For every `t` and every generator count `d ≥ 2639273^t · 2`, there exists a finite-dimensional
    graded quadratic algebra `A = T(ℂ^d) / ⟨R⟩` over `ℂ` with exact nilpotency index
    `M > pentation (t + 1)` (`dim A_{M-1} > 0` and `dim A_M = 0`). -/
theorem quadAlg_nilpotency_pentation_lower {t d : ℕ} (hd : 2639273 ^ t * 2 ≤ d) :
    ∃ R : Submodule ℂ (TwoQudit d), ∃ M : ℕ,
      pentation (t + 1) < M ∧
      0 < Module.finrank ℂ (QuadAlg R (M - 1)) ∧
      Module.finrank ℂ (QuadAlg R M) = 0 := by
  obtain ⟨h, _, M, hM, hMp, hMn⟩ := qudit_1d_open_pentation_lower hd
  refine ⟨rowSpaceQ h, M, hM, ?_, ?_⟩
  · exact (isFF1DOpenQ_iff_finrank_quadAlg_pos h (M - 1)).mp hMp
  · by_contra hne
    exact hMn ((isFF1DOpenQ_iff_finrank_quadAlg_pos h M).mpr (Nat.pos_of_ne_zero hne))

/-- **Flagship Theorem 11 (Graded Quadratic Algebra Non-Primitive-Recursive Ackermann Nilpotency Index)**:
    For every `k, n` and every generator count `d ≥ 9180^(2^k) · (n + 3)`, there exists a
    finite-dimensional graded quadratic algebra `A = T(ℂ^d) / ⟨R⟩` over `ℂ` with exact nilpotency
    index `M > ack (k + 3) n + 3` (`dim A_{M-1} > 0` and `dim A_M = 0`) — strictly outgrowing
    EVERY primitive recursive function as `k, n` scale with `log log d`! -/
theorem quadAlg_nilpotency_ackermann_lower {k n d : ℕ} (hd : 9180 ^ (2 ^ k) * (n + 3) ≤ d) :
    ∃ R : Submodule ℂ (TwoQudit d), ∃ M : ℕ,
      ack (k + 3) n + 3 < M ∧
      0 < Module.finrank ℂ (QuadAlg R (M - 1)) ∧
      Module.finrank ℂ (QuadAlg R M) = 0 := by
  obtain ⟨h, _, M, hM, hMp, hMn⟩ := qudit_1d_open_ackermann_lower (k := k) (n := n) hd
  refine ⟨rowSpaceQ h, M, hM, ?_, ?_⟩
  · exact (isFF1DOpenQ_iff_finrank_quadAlg_pos h (M - 1)).mp hMp
  · by_contra hne
    exact hMn ((isFF1DOpenQ_iff_finrank_quadAlg_pos h M).mpr (Nat.pos_of_ne_zero hne))

end PU2


