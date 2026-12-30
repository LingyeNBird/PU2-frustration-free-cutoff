module

public import PU2.OneDAckermannPart2A

@[expose] public section


/-!
# PU2.OneDAckermannPart2B: Forward Phase 2 Equal-Width Lock & `PairStackOk` Verification

Proves `forward_sim_io_verify`, `forward_sim_oi_verify`, and the unified
`forward_sim_equal_widths_and_pairOk` for both IO (`τ = false`) and OI (`τ = true`)
resting interior walls.
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

private lemma decide_one_eq_comm (n : ℕ) : decide (1 = n) = decide (n = 1) := by
  by_cases h : n = 1
  · simp [h]
  · simp [h, Ne.symm h]

private lemma forward_sim_io_end {M : WallLift} {L : ℕ} {mask : Fin L → Bool}
    {φ : (Fin L → SimSym M) → ℂ} (hφ : (simLift M).IsGroundState L mask φ)
    (zStar : Fin L → SimSym M) (hzStar : φ zStar ≠ 0)
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hzL : zStar pL = Sum.inl (.rest true)) (hzR : zStar pR = Sum.inl (.rest true))
    (Lphys Rphys : ℕ → M.Sym) :
    let wL := wpos.val - pL.val - 1
    let wR := pR.val - wpos.val - 1
    let SL : ℕ → M.Sym := fun j => Lphys (wL - 1 - j)
    let SR : ℕ → M.Sym := fun j => Rphys j
    let m := min wL wR
    let ioSt (j : ℕ) : Fin L → SimSym M :=
      patchZone zStar pL wpos pR
        (fun r => if r < wL - j then Sum.inr (.llR true (Lphys r))
                  else Sum.inr (.slRO (Lphys r) (decide (r = wL - j))))
        (if j = 0 then Sum.inl (.wGo0 false) else Sum.inl (.wGo false (stAtFn SL SR j)))
        (fun r => if r < j then Sum.inr (.srLE (Rphys r) (stAtFn SL SR r) (decide (r + 1 = j)))
                  else Sum.inr (.lrL false (Rphys r)))
    φ (ioSt m) = φ zStar → wL = wR ∧ stAtFn SL SR wL = true := by
  intro wL wR SL SR m ioSt hφm
  have hwpos_lt := wpos.isLt
  have hpR_lt := pR.isLt
  have hwL : 1 ≤ wL := by dsimp [wL]; omega
  have hwR : 1 ≤ wR := by dsimp [wR]; omega
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hne_m : φ (ioSt m) ≠ 0 := by rw [hφm]; exact hzStar
  let stm := stAtFn SL SR m
  let fR_m : ℕ → SimSym M := fun r =>
    if r < m then Sum.inr (.srLE (Rphys r) (stAtFn SL SR r) (decide (r + 1 = m)))
    else Sum.inr (.lrL false (Rphys r))
  let zE1 := patchZone zStar pL wpos pR
    (fun r => if r < wL - m then Sum.inr (.llR true (Lphys r))
              else if r = wL - 1 then Sum.inr (.hPickLO stm (SL 0) (decide (m = 1)))
              else Sum.inr (.slRO (Lphys r) (decide (r = wL - m))))
    (Sum.inl (.wWaitL false)) fR_m
  have hE1 : φ zE1 = φ (ioSt m) := by
    refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
      (Sum.inr (.hPickLO stm (SL 0) (decide (m = 1)))) (Sum.inl (.wWaitL false)) ?_ ?_ ?_ ?_
    · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
      have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
      rw [h2, h1]; simp only [ioSt, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
        patchZone_W, show ¬ (wL - 1 < wL - m) by dsimp [m]; omega, show m ≠ 0 by omega, ↓reduceIte]
      have hdec : decide (wL - 1 = wL - m) = decide (m = 1) := by by_cases h : m = 1 <;> simp [h]; omega
      rw [hdec]; simp [SL, stm, simDetFwd, simDetFwdBW, Option.map]
    · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
      rw [h1]; simp [zE1, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), show ¬ (wL - 1 < wL - m) by dsimp [m]; omega]
    · have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
      rw [h2]; exact patchZone_W _ _ _ _
    · intro k hk1 hk2
      have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
      have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
      dsimp only [zE1, ioSt, fR_m]
      refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
      simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
  let zE2 := patchZone zStar pL wpos pR
    (fun r => if r < wL - m then Sum.inr (.llR true (Lphys r))
              else if r = wL - m then Sum.inr (.hPickLO stm (SL (m - 1)) true)
              else Sum.inr (.slLO (Lphys r)))
    (Sum.inl (.wWaitL false)) fR_m
  have hE2 : φ zE2 = φ zE1 := by
    refine simGS_sweepLeft_to hφ (wpos.val - 1) (m - 1) (by dsimp [m, wL]; omega) (by omega)
      (fun t => Sum.inr (.hPickLO stm (SL t) (decide (t = m - 1))))
      (fun t => Sum.inr (.slRO (SL (t + 1)) (decide (t + 1 = m - 1))))
      (fun t => Sum.inr (.slLO (SL t))) ?_ ?_ ?_ ?_ ?_ ?_
    · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
      rw [h1]; simp only [zE1, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
        show ¬ (wL - 1 < wL - m) by dsimp [m]; omega, ↓reduceIte]
      have hdec : decide (m = 1) = decide (0 = m - 1) := by by_cases h : m = 1 <;> simp [h]; omega
      rw [hdec]
    · intro t ht
      have h1 : (⟨wpos.val - 1 - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 2 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
      rw [h1]; simp only [zE1, patchZone_L _ _ _ _ (by omega : wL - 2 - t < wpos.val - pL.val - 1),
        show ¬ (wL - 2 - t < wL - m) by dsimp [m]; omega, show wL - 2 - t ≠ wL - 1 by omega, ↓reduceIte]
      have hdec : decide (wL - 2 - t = wL - m) = decide (t + 1 = m - 1) := by by_cases h : t + 1 = m - 1 <;> simp [h] <;> omega
      simp [SL, hdec, show wL - 1 - (t + 1) = wL - 2 - t by omega]
    · intro t ht; simp [show t ≠ m - 1 by omega, simDetFwd, simDetFwdBB, Option.map]
    · have h1 : (⟨wpos.val - 1 - (m - 1), by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - m), by omega⟩ := Fin.ext (by dsimp [wL, m]; omega)
      rw [h1]; simp [zE2, patchZone_L _ _ _ _ (by dsimp [wL, m]; omega : wL - m < wpos.val - pL.val - 1)]
    · intro t ht
      have h1 : (⟨wpos.val - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
      rw [h1]; simp [zE2, patchZone_L _ _ _ _ (by dsimp [wL]; omega : wL - 1 - t < wpos.val - pL.val - 1),
        show ¬ (wL - 1 - t < wL - m) by dsimp [m]; omega, show wL - 1 - t ≠ wL - m by dsimp [m]; omega, SL]
    · intro k hk
      dsimp only [zE2, zE1]
      refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
      have : k.val - (pL.val + 1) < wL - m := by dsimp [wL, m]; omega
      simp [this]
  have hne_E2 : φ zE2 ≠ 0 := by rw [hE2, hE1]; exact hne_m
  -- Split on `wR < wL` vs `wL ≤ wR`!
  by_cases hRL : wR < wL
  · -- Contradiction: `m = wR < wL`, grab `SL m` and walk `hToRRE` into `pR = .rest true` -> FORBIDDEN!
    exfalso
    have hm_eq : m = wR := by dsimp [m]; omega
    let zF1 := patchZone zStar pL wpos pR
      (fun r => if r < wL - 1 - m then Sum.inr (.llR true (Lphys r))
                else if r = wL - 1 - m then Sum.inr (.slWait true)
                else if r = wL - m then Sum.inr (.hToRLO stm (SL (m - 1)) (SL m))
                else Sum.inr (.slLO (Lphys r)))
      (Sum.inl (.wWaitL false)) fR_m
    have hF1 : φ zF1 = φ zE2 := by
      refine simGS_step hφ ⟨wpos.val - m - 1, by dsimp [wL] at hRL ⊢; omega⟩ (by dsimp [wL] at hRL ⊢; omega)
        (Sum.inr (.slWait true)) (Sum.inr (.hToRLO stm (SL (m - 1)) (SL m))) ?_ ?_ ?_ ?_
      · have h1 : (⟨wpos.val - m - 1, by dsimp [wL] at hRL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - m), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        have h2 : (⟨(⟨wpos.val - m - 1, by dsimp [wL] at hRL ⊢; omega⟩ : Fin L).val + 1, by dsimp [wL] at hRL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - m), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h2, h1]; simp [zE2, patchZone_L _ _ _ _ (by omega : wL - 1 - m < wpos.val - pL.val - 1),
          patchZone_L _ _ _ _ (by omega : wL - m < wpos.val - pL.val - 1),
          show wL - 1 - m < wL - m by omega, SL, simDetFwd, simDetFwdBB, Option.map]
      · have h1 : (⟨wpos.val - m - 1, by dsimp [wL] at hRL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - m), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1]; simp [zF1, patchZone_L _ _ _ _ (by omega : wL - 1 - m < wpos.val - pL.val - 1)]
      · have h2 : (⟨(⟨wpos.val - m - 1, by dsimp [wL] at hRL ⊢; omega⟩ : Fin L).val + 1, by dsimp [wL] at hRL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - m), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h2]; simp [zF1, patchZone_L _ _ _ _ (by omega : wL - m < wpos.val - pL.val - 1),
          show ¬ (wL - m < wL - 1 - m) by omega, show wL - m ≠ wL - 1 - m by omega]
      · intro k hk1 hk2
        have hkv1 : k.val ≠ wpos.val - m - 1 := fun e => hk1 (Fin.ext e)
        have hkv2 : k.val ≠ wpos.val - m := fun e => hk2 (Fin.ext (by dsimp; omega))
        dsimp only [zF1, zE2]
        refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
        by_cases hlt : k.val - (pL.val + 1) < wL - 1 - m
        · simp [hlt, show k.val - (pL.val + 1) < wL - m by omega]
        · simp [hlt, show k.val - (pL.val + 1) ≠ wL - 1 - m by dsimp [wL]; omega,
            show k.val - (pL.val + 1) ≠ wL - m by dsimp [wL]; omega, show ¬ (k.val - (pL.val + 1) < wL - m) by dsimp [wL]; omega]
    let zF2 := patchZone zStar pL wpos pR
      (fun r => if r < wL - 1 - m then Sum.inr (.llR true (Lphys r))
                else if r = wL - 1 - m then Sum.inr (.slWait true)
                else if r = wL - 1 then Sum.inr (.hToRLO stm (SL 0) (SL m))
                else Sum.inr (.slRO (Lphys r) false))
      (Sum.inl (.wWaitL false)) fR_m
    have hF2 : φ zF2 = φ zF1 := by
      refine simGS_sweepRight_to hφ (wpos.val - m) (m - 1) (by omega)
        (fun t => Sum.inr (.hToRLO stm (SL (m - 1 - t)) (SL m)))
        (fun t => Sum.inr (.slRO (SL (m - 1 - t)) false))
        (fun t => Sum.inr (.slLO (SL (m - 2 - t)))) ?_ ?_ ?_ ?_ ?_ ?_
      · have h1 : (⟨wpos.val - m, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - m), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1]; simp [zF1, patchZone_L _ _ _ _ (by omega : wL - m < wpos.val - pL.val - 1),
          show ¬ (wL - m < wL - 1 - m) by omega, show wL - m ≠ wL - 1 - m by omega]
      · intro t ht
        have h1 : (⟨wpos.val - m + 1 + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - m + 1 + t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1]; simp [zF1, patchZone_L _ _ _ _ (by omega : wL - m + 1 + t < wpos.val - pL.val - 1),
          show ¬ (wL - m + 1 + t < wL - 1 - m) by omega, show wL - m + 1 + t ≠ wL - 1 - m by omega,
          show wL - m + 1 + t ≠ wL - m by omega, SL, show wL - 1 - (m - 2 - t) = wL - m + 1 + t by omega]
      · intro t ht; simp [simDetFwd, simDetFwdBB, Option.map, show m - 2 - t = m - 1 - (t + 1) by omega]
      · have h1 : (⟨wpos.val - m + (m - 1), by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1]; simp [zF2, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
          show ¬ (wL - 1 < wL - 1 - m) by omega, show wL - 1 ≠ wL - 1 - m by omega]
      · intro t ht
        have h1 : (⟨wpos.val - m + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - m + t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1]; simp [zF2, patchZone_L _ _ _ _ (by omega : wL - m + t < wpos.val - pL.val - 1),
          show ¬ (wL - m + t < wL - 1 - m) by omega, show wL - m + t ≠ wL - 1 - m by omega,
          show wL - m + t ≠ wL - 1 by omega, SL, show wL - 1 - (m - 1 - t) = wL - m + t by omega]
      · intro k hk
        dsimp only [zF2, zF1]
        refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
        have : k.val - (pL.val + 1) ≤ wL - 1 - m := by dsimp [wL] at hk ⊢; omega
        by_cases hlt : k.val - (pL.val + 1) < wL - 1 - m
        · simp [hlt]
        · simp [show k.val - (pL.val + 1) = wL - 1 - m by omega]
    let fL_fw : ℕ → SimSym M := fun r =>
      if r < wL - 1 - m then Sum.inr (.llR true (Lphys r))
      else if r = wL - 1 - m then Sum.inr (.slWait true)
      else Sum.inr (.slRO (Lphys r) false)
    let zF3 := patchZone zStar pL wpos pR fL_fw (Sum.inl (.wToR false stm (SL m))) fR_m
    have hF3 : φ zF3 = φ zF2 := by
      refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
        (Sum.inr (.slRO (SL 0) false)) (Sum.inl (.wToR false stm (SL m))) ?_ ?_ ?_ ?_
      · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
        rw [h2, h1]; simp [zF2, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), patchZone_W,
          show ¬ (wL - 1 < wL - 1 - m) by omega, show wL - 1 ≠ wL - 1 - m by omega, simDetFwd, simDetFwdBW, Option.map]
      · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1]; simp [zF3, fL_fw, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
          show ¬ (wL - 1 < wL - 1 - m) by omega, show wL - 1 ≠ wL - 1 - m by omega, SL]
      · have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
        rw [h2]; exact patchZone_W _ _ _ _
      · intro k hk1 hk2
        have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
        have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
        dsimp only [zF3, zF2, fL_fw]
        refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
        simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
    let zF4 := patchZone zStar pL wpos pR fL_fw (Sum.inl (.wWaitR false))
      (fun r => if r = 0 then Sum.inr (.hToRRE stm (SR 0) false (decide (m = 1)) (SL m)) else fR_m r)
    have hF4 : φ zF4 = φ zF3 := by
      refine simGS_step hφ wpos (by omega)
        (Sum.inl (.wWaitR false)) (Sum.inr (.hToRRE stm (SR 0) false (decide (m = 1)) (SL m))) ?_ ?_ ?_ ?_
      · have h2 : zF3 ⟨wpos.val + 1, by omega⟩ = Sum.inr (.srLE (SR 0) false (decide (m = 1))) := by
          have hdec : decide (1 = m) = decide (m = 1) := decide_one_eq_comm m
          simpa [zF3, fR_m, show 0 < m by omega, hdec, SR, stAtFn] using
            patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_fw (Sum.inl (.wToR false stm (SL m))) fR_m (r := 0) (by omega)
        rw [h2]; dsimp only [zF3]; rw [patchZone_W]; simp [simDetFwd, simDetFwdWB, Option.map]
      · exact patchZone_W _ _ _ _
      · simpa [zF4] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_fw (Sum.inl (.wWaitR false))
          (fun r => if r = 0 then Sum.inr (.hToRRE stm (SR 0) false (decide (m = 1)) (SL m)) else fR_m r) (r := 0) (by omega)
      · intro k hk1 hk2
        have hkv2 : k.val ≠ wpos.val + 1 := fun e => hk2 (Fin.ext e)
        dsimp only [zF4, zF3]
        refine patchZone_eq_of zStar (fun _ _ => rfl) (fun hW => absurd hW hk1) (fun hR1 hR2 => ?_)
        simp [show k.val - (wpos.val + 1) ≠ 0 by omega]
    let zF5 := patchZone zStar pL wpos pR fL_fw (Sum.inl (.wWaitR false))
      (fun r => if r < m - 1 then Sum.inr (.srRE (Rphys r) (stAtFn SL SR r))
                else Sum.inr (.hToRRE stm (SR (m - 1)) (stAtFn SL SR (m - 1)) true (SL m)))
    have hF5 : φ zF5 = φ zF4 := by
      refine simGS_sweepRight_to hφ (wpos.val + 1) (m - 1) (by dsimp [wR] at hm_eq; omega)
        (fun t => Sum.inr (.hToRRE stm (SR t) (stAtFn SL SR t) (decide (t + 1 = m)) (SL m)))
        (fun t => Sum.inr (.srRE (SR t) (stAtFn SL SR t)))
        (fun t => Sum.inr (.srLE (SR (t + 1)) (stAtFn SL SR (t + 1)) (decide (t + 2 = m)))) ?_ ?_ ?_ ?_ ?_ ?_
      · have hdec : decide (1 = m) = decide (m = 1) := decide_one_eq_comm m
        simpa [zF4, stAtFn, hdec] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_fw (Sum.inl (.wWaitR false))
          (fun r => if r = 0 then Sum.inr (.hToRRE stm (SR 0) false (decide (m = 1)) (SL m)) else fR_m r) (r := 0) (by omega)
      · intro t ht
        have h1 : (⟨wpos.val + 1 + 1 + t, by dsimp [wR] at hm_eq; omega⟩ : Fin L) = ⟨wpos.val + 1 + (t + 1), by dsimp [wR] at hm_eq; omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1]; simp [zF4, fR_m, patchZone_R _ _ _ _ (by dsimp [wR] at hm_eq; omega : t + 1 < pR.val - wpos.val - 1),
          show t + 1 < m by omega, SR, show t + 1 + 1 = t + 2 by omega]
      · intro t ht; simp [show t + 1 ≠ m by omega, simDetFwd, simDetFwdBB, Option.map, show t + 1 + 1 = t + 2 by omega]
      · simp [zF5, patchZone_R _ _ _ _ (by dsimp [wR] at hm_eq; omega : m - 1 < pR.val - wpos.val - 1), show m - 1 + 1 = m by omega]
      · intro t ht; simp [zF5, patchZone_R _ _ _ _ (by dsimp [wR] at hm_eq; omega : t < pR.val - wpos.val - 1), ht, SR]
      · intro k hk; dsimp only [zF5, zF4]; refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => by dsimp [wR] at hm_eq; omega)
    -- At `(pR - 1, pR)`: `(hToRRE ..., .rest true)` is FORBIDDEN!
    have hadj := simGS_allowed hφ (by rw [hF5, hF4, hF3, hF2, hF1]; exact hne_E2) ⟨pR.val - 1, by omega⟩ (by dsimp; omega)
    have h1 : (⟨pR.val - 1, by omega⟩ : Fin L) = ⟨wpos.val + 1 + (m - 1), by dsimp [wR] at hm_eq; omega⟩ := Fin.ext (by dsimp [wR] at hm_eq ⊢; omega)
    have h2 : (⟨(⟨pR.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = pR := Fin.ext (by dsimp; omega)
    rw [h2, h1] at hadj
    dsimp only [zF5] at hadj; rw [patchZone_R _ _ _ _ (by dsimp [wR] at hm_eq; omega), patchZone_pR _ (by omega), hzR] at hadj
    simp [simAllowed] at hadj
  · -- `wL ≤ wR`, so `m = wL` and `pL + 1` holds `hPickLO stm (SL (wL - 1)) true`!
    have hm_eq : m = wL := by dsimp [m]; omega
    -- Allowed check at `(pL, pL + 1)` forces `stm = true`!
    have hstm : stm = true := by
      have hadj := simGS_allowed hφ hne_E2 pL (by omega)
      have h1 : zE2 pL = Sum.inl (.rest true) := by dsimp only [zE2]; rw [patchZone_pL _ (by omega)]; exact hzL
      have h2 : zE2 ⟨pL.val + 1, by omega⟩ = Sum.inr (.hPickLO stm (SL (wL - 1)) true) := by
        simpa [zE2, hm_eq] using patchZone_L zStar (pL := pL) (wpos := wpos) (pR := pR)
          (fun r => if r < wL - m then Sum.inr (.llR true (Lphys r))
                    else if r = wL - m then Sum.inr (.hPickLO stm (SL (m - 1)) true)
                    else Sum.inr (.slLO (Lphys r))) (Sum.inl (.wWaitL false)) fR_m (r := 0) (by omega)
      rw [h2, h1] at hadj; simpa [simAllowed] using hadj
    -- If `wL < wR`, walk `hEndLO → wEndR false → hChkRE` into `lrL false` -> FORBIDDEN!
    have hEqW : wL = wR := by
      by_contra hneW
      have hLR : wL < wR := by omega
      let zG1 := patchZone zStar pL wpos pR
        (fun r => if r = 0 then Sum.inr (.hEndLO (SL (wL - 1)) true) else Sum.inr (.slLO (Lphys r)))
        (Sum.inl (.wWaitL false)) fR_m
      have hG1 : φ zG1 = φ zE2 := by
        refine simGS_step hφ pL (by omega) (Sum.inl (.rest true)) (Sum.inr (.hEndLO (SL (wL - 1)) true)) ?_ ?_ ?_ ?_
        · have h2 : zE2 ⟨pL.val + 1, by omega⟩ = Sum.inr (.hPickLO true (SL (wL - 1)) true) := by
            simpa [zE2, hm_eq, hstm] using patchZone_L zStar (pL := pL) (wpos := wpos) (pR := pR)
              (fun r => if r < wL - m then Sum.inr (.llR true (Lphys r))
                        else if r = wL - m then Sum.inr (.hPickLO stm (SL (m - 1)) true)
                        else Sum.inr (.slLO (Lphys r))) (Sum.inl (.wWaitL false)) fR_m (r := 0) (by omega)
          rw [h2]; dsimp only [zE2]; rw [patchZone_pL _ (by omega), hzL]; simp [simDetFwd, simDetFwdWB, Option.map]
        · dsimp only [zG1]; rw [patchZone_pL _ (by omega)]; exact hzL
        · simpa [zG1] using patchZone_L zStar (pL := pL) (wpos := wpos) (pR := pR)
            (fun r => if r = 0 then Sum.inr (.hEndLO (SL (wL - 1)) true) else Sum.inr (.slLO (Lphys r)))
            (Sum.inl (.wWaitL false)) fR_m (r := 0) (by omega)
        · intro k hk1 hk2
          have hkv2 : k.val ≠ pL.val + 1 := fun e => hk2 (Fin.ext e)
          dsimp only [zG1, zE2]
          refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
          simp only [hm_eq, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte]
          simp [show k.val - (pL.val + 1) ≠ 0 by omega]
      let zG2 := patchZone zStar pL wpos pR
        (fun r => if r = wL - 1 then Sum.inr (.hEndLO (SL 0) (decide (wL = 1)))
                  else Sum.inr (.slRO (Lphys r) (decide (r = 0))))
        (Sum.inl (.wWaitL false)) fR_m
      have hG2 : φ zG2 = φ zG1 := by
        refine simGS_sweepRight_to hφ (pL.val + 1) (wL - 1) (by dsimp [wL]; omega)
          (fun t => Sum.inr (.hEndLO (SL (wL - 1 - t)) (decide (t = 0))))
          (fun t => Sum.inr (.slRO (SL (wL - 1 - t)) (decide (t = 0))))
          (fun t => Sum.inr (.slLO (SL (wL - 2 - t)))) ?_ ?_ ?_ ?_ ?_ ?_
        · simpa [zG1] using patchZone_L zStar (pL := pL) (wpos := wpos) (pR := pR)
            (fun r => if r = 0 then Sum.inr (.hEndLO (SL (wL - 1)) true) else Sum.inr (.slLO (Lphys r)))
            (Sum.inl (.wWaitL false)) fR_m (r := 0) (by omega)
        · intro t ht
          have h1 : (⟨pL.val + 1 + 1 + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1]; simp [zG1, patchZone_L _ _ _ _ (by omega : t + 1 < wpos.val - pL.val - 1),
            SL, show wL - 1 - (wL - 2 - t) = t + 1 by omega]
        · intro t ht; simp [simDetFwd, simDetFwdBB, Option.map, show wL - 2 - t = wL - 1 - (t + 1) by omega]
        · simp only [zG2, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), ↓reduceIte]
          have hdec : decide (wL = 1) = decide (wL - 1 = 0) := by by_cases h : wL = 1 <;> simp [h]; omega
          simp [hdec]
        · intro t ht; simp [zG2, patchZone_L _ _ _ _ (by omega : t < wpos.val - pL.val - 1),
            show t ≠ wL - 1 by omega, SL, show wL - 1 - (wL - 1 - t) = t by omega]
        · intro k hk; dsimp only [zG2, zG1]; refine patchZone_eq_of zStar (fun hL1 hL2 => by dsimp [wL]; omega) (fun _ => rfl) (fun _ _ => rfl)
      let fL_done : ℕ → SimSym M := fun r => Sum.inr (.slRO (Lphys r) (decide (r = 0)))
      let zG3 := patchZone zStar pL wpos pR fL_done (Sum.inl (.wEndR false)) fR_m
      have hG3 : φ zG3 = φ zG2 := by
        refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
          (Sum.inr (.slRO (SL 0) (decide (wL = 1)))) (Sum.inl (.wEndR false)) ?_ ?_ ?_ ?_
        · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
          have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
          rw [h2, h1]; simp [zG2, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), patchZone_W,
            simDetFwd, simDetFwdBW, Option.map]
        · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
          rw [h1]; simp only [zG3, fL_done, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), SL]
          have hdec : decide (wL - 1 = 0) = decide (wL = 1) := by by_cases h : wL = 1 <;> simp [h]; omega
          simp [hdec]
        · have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
          rw [h2]; exact patchZone_W _ _ _ _
        · intro k hk1 hk2
          have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
          have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
          dsimp only [zG3, zG2, fL_done]
          refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
          simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
      let zG4 := patchZone zStar pL wpos pR fL_done (Sum.inl .wEndWaitL)
        (fun r => if r = 0 then Sum.inr (.hChkRE (SR 0) false (decide (wL = 1))) else fR_m r)
      have hG4 : φ zG4 = φ zG3 := by
        refine simGS_step hφ wpos (by omega)
          (Sum.inl .wEndWaitL) (Sum.inr (.hChkRE (SR 0) false (decide (wL = 1)))) ?_ ?_ ?_ ?_
        · have h2 : zG3 ⟨wpos.val + 1, by omega⟩ = Sum.inr (.srLE (SR 0) false (decide (wL = 1))) := by
            have hdec : decide (1 = wL) = decide (wL = 1) := decide_one_eq_comm wL
            simpa [zG3, fR_m, hm_eq, show 0 < wL by omega, hdec, SR, stAtFn] using
              patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_done (Sum.inl (.wEndR false)) fR_m (r := 0) (by omega)
          rw [h2]; dsimp only [zG3]; rw [patchZone_W]; simp [simDetFwd, simDetFwdWB, Option.map]
        · exact patchZone_W _ _ _ _
        · simpa [zG4] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_done (Sum.inl .wEndWaitL)
            (fun r => if r = 0 then Sum.inr (.hChkRE (SR 0) false (decide (wL = 1))) else fR_m r) (r := 0) (by omega)
        · intro k hk1 hk2
          have hkv2 : k.val ≠ wpos.val + 1 := fun e => hk2 (Fin.ext e)
          dsimp only [zG4, zG3]
          refine patchZone_eq_of zStar (fun _ _ => rfl) (fun hW => absurd hW hk1) (fun hR1 hR2 => ?_)
          simp [show k.val - (wpos.val + 1) ≠ 0 by omega]
      let zG5 := patchZone zStar pL wpos pR fL_done (Sum.inl .wEndWaitL)
        (fun r => if r < wL - 1 then Sum.inr (.srRE (Rphys r) (stAtFn SL SR r))
                  else if r = wL - 1 then Sum.inr (.hChkRE (SR (wL - 1)) (stAtFn SL SR (wL - 1)) true)
                  else Sum.inr (.lrL false (Rphys r)))
      have hG5 : φ zG5 = φ zG4 := by
        refine simGS_sweepRight_to hφ (wpos.val + 1) (wL - 1) (by dsimp [wR] at hLR ⊢; omega)
          (fun t => Sum.inr (.hChkRE (SR t) (stAtFn SL SR t) (decide (t + 1 = wL))))
          (fun t => Sum.inr (.srRE (SR t) (stAtFn SL SR t)))
          (fun t => Sum.inr (.srLE (SR (t + 1)) (stAtFn SL SR (t + 1)) (decide (t + 2 = wL)))) ?_ ?_ ?_ ?_ ?_ ?_
        · have hdec : decide (1 = wL) = decide (wL = 1) := decide_one_eq_comm wL
          simpa [zG4, stAtFn, hdec] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_done (Sum.inl .wEndWaitL)
            (fun r => if r = 0 then Sum.inr (.hChkRE (SR 0) false (decide (wL = 1))) else fR_m r) (r := 0) (by omega)
        · intro t ht
          have h1 : (⟨wpos.val + 1 + 1 + t, by omega⟩ : Fin L) = ⟨wpos.val + 1 + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1]; simp [zG4, fR_m, hm_eq, patchZone_R _ _ _ _ (by omega : t + 1 < pR.val - wpos.val - 1),
            show t + 1 < wL by omega, SR, show t + 1 + 1 = t + 2 by omega]
        · intro t ht; simp [show t + 1 ≠ wL by omega, simDetFwd, simDetFwdBB, Option.map, show t + 1 + 1 = t + 2 by omega]
        · simp [zG5, patchZone_R _ _ _ _ (by omega : wL - 1 < pR.val - wpos.val - 1), show wL - 1 + 1 = wL by omega]
        · intro t ht; simp [zG5, patchZone_R _ _ _ _ (by omega : t < pR.val - wpos.val - 1), ht, SR]
        · intro k hk; dsimp only [zG5, zG4, fR_m]
          refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => ?_)
          simp only [hm_eq]
          have : wL ≤ k.val - (wpos.val + 1) := by omega
          simp [show ¬ (k.val - (wpos.val + 1) < wL - 1) by omega, show k.val - (wpos.val + 1) ≠ wL - 1 by omega,
            show k.val - (wpos.val + 1) ≠ 0 by omega, show ¬ (k.val - (wpos.val + 1) < wL) by omega]
      -- At `(wpos + wL, wpos + wL + 1)`: `(hChkRE _ _ true, lrL false _)` is FORBIDDEN!
      have hadj := simGS_allowed hφ (by rw [hG5, hG4, hG3, hG2, hG1]; exact hne_E2)
        ⟨wpos.val + wL, by dsimp [wR] at hLR ⊢; omega⟩ (by dsimp [wR] at hLR ⊢; omega)
      have h1 : (⟨wpos.val + wL, by dsimp [wR] at hLR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨(⟨wpos.val + wL, by dsimp [wR] at hLR ⊢; omega⟩ : Fin L).val + 1, by dsimp [wR] at hLR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + wL, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h2, h1] at hadj
      simp only [zG5, patchZone_R _ _ _ _ (by omega : wL - 1 < pR.val - wpos.val - 1),
        patchZone_R _ _ _ _ (by omega : wL < pR.val - wpos.val - 1),
        lt_irrefl, show ¬ (wL < wL - 1) by omega, show wL ≠ wL - 1 by omega, ↓reduceIte] at hadj
      simp [simAllowed] at hadj
    exact ⟨hEqW, by dsimp only [stm] at hstm; rwa [hm_eq] at hstm⟩

lemma forward_sim_io_verify {M : WallLift} {L : ℕ} {mask : Fin L → Bool}
    {φ : (Fin L → SimSym M) → ℂ} (hφ : (simLift M).IsGroundState L mask φ)
    (zStar : Fin L → SimSym M) (hzStar : φ zStar ≠ 0)
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hzL : zStar pL = Sum.inl (.rest true)) (hzR : zStar pR = Sum.inl (.rest true))
    (Lphys Rphys : ℕ → M.Sym)
    (hGo0 : φ (patchZone zStar pL wpos pR
      (fun r => Sum.inr (.llR true (Lphys r))) (Sum.inl (.wGo0 false))
      (fun r => Sum.inr (.lrL false (Rphys r)))) = φ zStar) :
    let wL := wpos.val - pL.val - 1
    let wR := pR.val - wpos.val - 1
    let SL : ℕ → M.Sym := fun j => Lphys (wL - 1 - j)
    let SR : ℕ → M.Sym := fun j => Rphys j
    wL = wR ∧ PairStackOk wL SL SR := by
  intro wL wR SL SR
  have hwpos_lt := wpos.isLt
  have hpR_lt := pR.isLt
  have hwL : 1 ≤ wL := by dsimp [wL]; omega
  have hwR : 1 ≤ wR := by dsimp [wR]; omega
  let m := min wL wR
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  -- Loop state after `j` slots (`0 ≤ j ≤ m`):
  let ioSt (j : ℕ) : Fin L → SimSym M :=
    patchZone zStar pL wpos pR
      (fun r => if r < wL - j then Sum.inr (.llR true (Lphys r))
                else Sum.inr (.slRO (Lphys r) (decide (r = wL - j))))
      (if j = 0 then Sum.inl (.wGo0 false) else Sum.inl (.wGo false (stAtFn SL SR j)))
      (fun r => if r < j then Sum.inr (.srLE (Rphys r) (stAtFn SL SR r) (decide (r + 1 = j)))
                else Sum.inr (.lrL false (Rphys r)))
  have hio0 : φ (ioSt 0) = φ zStar := by
    have heq : ioSt 0 = patchZone zStar pL wpos pR
        (fun r => Sum.inr (.llR true (Lphys r))) (Sum.inl (.wGo0 false))
        (fun r => Sum.inr (.lrL false (Rphys r))) := by
      funext k; dsimp only [ioSt]
      refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => by simp) (fun _ _ => by simp)
      have : k.val - (pL.val + 1) < wL := by dsimp [wL]; omega
      simp [this]
    rw [heq]; exact hGo0
  -- Inductive walk across `j = 0 .. m`: proves `φ (ioSt j) = φ zStar` and `∀ j' < j, stAtFn SL SR j' = false → M.allowed (SL j') (SR j') = true`!
  have hloop : ∀ j ≤ m, φ (ioSt j) = φ zStar ∧
      (∀ j' < j, stAtFn SL SR j' = false → M.allowed (SL j') (SR j') = true) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨hio0, fun _ h => by omega⟩
    | succ j ih =>
      intro hj_le
      obtain ⟨hφj, hokj⟩ := ih (by omega)
      have hj_wL : j < wL := by dsimp [m] at hj_le; omega
      have hj_wR : j < wR := by dsimp [m] at hj_le; omega
      have hne_j : φ (ioSt j) ≠ 0 := by rw [hφj]; exact hzStar
      by_cases hj0 : j = 0
      · -- Slot `j = 0`: 4 direct steps!
        subst hj0
        let zA := patchZone zStar pL wpos pR
          (fun r => if r = wL - 1 then Sum.inr (.slWait true) else Sum.inr (.llR true (Lphys r)))
          (Sum.inl (.wToR false false (SL 0)))
          (fun r => Sum.inr (.lrL false (Rphys r)))
        have hA : φ zA = φ (ioSt 0) := by
          refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
            (Sum.inr (.slWait true)) (Sum.inl (.wToR false false (SL 0))) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2, h1]; simp only [ioSt, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              patchZone_W, Nat.sub_zero, show wL - 1 < wL by omega, ↓reduceIte]
            simp [SL, simDetFwd, simDetFwdBW, Option.map]
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [zA, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1)]
          · have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2]; simp [zA, patchZone_W]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [zA, ioSt]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => by simp)
            simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega,
              show k.val - (pL.val + 1) < wL by dsimp [wL]; omega]
        have hal0 : M.allowed (SL 0) (SR 0) = true := by
          have hadj := simGS_allowed hφ (by rw [hA]; exact hne_j) wpos (by omega)
          have h1 : zA wpos = Sum.inl (.wToR false false (SL 0)) := patchZone_W _ _ _ _
          have h2 : zA ⟨wpos.val + 1, by omega⟩ = Sum.inr (.lrL false (SR 0)) := by
            have := patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR)
              (fun r => if r = wL - 1 then Sum.inr (.slWait true) else Sum.inr (.llR true (Lphys r)))
              (Sum.inl (.wToR false false (SL 0))) (fun r => Sum.inr (.lrL false (Rphys r))) (r := 0) (by omega)
            simpa [zA, SR] using this
          rw [h2, h1] at hadj; simpa [simAllowed] using hadj
        let zB := patchZone zStar pL wpos pR
          (fun r => if r = wL - 1 then Sum.inr (.slWait true) else Sum.inr (.llR true (Lphys r)))
          (Sum.inl (.wWaitR false))
          (fun r => if r = 0 then Sum.inr (.hPair false false (SL 0) (SR 0)) else Sum.inr (.lrL false (Rphys r)))
        have hB : φ zB = φ zA := by
          refine simGS_step hφ wpos (by omega)
            (Sum.inl (.wWaitR false)) (Sum.inr (.hPair false false (SL 0) (SR 0))) ?_ ?_ ?_ ?_
          · have h2 : zA ⟨wpos.val + 1, by omega⟩ = Sum.inr (.lrL false (SR 0)) := by
              simpa [zA, SR] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR)
                (fun r => if r = wL - 1 then Sum.inr (.slWait true) else Sum.inr (.llR true (Lphys r)))
                (Sum.inl (.wToR false false (SL 0))) (fun r => Sum.inr (.lrL false (Rphys r))) (r := 0) (by omega)
            rw [h2]; dsimp only [zA]; rw [patchZone_W]; simp [simDetFwd, simDetFwdWB, Option.map, hal0]
          · exact patchZone_W _ _ _ _
          · simpa [zB] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR)
              (fun r => if r = wL - 1 then Sum.inr (.slWait true) else Sum.inr (.llR true (Lphys r)))
              (Sum.inl (.wWaitR false))
              (fun r => if r = 0 then Sum.inr (.hPair false false (SL 0) (SR 0)) else Sum.inr (.lrL false (Rphys r))) (r := 0) (by omega)
          · intro k hk1 hk2
            have hkv2 : k.val ≠ wpos.val + 1 := fun e => hk2 (Fin.ext e)
            dsimp only [zB, zA]
            refine patchZone_eq_of zStar (fun _ _ => rfl) (fun hW => absurd hW hk1) (fun hR1 hR2 => ?_)
            simp [show k.val - (wpos.val + 1) ≠ 0 by omega]
        let zC := patchZone zStar pL wpos pR
          (fun r => if r = wL - 1 then Sum.inr (.slWait true) else Sum.inr (.llR true (Lphys r)))
          (Sum.inl (.wToL false (stAtFn SL SR 1) (SL 0)))
          (fun r => if r = 0 then Sum.inr (.srLE (SR 0) false true) else Sum.inr (.lrL false (Rphys r)))
        have hC : φ zC = φ zB := by
          refine simGS_step hφ wpos (by omega)
            (Sum.inl (.wToL false (stAtFn SL SR 1) (SL 0))) (Sum.inr (.srLE (SR 0) false true)) ?_ ?_ ?_ ?_
          · have h2 : zB ⟨wpos.val + 1, by omega⟩ = Sum.inr (.hPair false false (SL 0) (SR 0)) := by
              simpa [zB] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR)
                (fun r => if r = wL - 1 then Sum.inr (.slWait true) else Sum.inr (.llR true (Lphys r)))
                (Sum.inl (.wWaitR false))
                (fun r => if r = 0 then Sum.inr (.hPair false false (SL 0) (SR 0)) else Sum.inr (.lrL false (Rphys r))) (r := 0) (by omega)
            rw [h2]; dsimp only [zB]; rw [patchZone_W]; simp [simDetFwd, simDetFwdWB, Option.map, hal0, stAtFn]
          · exact patchZone_W _ _ _ _
          · simpa [zC] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR)
              (fun r => if r = wL - 1 then Sum.inr (.slWait true) else Sum.inr (.llR true (Lphys r)))
              (Sum.inl (.wToL false (stAtFn SL SR 1) (SL 0)))
              (fun r => if r = 0 then Sum.inr (.srLE (SR 0) false true) else Sum.inr (.lrL false (Rphys r))) (r := 0) (by omega)
          · intro k hk1 hk2
            have hkv2 : k.val ≠ wpos.val + 1 := fun e => hk2 (Fin.ext e)
            dsimp only [zC, zB]
            refine patchZone_eq_of zStar (fun _ _ => rfl) (fun hW => absurd hW hk1) (fun hR1 hR2 => ?_)
            simp [show k.val - (wpos.val + 1) ≠ 0 by omega]
        have hD : φ (ioSt 1) = φ zC := by
          refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
            (Sum.inr (.slRO (SL 0) true)) (Sum.inl (.wGo false (stAtFn SL SR 1))) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2, h1]; simp only [zC, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), patchZone_W, ↓reduceIte]
            simp [simDetFwd, simDetFwdBW, Option.map]
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [ioSt, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), SL]
          · have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2]; simp [ioSt, patchZone_W]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [ioSt, zC]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun hR1 hR2 => ?_)
            · simp [show k.val - (pL.val + 1) < wL - 1 by dsimp [wL]; omega,
                show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
            · by_cases h0 : k.val - (wpos.val + 1) = 0
              · simp [h0, SR, stAtFn]
              · simp [h0, show ¬ (k.val - (wpos.val + 1) < 1) by omega]
        refine ⟨by rw [hD, hC, hB, hA, hφj], fun j' hj' _ => ?_⟩
        have : j' = 0 := by omega
        subst this; exact hal0
      · -- Slot `1 ≤ j < m`: clean 7-milestone walk (start → pick → grab → toR → pair → retL → write → done)!
        have hj1 : 1 ≤ j := by omega
        let st := stAtFn SL SR j
        let stn := stAtFn SL SR (j + 1)
        have hstn : stn = (st || (SL j).isLeft || (SR j).isLeft) := by simp [stn, st, stAtFn, Bool.or_assoc]
        -- Milestone 1: `IO_pick_start` + `sweepLeft` (`j - 1` steps) -> `hPickLO st (SL (j - 1)) true` at `wpos - j`!
        let fR_init : ℕ → SimSym M := fun r =>
          if r < j then Sum.inr (.srLE (Rphys r) (stAtFn SL SR r) (decide (r + 1 = j)))
          else Sum.inr (.lrL false (Rphys r))
        let z1a := patchZone zStar pL wpos pR
          (fun r => if r < wL - j then Sum.inr (.llR true (Lphys r))
                    else if r = wL - 1 then Sum.inr (.hPickLO st (SL 0) (decide (j = 1)))
                    else Sum.inr (.slRO (Lphys r) (decide (r = wL - j))))
          (Sum.inl (.wWaitL false)) fR_init
        have h1a : φ z1a = φ (ioSt j) := by
          refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
            (Sum.inr (.hPickLO st (SL 0) (decide (j = 1)))) (Sum.inl (.wWaitL false)) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2, h1]; simp only [ioSt, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              patchZone_W, show ¬ (wL - 1 < wL - j) by omega, hj0, ↓reduceIte]
            have hdec : decide (wL - 1 = wL - j) = decide (j = 1) := by by_cases h : j = 1 <;> simp [h]; omega
            rw [hdec]; simp [SL, st, simDetFwd, simDetFwdBW, Option.map]
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z1a, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), show ¬ (wL - 1 < wL - j) by omega]
          · have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2]; exact patchZone_W _ _ _ _
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [z1a, ioSt, fR_init]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
            simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
        let z1b := patchZone zStar pL wpos pR
          (fun r => if r < wL - j then Sum.inr (.llR true (Lphys r))
                    else if r = wL - j then Sum.inr (.hPickLO st (SL (j - 1)) true)
                    else Sum.inr (.slLO (Lphys r)))
          (Sum.inl (.wWaitL false)) fR_init
        have h1b : φ z1b = φ z1a := by
          refine simGS_sweepLeft_to hφ (wpos.val - 1) (j - 1) (by dsimp [wL] at hj_wL ⊢; omega) (by omega)
            (fun t => Sum.inr (.hPickLO st (SL t) (decide (t = j - 1))))
            (fun t => Sum.inr (.slRO (SL (t + 1)) (decide (t + 1 = j - 1))))
            (fun t => Sum.inr (.slLO (SL t))) ?_ ?_ ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp only [z1a, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              show ¬ (wL - 1 < wL - j) by omega, ↓reduceIte]
            have hdec : decide (j = 1) = decide (0 = j - 1) := by by_cases h : j = 1 <;> simp [h]; omega
            rw [hdec]
          · intro t ht
            have h1 : (⟨wpos.val - 1 - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 2 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp only [z1a, patchZone_L _ _ _ _ (by omega : wL - 2 - t < wpos.val - pL.val - 1),
              show ¬ (wL - 2 - t < wL - j) by omega, show wL - 2 - t ≠ wL - 1 by omega, ↓reduceIte]
            have hdec : decide (wL - 2 - t = wL - j) = decide (t + 1 = j - 1) := by by_cases h : t + 1 = j - 1 <;> simp [h] <;> omega
            simp [SL, hdec, show wL - 1 - (t + 1) = wL - 2 - t by omega]
          · intro t ht
            simp [show t ≠ j - 1 by omega, simDetFwd, simDetFwdBB, Option.map]
          · have h1 : (⟨wpos.val - 1 - (j - 1), by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z1b, patchZone_L _ _ _ _ (by omega : wL - j < wpos.val - pL.val - 1)]
          · intro t ht
            have h1 : (⟨wpos.val - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z1b, patchZone_L _ _ _ _ (by omega : wL - 1 - t < wpos.val - pL.val - 1),
              show ¬ (wL - 1 - t < wL - j) by omega, show wL - 1 - t ≠ wL - j by omega, SL]
          · intro k hk
            dsimp only [z1b, z1a]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
            have : k.val - (pL.val + 1) < wL - j := by dsimp [wL]; omega
            simp [this]
        -- Milestone 2: `IO_pick_grab` at `(wpos - j - 1, wpos - j)` -> `sweepRight` (`IO_toR_L`, `j - 1` steps) -> `IO_toR_W`!
        let z2a := patchZone zStar pL wpos pR
          (fun r => if r < wL - 1 - j then Sum.inr (.llR true (Lphys r))
                    else if r = wL - 1 - j then Sum.inr (.slWait true)
                    else if r = wL - j then Sum.inr (.hToRLO st (SL (j - 1)) (SL j))
                    else Sum.inr (.slLO (Lphys r)))
          (Sum.inl (.wWaitL false)) fR_init
        have h2a : φ z2a = φ z1b := by
          refine simGS_step hφ ⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ (by dsimp [wL] at hj_wL ⊢; omega)
            (Sum.inr (.slWait true)) (Sum.inr (.hToRLO st (SL (j - 1)) (SL j))) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2 : (⟨(⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L).val + 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h2, h1]; simp [z1b, patchZone_L _ _ _ _ (by omega : wL - 1 - j < wpos.val - pL.val - 1),
              patchZone_L _ _ _ _ (by omega : wL - j < wpos.val - pL.val - 1),
              show wL - 1 - j < wL - j by omega, SL, simDetFwd, simDetFwdBB, Option.map]
          · have h1 : (⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z2a, patchZone_L _ _ _ _ (by omega : wL - 1 - j < wpos.val - pL.val - 1)]
          · have h2 : (⟨(⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L).val + 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h2]; simp [z2a, patchZone_L _ _ _ _ (by omega : wL - j < wpos.val - pL.val - 1),
              show ¬ (wL - j < wL - 1 - j) by omega, show wL - j ≠ wL - 1 - j by omega]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - j - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val - j := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [z2a, z1b]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
            by_cases hlt : k.val - (pL.val + 1) < wL - 1 - j
            · simp [hlt, show k.val - (pL.val + 1) < wL - j by omega]
            · simp [hlt, show k.val - (pL.val + 1) ≠ wL - 1 - j by dsimp [wL]; omega,
                show k.val - (pL.val + 1) ≠ wL - j by dsimp [wL]; omega,
                show ¬ (k.val - (pL.val + 1) < wL - j) by dsimp [wL]; omega]
        let z2b := patchZone zStar pL wpos pR
          (fun r => if r < wL - 1 - j then Sum.inr (.llR true (Lphys r))
                    else if r = wL - 1 - j then Sum.inr (.slWait true)
                    else if r = wL - 1 then Sum.inr (.hToRLO st (SL 0) (SL j))
                    else Sum.inr (.slRO (Lphys r) false))
          (Sum.inl (.wWaitL false)) fR_init
        have h2b : φ z2b = φ z2a := by
          refine simGS_sweepRight_to hφ (wpos.val - j) (j - 1) (by omega)
            (fun t => Sum.inr (.hToRLO st (SL (j - 1 - t)) (SL j)))
            (fun t => Sum.inr (.slRO (SL (j - 1 - t)) false))
            (fun t => Sum.inr (.slLO (SL (j - 2 - t)))) ?_ ?_ ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - j, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z2a, patchZone_L _ _ _ _ (by omega : wL - j < wpos.val - pL.val - 1),
              show ¬ (wL - j < wL - 1 - j) by omega, show wL - j ≠ wL - 1 - j by omega]
          · intro t ht
            have h1 : (⟨wpos.val - j + 1 + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j + 1 + t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z2a, patchZone_L _ _ _ _ (by omega : wL - j + 1 + t < wpos.val - pL.val - 1),
              show ¬ (wL - j + 1 + t < wL - 1 - j) by omega, show wL - j + 1 + t ≠ wL - 1 - j by omega,
              show wL - j + 1 + t ≠ wL - j by omega, SL, show wL - 1 - (j - 2 - t) = wL - j + 1 + t by omega]
          · intro t ht; simp [simDetFwd, simDetFwdBB, Option.map, show j - 2 - t = j - 1 - (t + 1) by omega]
          · have h1 : (⟨wpos.val - j + (j - 1), by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z2b, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              show ¬ (wL - 1 < wL - 1 - j) by omega, show wL - 1 ≠ wL - 1 - j by omega]
          · intro t ht
            have h1 : (⟨wpos.val - j + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j + t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z2b, patchZone_L _ _ _ _ (by omega : wL - j + t < wpos.val - pL.val - 1),
              show ¬ (wL - j + t < wL - 1 - j) by omega, show wL - j + t ≠ wL - 1 - j by omega,
              show wL - j + t ≠ wL - 1 by omega, SL, show wL - 1 - (j - 1 - t) = wL - j + t by omega]
          · intro k hk
            dsimp only [z2b, z2a]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
            have : k.val - (pL.val + 1) ≤ wL - 1 - j := by dsimp [wL] at hk ⊢; omega
            by_cases hlt : k.val - (pL.val + 1) < wL - 1 - j
            · simp [hlt]
            · simp [show k.val - (pL.val + 1) = wL - 1 - j by omega]
        -- Milestone 3: `IO_toR_W` + `IO_enterR` + `sweepRight` (`IO_toR_R`, `j - 1` steps) -> `hToRRE` at `wpos + j`!
        let fL_wait : ℕ → SimSym M := fun r =>
          if r < wL - 1 - j then Sum.inr (.llR true (Lphys r))
          else if r = wL - 1 - j then Sum.inr (.slWait true)
          else Sum.inr (.slRO (Lphys r) false)
        let z3a := patchZone zStar pL wpos pR fL_wait (Sum.inl (.wToR false st (SL j))) fR_init
        have h3a : φ z3a = φ z2b := by
          refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
            (Sum.inr (.slRO (SL 0) false)) (Sum.inl (.wToR false st (SL j))) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2, h1]; simp [z2b, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              patchZone_W, show ¬ (wL - 1 < wL - 1 - j) by omega, show wL - 1 ≠ wL - 1 - j by omega,
              simDetFwd, simDetFwdBW, Option.map]
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z3a, fL_wait, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              show ¬ (wL - 1 < wL - 1 - j) by omega, show wL - 1 ≠ wL - 1 - j by omega, SL]
          · have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2]; exact patchZone_W _ _ _ _
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [z3a, z2b, fL_wait]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
            simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
        let z3b := patchZone zStar pL wpos pR fL_wait (Sum.inl (.wWaitR false))
          (fun r => if r = 0 then Sum.inr (.hToRRE st (SR 0) false (decide (j = 1)) (SL j)) else fR_init r)
        have h3b : φ z3b = φ z3a := by
          refine simGS_step hφ wpos (by omega)
            (Sum.inl (.wWaitR false)) (Sum.inr (.hToRRE st (SR 0) false (decide (j = 1)) (SL j))) ?_ ?_ ?_ ?_
          · have h2 : z3a ⟨wpos.val + 1, by omega⟩ = Sum.inr (.srLE (SR 0) false (decide (j = 1))) := by
              have := patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_wait (Sum.inl (.wToR false st (SL j))) fR_init (r := 0) (by omega)
              have hdec : decide (1 = j) = decide (j = 1) := decide_one_eq_comm j
              simpa [z3a, fR_init, show 0 < j by omega, hdec, SR, stAtFn] using this
            rw [h2]; dsimp only [z3a]; rw [patchZone_W]; simp [simDetFwd, simDetFwdWB, Option.map]
          · exact patchZone_W _ _ _ _
          · simpa [z3b] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_wait (Sum.inl (.wWaitR false))
              (fun r => if r = 0 then Sum.inr (.hToRRE st (SR 0) false (decide (j = 1)) (SL j)) else fR_init r) (r := 0) (by omega)
          · intro k hk1 hk2
            have hkv2 : k.val ≠ wpos.val + 1 := fun e => hk2 (Fin.ext e)
            dsimp only [z3b, z3a]
            refine patchZone_eq_of zStar (fun _ _ => rfl) (fun hW => absurd hW hk1) (fun hR1 hR2 => ?_)
            simp [show k.val - (wpos.val + 1) ≠ 0 by omega]
        let z3c := patchZone zStar pL wpos pR fL_wait (Sum.inl (.wWaitR false))
          (fun r => if r < j - 1 then Sum.inr (.srRE (Rphys r) (stAtFn SL SR r))
                    else if r = j - 1 then Sum.inr (.hToRRE st (SR (j - 1)) (stAtFn SL SR (j - 1)) true (SL j))
                    else Sum.inr (.lrL false (Rphys r)))
        have h3c : φ z3c = φ z3b := by
          refine simGS_sweepRight_to hφ (wpos.val + 1) (j - 1) (by dsimp [wR] at hj_wR ⊢; omega)
            (fun t => Sum.inr (.hToRRE st (SR t) (stAtFn SL SR t) (decide (t + 1 = j)) (SL j)))
            (fun t => Sum.inr (.srRE (SR t) (stAtFn SL SR t)))
            (fun t => Sum.inr (.srLE (SR (t + 1)) (stAtFn SL SR (t + 1)) (decide (t + 2 = j)))) ?_ ?_ ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val + 1, by omega⟩ : Fin L) = ⟨wpos.val + 1 + 0, by omega⟩ := Fin.ext rfl
            rw [h1]; simp [z3b, patchZone_R _ _ _ _ (by omega : 0 < pR.val - wpos.val - 1), stAtFn, eq_comm]
          · intro t ht
            have h1 : (⟨wpos.val + 1 + 1 + t, by omega⟩ : Fin L) = ⟨wpos.val + 1 + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; simp [z3b, fR_init, patchZone_R _ _ _ _ (by omega : t + 1 < pR.val - wpos.val - 1),
              show t + 1 < j by omega, SR, show t + 1 + 1 = t + 2 by omega]
          · intro t ht; simp [show t + 1 ≠ j by omega, simDetFwd, simDetFwdBB, Option.map, show t + 1 + 1 = t + 2 by omega]
          · have h1 : (⟨wpos.val + 1 + (j - 1), by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + (j - 1), by omega⟩ := rfl
            simp [z3c, patchZone_R _ _ _ _ (by omega : j - 1 < pR.val - wpos.val - 1), show j - 1 + 1 = j by omega]
          · intro t ht
            simp [z3c, patchZone_R _ _ _ _ (by omega : t < pR.val - wpos.val - 1), ht, SR]
          · intro k hk
            dsimp only [z3c, z3b, fR_init]
            refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => ?_)
            have : j ≤ k.val - (wpos.val + 1) := by omega
            simp [show ¬ (k.val - (wpos.val + 1) < j - 1) by omega,
              show k.val - (wpos.val + 1) ≠ j - 1 by omega,
              show k.val - (wpos.val + 1) ≠ 0 by omega,
              show ¬ (k.val - (wpos.val + 1) < j) by omega]
        -- ALLOWED CHECK at `(wpos + j, wpos + j + 1)` -> `st || M.allowed (SL j) (SR j) = true`!
        have hst_al : (st || M.allowed (SL j) (SR j)) = true := by
          have hadj := simGS_allowed hφ (by rw [h3c, h3b, h3a, h2b, h2a, h1b, h1a]; exact hne_j)
            ⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ (by dsimp [wR] at hj_wR ⊢; omega)
          have h1 : (⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + (j - 1), by omega⟩ := Fin.ext (by dsimp; omega)
          have h2 : (⟨(⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L).val + 1, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + j, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h2, h1] at hadj
          simp only [z3c, patchZone_R _ _ _ _ (by omega : j - 1 < pR.val - wpos.val - 1),
            patchZone_R _ _ _ _ (by omega : j < pR.val - wpos.val - 1),
            lt_irrefl, show ¬ (j < j - 1) by omega, show j ≠ j - 1 by omega, ↓reduceIte] at hadj
          simpa [SR, simAllowed] using hadj
        -- Milestone 4: `IO_pair` + `IO_adv` + `sweepLeft` (`IO_retL_R`) + `IO_retL_W` -> `wToL`!
        let z4a := patchZone zStar pL wpos pR fL_wait (Sum.inl (.wWaitR false))
          (fun r => if r < j then Sum.inr (.srRE (Rphys r) (stAtFn SL SR r))
                    else if r = j then Sum.inr (.hPair false st (SL j) (SR j))
                    else Sum.inr (.lrL false (Rphys r)))
        have h4a : φ z4a = φ z3c := by
          refine simGS_step hφ ⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ (by dsimp [wR] at hj_wR ⊢; omega)
            (Sum.inr (.srRE (SR (j - 1)) (stAtFn SL SR (j - 1)))) (Sum.inr (.hPair false st (SL j) (SR j))) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + (j - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨(⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L).val + 1, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h2, h1]; simp [z3c, patchZone_R _ _ _ _ (by omega : j - 1 < pR.val - wpos.val - 1),
              patchZone_R _ _ _ _ (by omega : j < pR.val - wpos.val - 1),
              show ¬ (j < j - 1) by omega, show j ≠ j - 1 by omega, SR, simDetFwd, simDetFwdBB, Option.map, hst_al]
          · have h1 : (⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + (j - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; simp [z4a, patchZone_R _ _ _ _ (by omega : j - 1 < pR.val - wpos.val - 1), show j - 1 < j by omega, SR]
          · have h2 : (⟨(⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L).val + 1, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h2]; simp [z4a, patchZone_R _ _ _ _ (by omega : j < pR.val - wpos.val - 1)]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val + j := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val + j + 1 := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [z4a, z3c]
            refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => ?_)
            by_cases hlt : k.val - (wpos.val + 1) < j - 1
            · simp [hlt, show k.val - (wpos.val + 1) < j by omega]
            · simp [hlt, show k.val - (wpos.val + 1) ≠ j - 1 by omega,
                show ¬ (k.val - (wpos.val + 1) < j) by omega, show k.val - (wpos.val + 1) ≠ j by omega]
        let z4b := patchZone zStar pL wpos pR fL_wait (Sum.inl (.wWaitR false))
          (fun r => if r < j - 1 then Sum.inr (.srRE (Rphys r) (stAtFn SL SR r))
                    else if r = j - 1 then Sum.inr (.hRetLRE stn (SR (j - 1)) (stAtFn SL SR (j - 1)) (SL j))
                    else if r = j then Sum.inr (.srLE (SR j) st true)
                    else Sum.inr (.lrL false (Rphys r)))
        have h4b : φ z4b = φ z4a := by
          refine simGS_step hφ ⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ (by dsimp [wR] at hj_wR ⊢; omega)
            (Sum.inr (.hRetLRE stn (SR (j - 1)) (stAtFn SL SR (j - 1)) (SL j))) (Sum.inr (.srLE (SR j) st true)) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + (j - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨(⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L).val + 1, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h2, h1]; simp [z4a, patchZone_R _ _ _ _ (by omega : j - 1 < pR.val - wpos.val - 1),
              patchZone_R _ _ _ _ (by omega : j < pR.val - wpos.val - 1),
              show j - 1 < j by omega, SR, simDetFwd, simDetFwdBB, Option.map, hst_al, hstn]
          · have h1 : (⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + (j - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; simp [z4b, patchZone_R _ _ _ _ (by omega : j - 1 < pR.val - wpos.val - 1)]
          · have h2 : (⟨(⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L).val + 1, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h2]; simp [z4b, patchZone_R _ _ _ _ (by omega : j < pR.val - wpos.val - 1),
              show ¬ (j < j - 1) by omega, show j ≠ j - 1 by omega]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val + j := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val + j + 1 := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [z4b, z4a]
            refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => ?_)
            by_cases hlt : k.val - (wpos.val + 1) < j - 1
            · simp [hlt, show k.val - (wpos.val + 1) < j by omega]
            · simp [hlt, show k.val - (wpos.val + 1) ≠ j - 1 by omega,
                show ¬ (k.val - (wpos.val + 1) < j) by omega, show k.val - (wpos.val + 1) ≠ j by omega]
        let fR_next : ℕ → SimSym M := fun r =>
          if r < j + 1 then Sum.inr (.srLE (Rphys r) (stAtFn SL SR r) (decide (r + 1 = j + 1)))
          else Sum.inr (.lrL false (Rphys r))
        let z4c := patchZone zStar pL wpos pR fL_wait (Sum.inl (.wWaitR false))
          (fun r => if r = 0 then Sum.inr (.hRetLRE stn (SR 0) false (SL j)) else fR_next r)
        have h4c : φ z4c = φ z4b := by
          refine simGS_sweepLeft_to hφ (wpos.val + j) (j - 1) (by omega) (by dsimp [wR] at hj_wR ⊢; omega)
            (fun t => Sum.inr (.hRetLRE stn (SR (j - 1 - t)) (stAtFn SL SR (j - 1 - t)) (SL j)))
            (fun t => Sum.inr (.srRE (SR (j - 2 - t)) (stAtFn SL SR (j - 2 - t))))
            (fun t => Sum.inr (.srLE (SR (j - 1 - t)) (stAtFn SL SR (j - 1 - t)) false)) ?_ ?_ ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val + j, by dsimp [wR] at hj_wR ⊢; omega⟩ : Fin L) = ⟨wpos.val + 1 + (j - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; simp [z4b, patchZone_R _ _ _ _ (by omega : j - 1 < pR.val - wpos.val - 1)]
          · intro t ht
            have h1 : (⟨wpos.val + j - 1 - t, by omega⟩ : Fin L) = ⟨wpos.val + 1 + (j - 2 - t), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; simp [z4b, patchZone_R _ _ _ _ (by omega : j - 2 - t < pR.val - wpos.val - 1),
              show j - 2 - t < j - 1 by omega, SR]
          · intro t ht; simp [simDetFwd, simDetFwdBB, Option.map, show j - 2 - t = j - 1 - (t + 1) by omega]
          · have h1 : (⟨wpos.val + j - (j - 1), by omega⟩ : Fin L) = ⟨wpos.val + 1 + 0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; simp [z4c, patchZone_R _ _ _ _ (by omega : 0 < pR.val - wpos.val - 1), stAtFn]
          · intro t ht
            have h1 : (⟨wpos.val + j - t, by omega⟩ : Fin L) = ⟨wpos.val + 1 + (j - 1 - t), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; simp only [z4c, fR_next, patchZone_R _ _ _ _ (by omega : j - 1 - t < pR.val - wpos.val - 1),
              show j - 1 - t ≠ 0 by omega, show j - 1 - t < j + 1 by omega, show j - 1 - t + 1 ≠ j + 1 by omega,
              ↓reduceIte, decide_false, SR]
          · intro k hk
            dsimp only [z4c, z4b, fR_next]
            refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => ?_)
            by_cases heq : k.val - (wpos.val + 1) = j
            · simp [heq, hj0, show ¬ (j < j - 1) by omega, show j ≠ j - 1 by omega, SR, st]
            · simp [heq, show ¬ (k.val - (wpos.val + 1) < j + 1) by omega,
                show ¬ (k.val - (wpos.val + 1) < j - 1) by omega, show k.val - (wpos.val + 1) ≠ j - 1 by omega,
                show k.val - (wpos.val + 1) ≠ 0 by omega]
        let z4d := patchZone zStar pL wpos pR fL_wait (Sum.inl (.wToL false stn (SL j))) fR_next
        have h4d : φ z4d = φ z4c := by
          refine simGS_step hφ wpos (by omega)
            (Sum.inl (.wToL false stn (SL j))) (Sum.inr (.srLE (SR 0) false false)) ?_ ?_ ?_ ?_
          · have h2 : z4c ⟨wpos.val + 1, by omega⟩ = Sum.inr (.hRetLRE stn (SR 0) false (SL j)) := by
              simpa [z4c] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_wait (Sum.inl (.wWaitR false))
                (fun r => if r = 0 then Sum.inr (.hRetLRE stn (SR 0) false (SL j)) else fR_next r) (r := 0) (by omega)
            rw [h2]; dsimp only [z4c]; rw [patchZone_W]; simp [simDetFwd, simDetFwdWB, Option.map]
          · exact patchZone_W _ _ _ _
          · have h2 := patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_wait (Sum.inl (.wToL false stn (SL j))) fR_next (r := 0) (by omega)
            simpa [z4d, fR_next, SR, stAtFn, show (0 : ℕ) ≠ j by omega] using h2
          · intro k hk1 hk2
            have hkv2 : k.val ≠ wpos.val + 1 := fun e => hk2 (Fin.ext e)
            dsimp only [z4d, z4c]
            refine patchZone_eq_of zStar (fun _ _ => rfl) (fun hW => absurd hW hk1) (fun hR1 hR2 => ?_)
            simp [show k.val - (wpos.val + 1) ≠ 0 by omega]
        -- Milestone 5: `IO_retL_enter` + `sweepLeft` (`IO_retL_L`) + `IO_write` + `sweepRight` (`IO_doneL_step`) + `IO_doneL_W` -> `ioSt (j + 1)`!
        let z5a := patchZone zStar pL wpos pR
          (fun r => if r = wL - 1 then Sum.inr (.hRetLLO stn (SL 0) (SL j)) else fL_wait r)
          (Sum.inl (.wWaitL false)) fR_next
        have h5a : φ z5a = φ z4d := by
          refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
            (Sum.inr (.hRetLLO stn (SL 0) (SL j))) (Sum.inl (.wWaitL false)) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2, h1]; simp [z4d, fL_wait, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              patchZone_W, show ¬ (wL - 1 < wL - 1 - j) by omega, show wL - 1 ≠ wL - 1 - j by omega,
              SL, simDetFwd, simDetFwdBW, Option.map]
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5a, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1)]
          · have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2]; exact patchZone_W _ _ _ _
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [z5a, z4d]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
            simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
        let z5b := patchZone zStar pL wpos pR
          (fun r => if r < wL - 1 - j then Sum.inr (.llR true (Lphys r))
                    else if r = wL - 1 - j then Sum.inr (.slWait true)
                    else if r = wL - j then Sum.inr (.hRetLLO stn (SL (j - 1)) (SL j))
                    else Sum.inr (.slLO (Lphys r)))
          (Sum.inl (.wWaitL false)) fR_next
        have h5b : φ z5b = φ z5a := by
          refine simGS_sweepLeft_to hφ (wpos.val - 1) (j - 1) (by dsimp [wL] at hj_wL ⊢; omega) (by omega)
            (fun t => Sum.inr (.hRetLLO stn (SL t) (SL j)))
            (fun t => Sum.inr (.slRO (SL (t + 1)) false))
            (fun t => Sum.inr (.slLO (SL t))) ?_ ?_ ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5a, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1)]
          · intro t ht
            have h1 : (⟨wpos.val - 1 - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 2 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5a, fL_wait, patchZone_L _ _ _ _ (by omega : wL - 2 - t < wpos.val - pL.val - 1),
              show wL - 2 - t ≠ wL - 1 by omega, show ¬ (wL - 2 - t < wL - 1 - j) by omega,
              show wL - 2 - t ≠ wL - 1 - j by omega, SL, show wL - 1 - (t + 1) = wL - 2 - t by omega]
          · intro t _; simp [simDetFwd, simDetFwdBB, Option.map]
          · have h1 : (⟨wpos.val - 1 - (j - 1), by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5b, patchZone_L _ _ _ _ (by omega : wL - j < wpos.val - pL.val - 1),
              show ¬ (wL - j < wL - 1 - j) by omega, show wL - j ≠ wL - 1 - j by omega]
          · intro t ht
            have h1 : (⟨wpos.val - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5b, patchZone_L _ _ _ _ (by omega : wL - 1 - t < wpos.val - pL.val - 1),
              show ¬ (wL - 1 - t < wL - 1 - j) by omega, show wL - 1 - t ≠ wL - 1 - j by omega,
              show wL - 1 - t ≠ wL - j by omega, SL]
          · intro k hk
            dsimp only [z5b, z5a, fL_wait]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
            have : k.val - (pL.val + 1) ≤ wL - 1 - j := by dsimp [wL] at hk ⊢; omega
            by_cases hlt : k.val - (pL.val + 1) < wL - 1 - j
            · simp [hlt, show k.val - (pL.val + 1) ≠ wL - 1 by omega]
            · simp [show k.val - (pL.val + 1) = wL - 1 - j by omega, show wL - 1 - j ≠ wL - 1 by omega]
        let z5c := patchZone zStar pL wpos pR
          (fun r => if r < wL - 1 - j then Sum.inr (.llR true (Lphys r))
                    else if r = wL - 1 - j then Sum.inr (.slRO (SL j) true)
                    else if r = wL - j then Sum.inr (.hDoneLO stn (SL (j - 1)))
                    else Sum.inr (.slLO (Lphys r)))
          (Sum.inl (.wWaitL false)) fR_next
        have h5c : φ z5c = φ z5b := by
          refine simGS_step hφ ⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ (by dsimp [wL] at hj_wL ⊢; omega)
            (Sum.inr (.slRO (SL j) true)) (Sum.inr (.hDoneLO stn (SL (j - 1)))) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2 : (⟨(⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L).val + 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h2, h1]; simp [z5b, patchZone_L _ _ _ _ (by omega : wL - 1 - j < wpos.val - pL.val - 1),
              patchZone_L _ _ _ _ (by omega : wL - j < wpos.val - pL.val - 1),
              show ¬ (wL - j < wL - 1 - j) by omega, show wL - j ≠ wL - 1 - j by omega,
              simDetFwd, simDetFwdBB, Option.map]
          · have h1 : (⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5c, patchZone_L _ _ _ _ (by omega : wL - 1 - j < wpos.val - pL.val - 1)]
          · have h2 : (⟨(⟨wpos.val - j - 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L).val + 1, by dsimp [wL] at hj_wL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h2]; simp [z5c, patchZone_L _ _ _ _ (by omega : wL - j < wpos.val - pL.val - 1),
              show ¬ (wL - j < wL - 1 - j) by omega, show wL - j ≠ wL - 1 - j by omega]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - j - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val - j := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [z5c, z5b]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
            simp [show k.val - (pL.val + 1) ≠ wL - 1 - j by dsimp [wL]; omega,
              show k.val - (pL.val + 1) ≠ wL - j by dsimp [wL]; omega]
        let z5d := patchZone zStar pL wpos pR
          (fun r => if r < wL - 1 - j then Sum.inr (.llR true (Lphys r))
                    else if r = wL - 1 - j then Sum.inr (.slRO (SL j) true)
                    else if r = wL - 1 then Sum.inr (.hDoneLO stn (SL 0))
                    else Sum.inr (.slRO (Lphys r) false))
          (Sum.inl (.wWaitL false)) fR_next
        have h5d : φ z5d = φ z5c := by
          refine simGS_sweepRight_to hφ (wpos.val - j) (j - 1) (by omega)
            (fun t => Sum.inr (.hDoneLO stn (SL (j - 1 - t))))
            (fun t => Sum.inr (.slRO (SL (j - 1 - t)) false))
            (fun t => Sum.inr (.slLO (SL (j - 2 - t)))) ?_ ?_ ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - j, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5c, patchZone_L _ _ _ _ (by omega : wL - j < wpos.val - pL.val - 1),
              show ¬ (wL - j < wL - 1 - j) by omega, show wL - j ≠ wL - 1 - j by omega]
          · intro t ht
            have h1 : (⟨wpos.val - j + 1 + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j + 1 + t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5c, patchZone_L _ _ _ _ (by omega : wL - j + 1 + t < wpos.val - pL.val - 1),
              show ¬ (wL - j + 1 + t < wL - 1 - j) by omega, show wL - j + 1 + t ≠ wL - 1 - j by omega,
              show wL - j + 1 + t ≠ wL - j by omega, SL, show wL - 1 - (j - 2 - t) = wL - j + 1 + t by omega]
          · intro t ht; simp [simDetFwd, simDetFwdBB, Option.map, show j - 2 - t = j - 1 - (t + 1) by omega]
          · have h1 : (⟨wpos.val - j + (j - 1), by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5d, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              show ¬ (wL - 1 < wL - 1 - j) by omega, show wL - 1 ≠ wL - 1 - j by omega]
          · intro t ht
            have h1 : (⟨wpos.val - j + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - j + t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [z5d, patchZone_L _ _ _ _ (by omega : wL - j + t < wpos.val - pL.val - 1),
              show ¬ (wL - j + t < wL - 1 - j) by omega, show wL - j + t ≠ wL - 1 - j by omega,
              show wL - j + t ≠ wL - 1 by omega, SL, show wL - 1 - (j - 1 - t) = wL - j + t by omega]
          · intro k hk
            dsimp only [z5d, z5c]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
            have : k.val - (pL.val + 1) ≤ wL - 1 - j := by dsimp [wL] at hk ⊢; omega
            by_cases hlt : k.val - (pL.val + 1) < wL - 1 - j
            · simp [hlt]
            · simp [show k.val - (pL.val + 1) = wL - 1 - j by omega]
        have h5e : φ (ioSt (j + 1)) = φ z5d := by
          refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
            (Sum.inr (.slRO (SL 0) false)) (Sum.inl (.wGo false stn)) ?_ ?_ ?_ ?_
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2, h1]; simp [z5d, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              patchZone_W, show ¬ (wL - 1 < wL - 1 - j) by omega, show wL - 1 ≠ wL - 1 - j by omega,
              simDetFwd, simDetFwdBW, Option.map]
          · have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1]; simp [ioSt, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              show ¬ (wL - 1 < wL - (j + 1)) by omega, show wL - 1 ≠ wL - (j + 1) by omega, SL]
          · have h2 : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2]; simp [ioSt, patchZone_W, stn]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [ioSt, z5d, fR_next]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
            have hsub : wL - (j + 1) = wL - 1 - j := by omega
            rw [hsub]
            by_cases hlt : k.val - (pL.val + 1) < wL - 1 - j
            · simp [hlt]
            · by_cases heq : k.val - (pL.val + 1) = wL - 1 - j
              · simp [heq, SL]
              · simp [hlt, heq, show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
        refine ⟨by rw [h5e, h5d, h5c, h5b, h5a, h4d, h4c, h4b, h4a, h3c, h3b, h3a, h2b, h2a, h1b, h1a, hφj], fun j' hj' hst' => ?_⟩
        by_cases heq : j' = j
        · subst heq; rw [show st = false from hst'] at hst_al; simpa using hst_al
        · exact hokj j' (by omega) hst'
  obtain ⟨hφm, hokm⟩ := hloop m le_rfl
  obtain ⟨hEqW, hstm⟩ := forward_sim_io_end hφ zStar hzStar pL wpos pR hpL hpR hzL hzR Lphys Rphys hφm
  exact ⟨hEqW, ⟨hstm, fun j hj hst => hokm j (by dsimp [m]; omega) hst⟩⟩

/-- **OI (`τ = true`) Equal-Width Lock & `PairStackOk`**:
    starting from `zGo0` for `τ = true`, walking Phase 2 proves `wL = wR` and `PairStackOk wL SL SR`! -/
lemma forward_sim_oi_verify {M : WallLift} {L : ℕ} {mask : Fin L → Bool}
    {φ : (Fin L → SimSym M) → ℂ} (hφ : (simLift M).IsGroundState L mask φ)
    (zStar : Fin L → SimSym M) (hzStar : φ zStar ≠ 0)
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hzL : zStar pL = Sum.inl (.rest false)) (hzR : zStar pR = Sum.inl (.rest false))
    (Lphys Rphys : ℕ → M.Sym)
    (hGo0 : φ (patchZone zStar pL wpos pR
      (fun r => Sum.inr (.llR false (Lphys r))) (Sum.inl (.wGo0 true))
      (fun r => Sum.inr (.lrL true (Rphys r)))) = φ zStar) :
    let wL := wpos.val - pL.val - 1
    let wR := pR.val - wpos.val - 1
    let SL : ℕ → M.Sym := fun j => Lphys j
    let SR : ℕ → M.Sym := fun j => Rphys (wR - 1 - j)
    wL = wR ∧ PairStackOk wL SL SR := by
  intro wL wR SL SR
  have hwpos_lt := wpos.isLt
  have hpR_lt := pR.isLt
  have hwL : 1 ≤ wL := by dsimp [wL]; omega
  have hwR : 1 ≤ wR := by dsimp [wR]; omega
  let m := min wL wR
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  -- Loop state after `j` slots (`0 ≤ j ≤ m`):
  let oiSt (j : ℕ) : Fin L → SimSym M :=
    patchZone zStar pL wpos pR
      (fun r => if r < j then Sum.inr (.slRE (Lphys r)) else Sum.inr (.llR false (Lphys r)))
      (if j = 0 then Sum.inl (.wGo0 true) else Sum.inl (.wGo true (stAtFn SL SR j)))
      (fun r => if r < wR - j then Sum.inr (.lrL true (Rphys r))
                else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r))))
  have hoi0 : φ (oiSt 0) = φ zStar := by
    have heq : oiSt 0 = patchZone zStar pL wpos pR
        (fun r => Sum.inr (.llR false (Lphys r))) (Sum.inl (.wGo0 true))
        (fun r => Sum.inr (.lrL true (Rphys r))) := by
      funext k; dsimp only [oiSt]
      refine patchZone_eq_of zStar (fun _ _ => by simp) (fun _ => by simp) (fun hR1 hR2 => ?_)
      have : k.val - (wpos.val + 1) < wR := by dsimp [wR]; omega
      simp [this]
    rw [heq]; exact hGo0
  -- Reusable left-fetch helper: from `oiSt j` (`j < wL`), walks `hPick → hAtLE → hToRLE → wToR true st (SL j)`!
  have hfetchL : ∀ j (hjL : j < wL) (fR : ℕ → SimSym M),
      let zIn := patchZone zStar pL wpos pR
        (fun r => if r < j then Sum.inr (.slRE (Lphys r)) else Sum.inr (.llR false (Lphys r)))
        (if j = 0 then Sum.inl (.wGo0 true) else Sum.inl (.wGo true (stAtFn SL SR j))) fR
      let zOut := patchZone zStar pL wpos pR
        (fun r => if r < j then Sum.inr (.slRE (Lphys r))
                  else if r = j then Sum.inr (.slWait false)
                  else Sum.inr (.llR false (Lphys r)))
        (Sum.inl (.wToR true (stAtFn SL SR j) (SL j))) fR
      φ zOut = φ zIn := by
    intro j hjL fR zIn zOut
    let st := stAtFn SL SR j
    let hPickSym (u : M.Sym) : SimSym M := if j = 0 then Sum.inr (.hPickL0E u) else Sum.inr (.hPickLE st u)
    let z1 := patchZone zStar pL wpos pR
      (fun r => if r < j then Sum.inr (.slRE (Lphys r))
                else if r = wL - 1 then hPickSym (Lphys (wL - 1))
                else Sum.inr (.llR false (Lphys r)))
      (Sum.inl (.wWaitL true)) fR
    have h1 : φ z1 = φ zIn := by
      refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega) (hPickSym (Lphys (wL - 1))) (Sum.inl (.wWaitL true)) ?_ ?_ ?_ ?_
      · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
        rw [h2', h1']; simp only [zIn, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
          patchZone_W, show ¬ (wL - 1 < j) by omega, ↓reduceIte]
        by_cases hj0 : j = 0 <;> simp [hj0, hPickSym, st, simDetFwd, simDetFwdBW, Option.map]
      · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1']; simp [z1, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), show ¬ (wL - 1 < j) by omega]
      · have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
        rw [h2']; exact patchZone_W _ _ _ _
      · intro k hk1 hk2
        have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
        have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
        dsimp only [z1, zIn]
        refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
        simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
    let z2 := patchZone zStar pL wpos pR
      (fun r => if r < j then Sum.inr (.slRE (Lphys r))
                else if r = j then hPickSym (SL j)
                else Sum.inr (.llL false (Lphys r)))
      (Sum.inl (.wWaitL true)) fR
    have h2 : φ z2 = φ z1 := by
      refine simGS_sweepLeft_to hφ (wpos.val - 1) (wL - 1 - j) (by dsimp [wL]; omega) (by omega)
        (fun t => hPickSym (Lphys (wL - 1 - t)))
        (fun t => Sum.inr (.llR false (Lphys (wL - 2 - t))))
        (fun t => Sum.inr (.llL false (Lphys (wL - 1 - t)))) ?_ ?_ ?_ ?_ ?_ ?_
      · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1']; simp [z1, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), show ¬ (wL - 1 < j) by omega]
      · intro t ht
        have h1' : (⟨wpos.val - 1 - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 2 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1']; simp [z1, patchZone_L _ _ _ _ (by omega : wL - 2 - t < wpos.val - pL.val - 1),
          show ¬ (wL - 2 - t < j) by omega, show wL - 2 - t ≠ wL - 1 by omega]
      · intro t ht; by_cases hj0 : j = 0 <;> simp [hj0, hPickSym, simDetFwd, simDetFwdBB, Option.map, show wL - 2 - t = wL - 1 - (t + 1) by omega]
      · have h1' : (⟨wpos.val - 1 - (wL - 1 - j), by omega⟩ : Fin L) = ⟨pL.val + 1 + j, by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1']; simp [z2, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1), SL, show wL - 1 - (wL - 1 - j) = j by omega]
      · intro t ht
        have h1' : (⟨wpos.val - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1']; simp [z2, patchZone_L _ _ _ _ (by omega : wL - 1 - t < wpos.val - pL.val - 1),
          show ¬ (wL - 1 - t < j) by omega, show wL - 1 - t ≠ j by omega]
      · intro k hk
        dsimp only [z2, z1]
        refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
        have : k.val - (pL.val + 1) < j := by dsimp [wL] at hk; omega
        simp [this]
    let z3 := patchZone zStar pL wpos pR
      (fun r => if r < j then Sum.inr (.slRE (Lphys r))
                else if r = j then Sum.inr (.hAtLE st (SL j))
                else Sum.inr (.llL false (Lphys r)))
      (Sum.inl (.wWaitL true)) fR
    have h3 : φ z3 = φ z2 := by
      refine simGS_step hφ ⟨pL.val + j, by dsimp [wL] at hjL ⊢; omega⟩ (by dsimp [wL] at hjL ⊢; omega)
        (if j = 0 then Sum.inl (.rest false) else Sum.inr (.slRE (Lphys (j - 1)))) (Sum.inr (.hAtLE st (SL j))) ?_ ?_ ?_ ?_
      · have h2' : (⟨(⟨pL.val + j, by dsimp [wL] at hjL ⊢; omega⟩ : Fin L).val + 1, by dsimp [wL] at hjL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h2']; simp only [z2, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1), lt_irrefl, ↓reduceIte]
        by_cases hj0 : j = 0
        · subst hj0
          have h1' : (⟨pL.val + 0, by omega⟩ : Fin L) = pL := Fin.ext rfl
          rw [h1', patchZone_pL _ (by omega), hzL]
          simp [hPickSym, st, stAtFn, simDetFwd, simDetFwdWB, Option.map]
        · have h1' : (⟨pL.val + j, by dsimp [wL] at hjL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (j - 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1', patchZone_L _ _ _ _ (by omega : j - 1 < wpos.val - pL.val - 1)]
          simp [hj0, show j - 1 < j by omega, hPickSym, simDetFwd, simDetFwdBB, Option.map]
      · by_cases hj0 : j = 0
        · subst hj0; have h1' : (⟨pL.val + 0, by omega⟩ : Fin L) = pL := Fin.ext rfl
          dsimp only [z3]; rw [h1', patchZone_pL _ (by omega), hzL]; simp
        · have h1' : (⟨pL.val + j, by dsimp [wL] at hjL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (j - 1), by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp only [z3]; rw [h1', patchZone_L _ _ _ _ (by omega : j - 1 < wpos.val - pL.val - 1)]; simp [hj0, show j - 1 < j by omega]
      · have h2' : (⟨(⟨pL.val + j, by dsimp [wL] at hjL ⊢; omega⟩ : Fin L).val + 1, by dsimp [wL] at hjL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h2']; simp [z3, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1)]
      · intro k hk1 hk2
        have hkv2 : k.val ≠ pL.val + 1 + j := fun e => hk2 (Fin.ext (by dsimp; omega))
        dsimp only [z3, z2]
        refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
        simp [show k.val - (pL.val + 1) ≠ j by omega]
    by_cases hlast : j + 1 = wL
    · -- `j = wL - 1`: single step `OI_grab_last`!
      have h4 : φ zOut = φ z3 := by
        refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
          (Sum.inr (.slWait false)) (Sum.inl (.wToR true st (SL j))) ?_ ?_ ?_ ?_
        · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + j, by omega⟩ := Fin.ext (by dsimp [wL] at hlast ⊢; omega)
          have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
          rw [h2', h1']; simp [z3, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1), patchZone_W,
            simDetFwd, simDetFwdBW, Option.map]
        · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + j, by omega⟩ := Fin.ext (by dsimp [wL] at hlast ⊢; omega)
          rw [h1']; simp [zOut, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1)]
        · have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
          rw [h2']; exact patchZone_W _ _ _ _
        · intro k hk1 hk2
          have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
          have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
          dsimp only [zOut, z3]
          refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
          have : k.val - (pL.val + 1) < j := by dsimp [wL] at hlast ⊢; omega
          simp [this]
      rw [h4, h3, h2, h1]
    · -- `j + 1 < wL`: `OI_grab` + `sweepRight` (`OI_toR_L`, `wL - 2 - j` steps) + `OI_toR_W`!
      let z4a := patchZone zStar pL wpos pR
        (fun r => if r < j then Sum.inr (.slRE (Lphys r))
                  else if r = j then Sum.inr (.slWait false)
                  else if r = j + 1 then Sum.inr (.hToRLE st (Lphys (j + 1)) (SL j))
                  else Sum.inr (.llL false (Lphys r)))
        (Sum.inl (.wWaitL true)) fR
      have h4a : φ z4a = φ z3 := by
        refine simGS_step hφ ⟨pL.val + 1 + j, by omega⟩ (by dsimp [wL] at hlast ⊢; omega)
          (Sum.inr (.slWait false)) (Sum.inr (.hToRLE st (Lphys (j + 1)) (SL j))) ?_ ?_ ?_ ?_
        · have h2' : (⟨(⟨pL.val + 1 + j, by omega⟩ : Fin L).val + 1, by dsimp [wL] at hlast ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h2']; simp [z3, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1),
            patchZone_L _ _ _ _ (by omega : j + 1 < wpos.val - pL.val - 1),
            show ¬ (j + 1 < j) by omega, simDetFwd, simDetFwdBB, Option.map]
        · simp [z4a, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1)]
        · have h2' : (⟨(⟨pL.val + 1 + j, by omega⟩ : Fin L).val + 1, by dsimp [wL] at hlast ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h2']; simp [z4a, patchZone_L _ _ _ _ (by omega : j + 1 < wpos.val - pL.val - 1),
            show ¬ (j + 1 < j) by omega]
        · intro k hk1 hk2
          have hkv1 : k.val ≠ pL.val + 1 + j := fun e => hk1 (Fin.ext e)
          have hkv2 : k.val ≠ pL.val + 1 + (j + 1) := fun e => hk2 (Fin.ext (by dsimp; omega))
          dsimp only [z4a, z3]
          refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
          simp [show k.val - (pL.val + 1) ≠ j by omega, show k.val - (pL.val + 1) ≠ j + 1 by omega]
      let z4b := patchZone zStar pL wpos pR
        (fun r => if r < j then Sum.inr (.slRE (Lphys r))
                  else if r = j then Sum.inr (.slWait false)
                  else if r = wL - 1 then Sum.inr (.hToRLE st (Lphys (wL - 1)) (SL j))
                  else Sum.inr (.llR false (Lphys r)))
        (Sum.inl (.wWaitL true)) fR
      have h4b : φ z4b = φ z4a := by
        refine simGS_sweepRight_to hφ (pL.val + 1 + (j + 1)) (wL - 2 - j) (by dsimp [wL]; omega)
          (fun t => Sum.inr (.hToRLE st (Lphys (j + 1 + t)) (SL j)))
          (fun t => Sum.inr (.llR false (Lphys (j + 1 + t))))
          (fun t => Sum.inr (.llL false (Lphys (j + 2 + t)))) ?_ ?_ ?_ ?_ ?_ ?_
        · simp [z4a, patchZone_L _ _ _ _ (by omega : j + 1 < wpos.val - pL.val - 1),
            show ¬ (j + 1 < j) by omega]
        · intro t ht
          have h1' : (⟨pL.val + 1 + (j + 1) + 1 + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (j + 2 + t), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1']; simp [z4a, patchZone_L _ _ _ _ (by omega : j + 2 + t < wpos.val - pL.val - 1),
            show ¬ (j + 2 + t < j) by omega, show j + 2 + t ≠ j by omega, show j + 2 + t ≠ j + 1 by omega]
        · intro t _; simp [simDetFwd, simDetFwdBB, Option.map, show j + 2 + t = j + 1 + (t + 1) by omega]
        · have h1' : (⟨pL.val + 1 + (j + 1) + (wL - 2 - j), by dsimp [wL]; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1']; simp [z4b, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
            show ¬ (wL - 1 < j) by omega, show wL - 1 ≠ j by omega, show j + 1 + (wL - 2 - j) = wL - 1 by omega]
        · intro t ht
          have h1' : (⟨pL.val + 1 + (j + 1) + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (j + 1 + t), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1']; simp [z4b, patchZone_L _ _ _ _ (by omega : j + 1 + t < wpos.val - pL.val - 1),
            show ¬ (j + 1 + t < j) by omega, show j + 1 + t ≠ j by omega, show j + 1 + t ≠ wL - 1 by omega]
        · intro k hk
          dsimp only [z4b, z4a]
          refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
          have : k.val - (pL.val + 1) ≤ j := by dsimp [wL] at hk; omega
          by_cases hlt : k.val - (pL.val + 1) < j
          · simp [hlt]
          · simp [show k.val - (pL.val + 1) = j by omega]
      have h4c : φ zOut = φ z4b := by
        refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
          (Sum.inr (.llR false (Lphys (wL - 1)))) (Sum.inl (.wToR true st (SL j))) ?_ ?_ ?_ ?_
        · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
          have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
          rw [h2', h1']; simp [z4b, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), patchZone_W,
            show ¬ (wL - 1 < j) by omega, show wL - 1 ≠ j by omega, simDetFwd, simDetFwdBW, Option.map]
        · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
          rw [h1']; simp [zOut, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
            show ¬ (wL - 1 < j) by omega, show wL - 1 ≠ j by omega]
        · have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
          rw [h2']; exact patchZone_W _ _ _ _
        · intro k hk1 hk2
          have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
          have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
          dsimp only [zOut, z4b]
          refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
          simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
      rw [h4c, h4b, h4a, h3, h2, h1]
  -- Inductive loop across `j = 0 .. m`: proves `φ (oiSt j) = φ zStar`, `M.allowed`, and `j = wL → stAtFn SL SR wL = true`!
  have hloop : ∀ j ≤ m, φ (oiSt j) = φ zStar ∧
      (∀ j' < j, stAtFn SL SR j' = false → M.allowed (SL j') (SR j') = true) ∧
      (j = wL → stAtFn SL SR wL = true) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨hoi0, fun _ h => by omega, fun h => by omega⟩
    | succ j ih =>
      intro hj_le
      obtain ⟨hφj, hokj, _⟩ := ih (by omega)
      have hj_wL : j < wL := by dsimp [m] at hj_le; omega
      have hj_wR : j < wR := by dsimp [m] at hj_le; omega
      have hne_j : φ (oiSt j) ≠ 0 := by rw [hφj]; exact hzStar
      let st := stAtFn SL SR j
      let stn := stAtFn SL SR (j + 1)
      have hstn : stn = (st || (SL j).isLeft || (SR j).isLeft) := by simp [stn, st, stAtFn, Bool.or_assoc]
      let fL_w : ℕ → SimSym M := fun r =>
        if r < j then Sum.inr (.slRE (Lphys r))
        else if r = j then Sum.inr (.slWait false)
        else Sum.inr (.llR false (Lphys r))
      let fR_init : ℕ → SimSym M := fun r =>
        if r < wR - j then Sum.inr (.lrL true (Rphys r))
        else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r)))
      -- 1. Fetch left slot `j` to `wToR true st (SL j)`!
      let zA := patchZone zStar pL wpos pR fL_w (Sum.inl (.wToR true st (SL j))) fR_init
      have hA : φ zA = φ (oiSt j) := hfetchL j hj_wL fR_init
      -- 2. `OI_enterR` + `sweepRight` (`OI_toR_R`, `wR - 1 - j` steps) -> `hToRRO st (SR j) (SL j)` at `wpos + (wR - j)`!
      let zB1 := patchZone zStar pL wpos pR fL_w (Sum.inl (.wWaitR true))
        (fun r => if r = 0 then Sum.inr (.hToRRO st (Rphys 0) (SL j)) else fR_init r)
      have hB1 : φ zB1 = φ zA := by
        refine simGS_step hφ wpos (by omega) (Sum.inl (.wWaitR true)) (Sum.inr (.hToRRO st (Rphys 0) (SL j))) ?_ ?_ ?_ ?_
        · have h2' : zA ⟨wpos.val + 1, by omega⟩ = Sum.inr (.lrL true (Rphys 0)) := by
            simpa [zA, fR_init, show 0 < wR - j by omega] using
              patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_w (Sum.inl (.wToR true st (SL j))) fR_init (r := 0) (by omega)
          rw [h2']; dsimp only [zA]; rw [patchZone_W]; simp [simDetFwd, simDetFwdWB, Option.map]
        · exact patchZone_W _ _ _ _
        · simpa [zB1] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_w (Sum.inl (.wWaitR true))
            (fun r => if r = 0 then Sum.inr (.hToRRO st (Rphys 0) (SL j)) else fR_init r) (r := 0) (by omega)
        · intro k hk1 hk2
          have hkv2 : k.val ≠ wpos.val + 1 := fun e => hk2 (Fin.ext e)
          dsimp only [zB1, zA]
          refine patchZone_eq_of zStar (fun _ _ => rfl) (fun hW => absurd hW hk1) (fun hR1 hR2 => ?_)
          simp [show k.val - (wpos.val + 1) ≠ 0 by omega]
      let zB2 := patchZone zStar pL wpos pR fL_w (Sum.inl (.wWaitR true))
        (fun r => if r < wR - 1 - j then Sum.inr (.lrR true (Rphys r))
                  else if r = wR - 1 - j then Sum.inr (.hToRRO st (SR j) (SL j))
                  else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r))))
      have hB2 : φ zB2 = φ zB1 := by
        refine simGS_sweepRight_to hφ (wpos.val + 1) (wR - 1 - j) (by dsimp [wR]; omega)
          (fun t => Sum.inr (.hToRRO st (Rphys t) (SL j)))
          (fun t => Sum.inr (.lrR true (Rphys t)))
          (fun t => Sum.inr (.lrL true (Rphys (t + 1)))) ?_ ?_ ?_ ?_ ?_ ?_
        · simpa [zB1] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_w (Sum.inl (.wWaitR true))
            (fun r => if r = 0 then Sum.inr (.hToRRO st (Rphys 0) (SL j)) else fR_init r) (r := 0) (by omega)
        · intro t ht
          have h1' : (⟨wpos.val + 1 + 1 + t, by omega⟩ : Fin L) = ⟨wpos.val + 1 + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1']; simp [zB1, fR_init, patchZone_R _ _ _ _ (by omega : t + 1 < pR.val - wpos.val - 1), show t + 1 < wR - j by omega]
        · intro t _; simp [simDetFwd, simDetFwdBB, Option.map]
        · simp [zB2, patchZone_R _ _ _ _ (by omega : wR - 1 - j < pR.val - wpos.val - 1), SR]
        · intro t ht; simp [zB2, patchZone_R _ _ _ _ (by omega : t < pR.val - wpos.val - 1), ht]
        · intro k hk; dsimp only [zB2, zB1, fR_init]
          refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => ?_)
          have : wR - j ≤ k.val - (wpos.val + 1) := by omega
          simp [show ¬ (k.val - (wpos.val + 1) < wR - 1 - j) by omega,
            show k.val - (wpos.val + 1) ≠ wR - 1 - j by omega,
            show k.val - (wpos.val + 1) ≠ 0 by omega, show ¬ (k.val - (wpos.val + 1) < wR - j) by omega]
      -- ALLOWED CHECK at `(wpos + wR - j, wpos + wR - j + 1)` -> `st || M.allowed (SL j) (SR j) = true`!
      have hst_al : (st || M.allowed (SL j) (SR j)) = true := by
        have hadj := simGS_allowed hφ (by rw [hB2, hB1, hA]; exact hne_j)
          ⟨wpos.val + 1 + (wR - 1 - j), by dsimp [wR]; omega⟩ (by dsimp [wR]; omega)
        dsimp only [zB2] at hadj; rw [patchZone_R _ _ _ _ (by omega : wR - 1 - j < pR.val - wpos.val - 1)] at hadj
        simp only [lt_irrefl, ↓reduceIte] at hadj
        by_cases hj0 : j = 0
        · subst hj0
          have h2' : (⟨(⟨wpos.val + 1 + (wR - 1 - 0), by dsimp [wR]; omega⟩ : Fin L).val + 1, by dsimp [wR]; omega⟩ : Fin L) = pR :=
            Fin.ext (by dsimp [wR]; omega)
          rw [h2', patchZone_pR _ (by omega), hzR] at hadj
          simpa [st, stAtFn, simAllowed] using hadj
        · have h2' : (⟨(⟨wpos.val + 1 + (wR - 1 - j), by dsimp [wR]; omega⟩ : Fin L).val + 1, by dsimp [wR]; omega⟩ : Fin L) = ⟨wpos.val + 1 + (wR - j), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h2', patchZone_R _ _ _ _ (by omega : wR - j < pR.val - wpos.val - 1)] at hadj
          simp only [show ¬ (wR - j < wR - 1 - j) by omega, show wR - j ≠ wR - 1 - j by omega, ↓reduceIte] at hadj
          simpa [simAllowed] using hadj
      -- 3. `OI_pair0`/`OI_pair` -> `hPair true st (SL j) (SR j)` at `wpos + 1 + (wR - 1 - j)`!
      let zC1 := patchZone zStar pL wpos pR fL_w (Sum.inl (.wWaitR true))
        (fun r => if r < wR - 1 - j then Sum.inr (.lrR true (Rphys r))
                  else if r = wR - 1 - j then Sum.inr (.hPair true st (SL j) (SR j))
                  else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r))))
      have hC1 : φ zC1 = φ zB2 := by
        refine simGS_step hφ ⟨wpos.val + 1 + (wR - 1 - j), by dsimp [wR]; omega⟩ (by dsimp [wR]; omega)
          (Sum.inr (.hPair true st (SL j) (SR j)))
          (if j = 0 then Sum.inl (.rest false) else Sum.inr (.srLO (Rphys (wR - j)) (stAtFn SL SR (j - 1)))) ?_ ?_ ?_ ?_
        · dsimp only [zB2]; rw [patchZone_R _ _ _ _ (by omega : wR - 1 - j < pR.val - wpos.val - 1)]; simp only [lt_irrefl, ↓reduceIte]
          by_cases hj0 : j = 0
          · subst hj0
            have h2' : (⟨(⟨wpos.val + 1 + (wR - 1 - 0), by dsimp [wR]; omega⟩ : Fin L).val + 1, by dsimp [wR]; omega⟩ : Fin L) = pR :=
              Fin.ext (by dsimp [wR]; omega)
            rw [h2', patchZone_pR _ (by omega), hzR]
            simp only [st, stAtFn, Bool.false_or] at hst_al ⊢
            simp [simDetFwd, simDetFwdBW, Option.map, hst_al]
          · have h2' : (⟨(⟨wpos.val + 1 + (wR - 1 - j), by dsimp [wR]; omega⟩ : Fin L).val + 1, by dsimp [wR]; omega⟩ : Fin L) = ⟨wpos.val + 1 + (wR - j), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [h2', patchZone_R _ _ _ _ (by omega : wR - j < pR.val - wpos.val - 1)]
            simp [hj0, show ¬ (wR - j < wR - 1 - j) by omega, show wR - j ≠ wR - 1 - j by omega,
              show wR - 1 - (wR - j) = j - 1 by omega, simDetFwd, simDetFwdBB, Option.map, hst_al]
        · simp [zC1, patchZone_R _ _ _ _ (by omega : wR - 1 - j < pR.val - wpos.val - 1)]
        · by_cases hj0 : j = 0
          · subst hj0
            have h2' : (⟨(⟨wpos.val + 1 + (wR - 1 - 0), by dsimp [wR]; omega⟩ : Fin L).val + 1, by dsimp [wR]; omega⟩ : Fin L) = pR :=
              Fin.ext (by dsimp [wR]; omega)
            dsimp only [zC1]; rw [h2', patchZone_pR _ (by omega), hzR]; simp
          · have h2' : (⟨(⟨wpos.val + 1 + (wR - 1 - j), by dsimp [wR]; omega⟩ : Fin L).val + 1, by dsimp [wR]; omega⟩ : Fin L) = ⟨wpos.val + 1 + (wR - j), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            dsimp only [zC1]; rw [h2', patchZone_R _ _ _ _ (by omega : wR - j < pR.val - wpos.val - 1)]
            simp [hj0, show ¬ (wR - j < wR - 1 - j) by omega, show wR - j ≠ wR - 1 - j by omega,
              show wR - 1 - (wR - j) = j - 1 by omega]
        · intro k hk1 hk2
          have hkv1 : k.val ≠ wpos.val + 1 + (wR - 1 - j) := fun e => hk1 (Fin.ext e)
          dsimp only [zC1, zB2]
          refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => ?_)
          simp [show k.val - (wpos.val + 1) ≠ wR - 1 - j by omega]
      -- 4. Advance & return to `wpos` (`wToL true stn (SL j)`, with right segment updated to `fR_next`)!
      let fR_next : ℕ → SimSym M := fun r =>
        if r < wR - (j + 1) then Sum.inr (.lrL true (Rphys r))
        else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r)))
      let zD := patchZone zStar pL wpos pR fL_w (Sum.inl (.wToL true stn (SL j))) fR_next
      have hD : φ zD = φ zC1 := by
        by_cases hlastR : j + 1 = wR
        · -- `j = wR - 1`: `OI_adv_last` at `(wpos, wpos + 1)` forces `stn = true`!
          have hstn_t : stn = true := by
            have hadj := simGS_allowed hφ (by rw [hC1, hB2, hB1, hA]; exact hne_j) wpos (by omega)
            have h2' : zC1 ⟨wpos.val + 1, by omega⟩ = Sum.inr (.hPair true st (SL j) (SR j)) := by
              simpa [zC1, show wR - 1 - j = 0 by omega] using
                patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_w (Sum.inl (.wWaitR true))
                  (fun r => if r < wR - 1 - j then Sum.inr (.lrR true (Rphys r))
                            else if r = wR - 1 - j then Sum.inr (.hPair true st (SL j) (SR j))
                            else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r)))) (r := 0) (by omega)
            rw [h2'] at hadj; dsimp only [zC1] at hadj; rw [patchZone_W] at hadj
            have hpv : (SimBody.hPair true st (SL j) (SR j)).pairValid M = true := by
              cases hst' : st <;> simp [SimBody.pairValid]
              rw [hst'] at hst_al; simpa using hst_al
            simp only [simAllowed, hpv, Bool.not_true, SimBody.par, SimWall.tau, simRPar,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hadj
            rw [hstn]; exact hadj
          refine simGS_step hφ wpos (by omega) (Sum.inl (.wToL true stn (SL j))) (Sum.inr (.srLO (SR j) st)) ?_ ?_ ?_ ?_
          · have h2' : zC1 ⟨wpos.val + 1, by omega⟩ = Sum.inr (.hPair true st (SL j) (SR j)) := by
              simpa [zC1, show wR - 1 - j = 0 by omega] using
                patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_w (Sum.inl (.wWaitR true))
                  (fun r => if r < wR - 1 - j then Sum.inr (.lrR true (Rphys r))
                            else if r = wR - 1 - j then Sum.inr (.hPair true st (SL j) (SR j))
                            else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r)))) (r := 0) (by omega)
            rw [h2']; dsimp only [zC1]; rw [patchZone_W]; rw [hstn_t]; rw [hstn] at hstn_t
            simp [simDetFwd, simDetFwdWB, Option.map, hst_al, hstn_t]
          · exact patchZone_W _ _ _ _
          · simpa [zD, fR_next, show wR - (j + 1) = 0 by omega, SR, show wR - 1 - 0 = wR - 1 by omega,
              show wR - 1 = j by omega, st] using
              patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_w (Sum.inl (.wToL true stn (SL j))) fR_next (r := 0) (by omega)
          · intro k hk1 hk2
            have hkv2 : k.val ≠ wpos.val + 1 := fun e => hk2 (Fin.ext e)
            dsimp only [zD, zC1, fR_next]
            refine patchZone_eq_of zStar (fun _ _ => rfl) (fun hW => absurd hW hk1) (fun hR1 hR2 => ?_)
            simp [show wR - (j + 1) = 0 by omega, show wR - 1 - j = 0 by omega, show k.val - (wpos.val + 1) ≠ 0 by omega]
        · -- `j + 1 < wR`: `OI_adv` + `sweepLeft` (`OI_retL_R`, `wR - 2 - j` steps) + `OI_retL_W`!
          let zC2 := patchZone zStar pL wpos pR fL_w (Sum.inl (.wWaitR true))
            (fun r => if r < wR - 2 - j then Sum.inr (.lrR true (Rphys r))
                      else if r = wR - 2 - j then Sum.inr (.hRetLRO stn (Rphys (wR - 2 - j)) (SL j))
                      else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r))))
          have hC2 : φ zC2 = φ zC1 := by
            refine simGS_step hφ ⟨wpos.val + 1 + (wR - 2 - j), by dsimp [wR]; omega⟩ (by dsimp [wR]; omega)
              (Sum.inr (.hRetLRO stn (Rphys (wR - 2 - j)) (SL j))) (Sum.inr (.srLO (SR j) st)) ?_ ?_ ?_ ?_
            · have h2' : (⟨(⟨wpos.val + 1 + (wR - 2 - j), by dsimp [wR]; omega⟩ : Fin L).val + 1, by dsimp [wR]; omega⟩ : Fin L) = ⟨wpos.val + 1 + (wR - 1 - j), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h2']; simp [zC1, patchZone_R _ _ _ _ (by omega : wR - 2 - j < pR.val - wpos.val - 1),
                patchZone_R _ _ _ _ (by omega : wR - 1 - j < pR.val - wpos.val - 1),
                show wR - 2 - j < wR - 1 - j by omega, simDetFwd, simDetFwdBB, Option.map, hst_al, hstn]
            · simp [zC2, patchZone_R _ _ _ _ (by omega : wR - 2 - j < pR.val - wpos.val - 1)]
            · have h2' : (⟨(⟨wpos.val + 1 + (wR - 2 - j), by dsimp [wR]; omega⟩ : Fin L).val + 1, by dsimp [wR]; omega⟩ : Fin L) = ⟨wpos.val + 1 + (wR - 1 - j), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h2']; simp [zC2, patchZone_R _ _ _ _ (by omega : wR - 1 - j < pR.val - wpos.val - 1),
                show ¬ (wR - 1 - j < wR - 2 - j) by omega, show wR - 1 - j ≠ wR - 2 - j by omega,
                SR, st, show wR - 1 - (wR - 1 - j) = j by omega]
            · intro k hk1 hk2
              have hkv1 : k.val ≠ wpos.val + 1 + (wR - 2 - j) := fun e => hk1 (Fin.ext e)
              have hkv2 : k.val ≠ wpos.val + 1 + (wR - 1 - j) := fun e => hk2 (Fin.ext (by dsimp; omega))
              dsimp only [zC2, zC1]
              refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => ?_)
              by_cases hlt : k.val - (wpos.val + 1) < wR - 2 - j
              · simp [hlt, show k.val - (wpos.val + 1) < wR - 1 - j by omega]
              · simp [hlt, show k.val - (wpos.val + 1) ≠ wR - 2 - j by omega,
                  show ¬ (k.val - (wpos.val + 1) < wR - 1 - j) by omega, show k.val - (wpos.val + 1) ≠ wR - 1 - j by omega]
          let zC3 := patchZone zStar pL wpos pR fL_w (Sum.inl (.wWaitR true))
            (fun r => if r = 0 then Sum.inr (.hRetLRO stn (Rphys 0) (SL j)) else fR_next r)
          have hC3 : φ zC3 = φ zC2 := by
            refine simGS_sweepLeft_to hφ (wpos.val + 1 + (wR - 2 - j)) (wR - 2 - j) (by omega) (by dsimp [wR]; omega)
              (fun t => Sum.inr (.hRetLRO stn (Rphys (wR - 2 - j - t)) (SL j)))
              (fun t => Sum.inr (.lrR true (Rphys (wR - 3 - j - t))))
              (fun t => Sum.inr (.lrL true (Rphys (wR - 2 - j - t)))) ?_ ?_ ?_ ?_ ?_ ?_
            · simp [zC2, patchZone_R _ _ _ _ (by omega : wR - 2 - j < pR.val - wpos.val - 1)]
            · intro t ht
              have h1' : (⟨wpos.val + 1 + (wR - 2 - j) - 1 - t, by omega⟩ : Fin L) = ⟨wpos.val + 1 + (wR - 3 - j - t), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1']; simp [zC2, patchZone_R _ _ _ _ (by omega : wR - 3 - j - t < pR.val - wpos.val - 1), show wR - 3 - j - t < wR - 2 - j by omega]
            · intro t ht; simp [simDetFwd, simDetFwdBB, Option.map, show wR - 3 - j - t = wR - 2 - j - (t + 1) by omega]
            · have h1' : (⟨wpos.val + 1 + (wR - 2 - j) - (wR - 2 - j), by omega⟩ : Fin L) = ⟨wpos.val + 1 + 0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1']; simp [zC3, patchZone_R _ _ _ _ (by omega : 0 < pR.val - wpos.val - 1)]
            · intro t ht
              have h1' : (⟨wpos.val + 1 + (wR - 2 - j) - t, by omega⟩ : Fin L) = ⟨wpos.val + 1 + (wR - 2 - j - t), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1']; simp [zC3, fR_next, patchZone_R _ _ _ _ (by omega : wR - 2 - j - t < pR.val - wpos.val - 1),
                show wR - 2 - j - t ≠ 0 by omega, show wR - 2 - j - t < wR - (j + 1) by omega]
            · intro k hk; dsimp only [zC3, zC2, fR_next]
              refine patchZone_eq_of zStar (fun _ _ => rfl) (fun _ => rfl) (fun hR1 hR2 => ?_)
              have : wR - (j + 1) ≤ k.val - (wpos.val + 1) := by omega
              simp [show k.val - (wpos.val + 1) ≠ 0 by omega, show ¬ (k.val - (wpos.val + 1) < wR - (j + 1)) by omega,
                show ¬ (k.val - (wpos.val + 1) < wR - 2 - j) by omega, show k.val - (wpos.val + 1) ≠ wR - 2 - j by omega]
          have hC4 : φ zD = φ zC3 := by
            refine simGS_step hφ wpos (by omega) (Sum.inl (.wToL true stn (SL j))) (Sum.inr (.lrL true (Rphys 0))) ?_ ?_ ?_ ?_
            · have h2' : zC3 ⟨wpos.val + 1, by omega⟩ = Sum.inr (.hRetLRO stn (Rphys 0) (SL j)) := by
                simpa [zC3] using patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_w (Sum.inl (.wWaitR true))
                  (fun r => if r = 0 then Sum.inr (.hRetLRO stn (Rphys 0) (SL j)) else fR_next r) (r := 0) (by omega)
              rw [h2']; dsimp only [zC3]; rw [patchZone_W]; simp [simDetFwd, simDetFwdWB, Option.map]
            · exact patchZone_W _ _ _ _
            · simpa [zD, fR_next, show 0 < wR - (j + 1) by omega] using
                patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR) fL_w (Sum.inl (.wToL true stn (SL j))) fR_next (r := 0) (by omega)
            · intro k hk1 hk2
              have hkv2 : k.val ≠ wpos.val + 1 := fun e => hk2 (Fin.ext e)
              dsimp only [zD, zC3]
              refine patchZone_eq_of zStar (fun _ _ => rfl) (fun hW => absurd hW hk1) (fun hR1 hR2 => ?_)
              simp [show k.val - (wpos.val + 1) ≠ 0 by omega]
          rw [hC4, hC3, hC2]
      -- 5. Write `SL j` back to `slRE (SL j)` and return to `oiSt (j + 1)`!
      by_cases hlastL : j + 1 = wL
      · -- `j = wL - 1`: `(slWait false, wToL true stn (SL j))` forces `stn = true`, then `OI_write_last`!
        have hstn_t : stn = true := by
          have hadj := simGS_allowed hφ (by rw [hD, hC1, hB2, hB1, hA]; exact hne_j) ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
          have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + j, by omega⟩ := Fin.ext (by dsimp [wL] at hlastL ⊢; omega)
          have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
          rw [h2', h1'] at hadj
          dsimp only [zD] at hadj; rw [patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1), patchZone_W] at hadj
          simpa [fL_w, simAllowed] using hadj
        have hE : φ (oiSt (j + 1)) = φ zD := by
          refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
            (Sum.inr (.slRE (SL j))) (Sum.inl (.wGo true true)) ?_ ?_ ?_ ?_
          · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + j, by omega⟩ := Fin.ext (by dsimp [wL] at hlastL ⊢; omega)
            have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2', h1']; simp [zD, fL_w, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1), patchZone_W,
              hstn_t, simDetFwd, simDetFwdBW, Option.map]
          · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + j, by omega⟩ := Fin.ext (by dsimp [wL] at hlastL ⊢; omega)
            rw [h1']; simp [oiSt, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1), SL]
          · have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2']; simp [oiSt, patchZone_W, show stAtFn SL SR (j + 1) = true from hstn_t]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [oiSt, zD, fL_w, fR_next]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
            have : k.val - (pL.val + 1) < j := by dsimp [wL] at hlastL ⊢; omega
            simp [this, show k.val - (pL.val + 1) < j + 1 by omega]
        refine ⟨by rw [hE, hD, hC1, hB2, hB1, hA, hφj], fun j' hj' hst' => ?_, fun _ => by rwa [← hlastL]⟩
        by_cases heq : j' = j
        · subst heq; rw [show st = false from hst'] at hst_al; simpa using hst_al
        · exact hokj j' (by omega) hst'
      · -- `j + 1 < wL`: `OI_retL_enter` + `sweepLeft` (`OI_retL_L`) + `OI_write` + `sweepRight` (`OI_doneL_step`) + `OI_doneL_W`!
        let zE1 := patchZone zStar pL wpos pR
          (fun r => if r = wL - 1 then Sum.inr (.hRetLLE stn (Lphys (wL - 1)) (SL j)) else fL_w r)
          (Sum.inl (.wWaitL true)) fR_next
        have hE1 : φ zE1 = φ zD := by
          refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
            (Sum.inr (.hRetLLE stn (Lphys (wL - 1)) (SL j))) (Sum.inl (.wWaitL true)) ?_ ?_ ?_ ?_
          · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2', h1']; simp [zD, fL_w, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), patchZone_W,
              show ¬ (wL - 1 < j) by omega, show wL - 1 ≠ j by omega, simDetFwd, simDetFwdBW, Option.map]
          · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1']; simp [zE1, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1)]
          · have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2']; exact patchZone_W _ _ _ _
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [zE1, zD]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
            simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
        let zE2 := patchZone zStar pL wpos pR
          (fun r => if r < j then Sum.inr (.slRE (Lphys r))
                    else if r = j then Sum.inr (.slWait false)
                    else if r = j + 1 then Sum.inr (.hRetLLE stn (Lphys (j + 1)) (SL j))
                    else Sum.inr (.llL false (Lphys r)))
          (Sum.inl (.wWaitL true)) fR_next
        have hE2 : φ zE2 = φ zE1 := by
          refine simGS_sweepLeft_to hφ (wpos.val - 1) (wL - 2 - j) (by dsimp [wL]; omega) (by omega)
            (fun t => Sum.inr (.hRetLLE stn (Lphys (wL - 1 - t)) (SL j)))
            (fun t => Sum.inr (.llR false (Lphys (wL - 2 - t))))
            (fun t => Sum.inr (.llL false (Lphys (wL - 1 - t)))) ?_ ?_ ?_ ?_ ?_ ?_
          · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1']; simp [zE1, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1)]
          · intro t ht
            have h1' : (⟨wpos.val - 1 - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 2 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1']; simp [zE1, fL_w, patchZone_L _ _ _ _ (by omega : wL - 2 - t < wpos.val - pL.val - 1),
              show wL - 2 - t ≠ wL - 1 by omega, show ¬ (wL - 2 - t < j) by omega, show wL - 2 - t ≠ j by omega]
          · intro t ht; simp [simDetFwd, simDetFwdBB, Option.map, show wL - 2 - t = wL - 1 - (t + 1) by omega]
          · have h1' : (⟨wpos.val - 1 - (wL - 2 - j), by omega⟩ : Fin L) = ⟨pL.val + 1 + (j + 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1']; simp [zE2, patchZone_L _ _ _ _ (by omega : j + 1 < wpos.val - pL.val - 1),
              show ¬ (j + 1 < j) by omega, show wL - 1 - (wL - 2 - j) = j + 1 by omega]
          · intro t ht
            have h1' : (⟨wpos.val - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1 - t), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1']; simp [zE2, patchZone_L _ _ _ _ (by omega : wL - 1 - t < wpos.val - pL.val - 1),
              show ¬ (wL - 1 - t < j) by omega, show wL - 1 - t ≠ j by omega, show wL - 1 - t ≠ j + 1 by omega]
          · intro k hk
            dsimp only [zE2, zE1, fL_w]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
            have : k.val - (pL.val + 1) ≤ j := by dsimp [wL] at hk; omega
            by_cases hlt : k.val - (pL.val + 1) < j
            · simp [hlt, show k.val - (pL.val + 1) ≠ wL - 1 by omega]
            · simp [show k.val - (pL.val + 1) = j by omega, show j ≠ wL - 1 by omega]
        let zE3 := patchZone zStar pL wpos pR
          (fun r => if r < j + 1 then Sum.inr (.slRE (Lphys r))
                    else if r = j + 1 then Sum.inr (.hDoneLE stn (Lphys (j + 1)))
                    else Sum.inr (.llL false (Lphys r)))
          (Sum.inl (.wWaitL true)) fR_next
        have hE3 : φ zE3 = φ zE2 := by
          refine simGS_step hφ ⟨pL.val + 1 + j, by omega⟩ (by dsimp [wL] at hlastL ⊢; omega)
            (Sum.inr (.slRE (SL j))) (Sum.inr (.hDoneLE stn (Lphys (j + 1)))) ?_ ?_ ?_ ?_
          · have h2' : (⟨(⟨pL.val + 1 + j, by omega⟩ : Fin L).val + 1, by dsimp [wL] at hlastL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h2']; simp [zE2, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1),
              patchZone_L _ _ _ _ (by omega : j + 1 < wpos.val - pL.val - 1),
              show ¬ (j + 1 < j) by omega, simDetFwd, simDetFwdBB, Option.map]
          · simp [zE3, patchZone_L _ _ _ _ (by omega : j < wpos.val - pL.val - 1), SL]
          · have h2' : (⟨(⟨pL.val + 1 + j, by omega⟩ : Fin L).val + 1, by dsimp [wL] at hlastL ⊢; omega⟩ : Fin L) = ⟨pL.val + 1 + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h2']; simp [zE3, patchZone_L _ _ _ _ (by omega : j + 1 < wpos.val - pL.val - 1)]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ pL.val + 1 + j := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ pL.val + 1 + (j + 1) := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [zE3, zE2]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
            by_cases hlt : k.val - (pL.val + 1) < j
            · simp [hlt, show k.val - (pL.val + 1) < j + 1 by omega]
            · simp [hlt, show k.val - (pL.val + 1) ≠ j by omega,
                show ¬ (k.val - (pL.val + 1) < j + 1) by omega, show k.val - (pL.val + 1) ≠ j + 1 by omega]
        let zE4 := patchZone zStar pL wpos pR
          (fun r => if r < j + 1 then Sum.inr (.slRE (Lphys r))
                    else if r = wL - 1 then Sum.inr (.hDoneLE stn (Lphys (wL - 1)))
                    else Sum.inr (.llR false (Lphys r)))
          (Sum.inl (.wWaitL true)) fR_next
        have hE4 : φ zE4 = φ zE3 := by
          refine simGS_sweepRight_to hφ (pL.val + 1 + (j + 1)) (wL - 2 - j) (by dsimp [wL]; omega)
            (fun t => Sum.inr (.hDoneLE stn (Lphys (j + 1 + t))))
            (fun t => Sum.inr (.llR false (Lphys (j + 1 + t))))
            (fun t => Sum.inr (.llL false (Lphys (j + 2 + t)))) ?_ ?_ ?_ ?_ ?_ ?_
          · simp [zE3, patchZone_L _ _ _ _ (by omega : j + 1 < wpos.val - pL.val - 1)]
          · intro t ht
            have h1' : (⟨pL.val + 1 + (j + 1) + 1 + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (j + 2 + t), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1']; simp [zE3, patchZone_L _ _ _ _ (by omega : j + 2 + t < wpos.val - pL.val - 1),
              show j < j + 2 + t by omega, show j + 2 + t ≠ j + 1 by omega]
          · intro t _; simp [simDetFwd, simDetFwdBB, Option.map, show j + 2 + t = j + 1 + (t + 1) by omega]
          · have h1' : (⟨pL.val + 1 + (j + 1) + (wL - 2 - j), by dsimp [wL]; omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1']; simp [zE4, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1),
              show j + 1 < wL by omega, show j + 1 + (wL - 2 - j) = wL - 1 by omega]
          · intro t ht
            have h1' : (⟨pL.val + 1 + (j + 1) + t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (j + 1 + t), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1']; simp [zE4, patchZone_L _ _ _ _ (by omega : j + 1 + t < wpos.val - pL.val - 1),
              show j < j + 1 + t by omega, show j + 1 + t ≠ wL - 1 by omega]
          · intro k hk; dsimp only [zE4, zE3]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
            have : k.val - (pL.val + 1) < j + 1 := by dsimp [wL] at hk; omega
            simp [this]
        have hE5 : φ (oiSt (j + 1)) = φ zE4 := by
          refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
            (Sum.inr (.llR false (Lphys (wL - 1)))) (Sum.inl (.wGo true stn)) ?_ ?_ ?_ ?_
          · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            have hzE4L : zE4 ⟨pL.val + 1 + (wL - 1), by omega⟩ = Sum.inr (.hDoneLE stn (Lphys (wL - 1))) := by
              dsimp only [zE4]; rw [patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1)]
              simp only [show ¬ (wL - 1 < j + 1) by omega, ↓reduceIte]
            rw [h2', h1', hzE4L]; dsimp only [zE4]; rw [patchZone_W]
            simp [simDetFwd, simDetFwdBW, Option.map]
          · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
            rw [h1']; simp [oiSt, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), show ¬ (wL - 1 < j + 1) by omega]
          · have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
            rw [h2']; simp [oiSt, patchZone_W, stn]
          · intro k hk1 hk2
            have hkv1 : k.val ≠ wpos.val - 1 := fun e => hk1 (Fin.ext e)
            have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
            dsimp only [oiSt, zE4, fR_next]
            refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
            simp [show k.val - (pL.val + 1) ≠ wL - 1 by dsimp [wL]; omega]
        refine ⟨by rw [hE5, hE4, hE3, hE2, hE1, hD, hC1, hB2, hB1, hA, hφj], fun j' hj' hst' => ?_, fun h => absurd h hlastL⟩
        by_cases heq : j' = j
        · subst heq; rw [show st = false from hst'] at hst_al; simpa using hst_al
        · exact hokj j' (by omega) hst'
  -- End-of-loop at `m = min wL wR ≥ 1`: kill `wL < wR` and `wR < wL`!
  obtain ⟨hφm, hokm, hst_wL⟩ := hloop m le_rfl
  have hne_m : φ (oiSt m) ≠ 0 := by rw [hφm]; exact hzStar
  by_cases hLR : wL < wR
  · -- Contradiction: `m = wL < wR` -> `OI_end_check` gives `(wEndR true, lrL true _)` -> FORBIDDEN!
    exfalso
    have hm_eq : m = wL := by dsimp [m]; omega
    have hstm : stAtFn SL SR m = true := by rw [hm_eq]; exact hst_wL hm_eq
    let zEnd := patchZone zStar pL wpos pR
      (fun r => Sum.inr (.slRE (Lphys r))) (Sum.inl (.wEndR true))
      (fun r => if r < wR - m then Sum.inr (.lrL true (Rphys r))
                else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r))))
    have hEnd : φ zEnd = φ (oiSt m) := by
      refine simGS_step hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
        (Sum.inr (.slRE (Lphys (wL - 1)))) (Sum.inl (.wEndR true)) ?_ ?_ ?_ ?_
      · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
        rw [h2', h1']; simp [oiSt, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1), patchZone_W,
          hm_eq, show wL - 1 < wL by omega, show wL ≠ 0 by omega, show stAtFn SL SR wL = true by rwa [← hm_eq],
          simDetFwd, simDetFwdBW, Option.map]
      · have h1' : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
        rw [h1']; simp [zEnd, patchZone_L _ _ _ _ (by omega : wL - 1 < wpos.val - pL.val - 1)]
      · have h2' : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
        rw [h2']; exact patchZone_W _ _ _ _
      · intro k hk1 hk2
        have hkv2 : k.val ≠ wpos.val := fun e => hk2 (Fin.ext (by dsimp; omega))
        dsimp only [zEnd, oiSt]
        refine patchZone_eq_of zStar (fun hL1 hL2 => ?_) (fun hW => absurd hW (fun e => hkv2 (congr_arg Fin.val e))) (fun _ _ => rfl)
        simp [hm_eq, show k.val - (pL.val + 1) < wL by dsimp [wL]; omega]
    have hadj := simGS_allowed hφ (by rw [hEnd]; exact hne_m) wpos (by omega)
    have h2' : zEnd ⟨wpos.val + 1, by omega⟩ = Sum.inr (.lrL true (Rphys 0)) := by
      simpa [zEnd, hm_eq, show 0 < wR - wL by omega] using
        patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR)
          (fun r => Sum.inr (.slRE (Lphys r))) (Sum.inl (.wEndR true))
          (fun r => if r < wR - m then Sum.inr (.lrL true (Rphys r))
                    else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r)))) (r := 0) (by omega)
    rw [h2'] at hadj; dsimp only [zEnd] at hadj; rw [patchZone_W] at hadj; simp [simAllowed] at hadj
  · by_cases hRL : wR < wL
    · -- Contradiction: `m = wR < wL` -> fetch `SL m` to `wToR true _ (SL m)` next to `srLO` -> FORBIDDEN!
      exfalso
      have hm_eq : m = wR := by dsimp [m]; omega
      let fR_all : ℕ → SimSym M := fun r =>
        if r < wR - m then Sum.inr (.lrL true (Rphys r))
        else Sum.inr (.srLO (Rphys r) (stAtFn SL SR (wR - 1 - r)))
      let zBad := patchZone zStar pL wpos pR
        (fun r => if r < m then Sum.inr (.slRE (Lphys r))
                  else if r = m then Sum.inr (.slWait false)
                  else Sum.inr (.llR false (Lphys r)))
        (Sum.inl (.wToR true (stAtFn SL SR m) (SL m))) fR_all
      have hBad : φ zBad = φ (oiSt m) := hfetchL m (by omega) fR_all
      have hadj := simGS_allowed hφ (by rw [hBad]; exact hne_m) wpos (by omega)
      have h2' : zBad ⟨wpos.val + 1, by omega⟩ = Sum.inr (.srLO (Rphys 0) (stAtFn SL SR (wR - 1))) := by
        simpa [zBad, fR_all, hm_eq] using
          patchZone_R zStar (pL := pL) (wpos := wpos) (pR := pR)
            (fun r => if r < m then Sum.inr (.slRE (Lphys r))
                      else if r = m then Sum.inr (.slWait false)
                      else Sum.inr (.llR false (Lphys r)))
            (Sum.inl (.wToR true (stAtFn SL SR m) (SL m))) fR_all (r := 0) (by omega)
      rw [h2'] at hadj; dsimp only [zBad] at hadj; rw [patchZone_W] at hadj; simp [simAllowed] at hadj
    · have hEqW : wL = wR := by omega
      have hm_eq : m = wL := by dsimp [m]; omega
      exact ⟨hEqW, ⟨hst_wL hm_eq, fun j hj hst => hokm j (by omega) hst⟩⟩

/-- Combined Equal-Width Lock & `PairStackOk` for ANY resting interior wall `wpos` (both `τ = false` and `τ = true`)! -/
theorem forward_sim_equal_widths_and_pairOk {M : WallLift} {L : ℕ} {mask : Fin L → Bool}
    {φ : (Fin L → SimSym M) → ℂ} (hφ : (simLift M).IsGroundState L mask φ)
    (zStar : Fin L → SimSym M) (hzStar : φ zStar ≠ 0)
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val) (τ : Bool)
    (hzL : zStar pL = Sum.inl (.rest (!τ))) (hzW : zStar wpos = Sum.inl (.rest τ))
    (hzR : zStar pR = Sum.inl (.rest (!τ)))
    (Lphys Rphys : ℕ → M.Sym)
    (hsegL : ∀ r, (hr : r < wpos.val - pL.val - 1) →
      zStar ⟨pL.val + 1 + r, by have := wpos.isLt; omega⟩ = Sum.inr (.uCell (simLPar τ) (Lphys r)))
    (hsegR : ∀ r, (hr : r < pR.val - wpos.val - 1) →
      zStar ⟨wpos.val + 1 + r, by have := pR.isLt; omega⟩ = Sum.inr (.uCell (simRPar τ) (Rphys r))) :
    let wL := wpos.val - pL.val - 1
    let wR := pR.val - wpos.val - 1
    let SL : ℕ → M.Sym := fun j => if simLPar τ then Lphys (wL - 1 - j) else Lphys j
    let SR : ℕ → M.Sym := fun j => if simRPar τ then Rphys (wR - 1 - j) else Rphys j
    wL = wR ∧ PairStackOk wL SL SR := by
  have hGo0 := forward_sim_p1a_p1b hφ zStar pL wpos pR hpL hpR τ hzL hzW hzR Lphys Rphys hsegL hsegR
  cases τ with
  | false =>
    simpa [simLPar, simRPar, patchZone] using
      forward_sim_io_verify hφ zStar hzStar pL wpos pR hpL hpR hzL hzR Lphys Rphys hGo0
  | true =>
    simpa [simLPar, simRPar, patchZone] using
      forward_sim_oi_verify hφ zStar hzStar pL wpos pR hpL hpR hzL hzR Lphys Rphys hGo0

end PU2
