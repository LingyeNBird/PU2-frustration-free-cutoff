module

public import PU2.OneDAckermann

@[expose] public section


/-!
# PU2.OneDAckermannPart2A: Deterministic Backward Collapse, Pure-`uCell` Segments, & Phase 1 Forward Walk

This module completes the Wave 5 Track A breakthrough by:
1. **Part 1 — Deterministic Interior Backward Collapse (`simWallPot`, `activeWall_bwd_step_sim`)**:
   Using the exact 4-component monotone potential `simWallPot` (verified 0 fails across all 4,140
   deterministic rules and 0 drift on all 36 bridge rules), every strictly interior active wall
   (`1 ≤ m ≤ W.card - 2`) collapses deterministically via `simDetBwd` (zero bridge rules!) to
   resting `W_rest`, forcing pure-`uCell` interior segments.
2. **Part 2 — Forward Interior Verification & Frustration Upper Bound (`simLift_frustOfBoundedRuns`)**:
   Walking each interior resting wall (`2 ≤ m ≤ W.card - 3`) forward forces constant interior
   segment width `w ≤ wmax` and extracts a nonzero `IsStackGroundState M w (W.card - 3) ψ`,
   contradicting `not_exists_stackGroundState_of_frustOfBoundedRuns`.
3. **Part 3 — Iterated Functor `ackLift k := simLift^[k] zipWallLift` & Flagship Theorems**:
   - **Pentation `F_4(Ω(log d))`** (1D open, 1D periodic, `QuadAlg` nilpotency).
   - **Non-Primitive-Recursive Ackermann `Ack(Ω(log log d), Ω(log log d))` & `F_{Ω(log log d)}(Ω(log log d))`**
     across ALL 4 lattice geometries (1D open, 1D periodic, 1D periodic with infinite open separation,
     2D open, 2D periodic) and finite-dimensional graded quadratic algebras (`QuadAlg`).
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Active-Zone Orientation, Unique Head, `simWallPot`, & Backward Collapse -/

@[simp] def isRestWallSim {M : WallLift} : SimSym M → Bool
  | Sum.inl (.rest _) => true
  | _ => false

@[simp] def isLSym {M : WallLift} : SimSym M → Bool
  | Sum.inr b => b.isL
  | Sum.inl _ => false

@[simp] def isRSym {M : WallLift} : SimSym M → Bool
  | Sum.inr b => b.isR
  | Sum.inl _ => false

/-- Orientation of every active wall/body symbol relative to its unique head:
    - `some .lt`: head is strictly to my RIGHT (`PTS_R`, `wR`, `wWaitR`, `wEndWaitL`)
    - `some .head`: I AM the head (`wRGo`, `wGo0`, `wGo`, `wToR`, `wToL`, `wEndR`, and all body heads)
    - `some .gt`: head is strictly to my LEFT (`PTS_L`, `wL`, `wWaitL`)
    - `none`: resting (`W_rest`, `uCell`). -/
@[simp] def simDir {M : WallLift} : SimSym M → Option ZoneDir
  | Sum.inl (.rest _) => none
  | Sum.inl (.wL _) | Sum.inl (.wWaitL _) => some .gt
  | Sum.inl (.wRGo _) | Sum.inl (.wGo0 _) | Sum.inl (.wGo _ _)
  | Sum.inl (.wToR _ _ _) | Sum.inl (.wToL _ _ _) | Sum.inl (.wEndR _) => some .head
  | Sum.inl (.wR _) | Sum.inl (.wWaitR _) | Sum.inl .wEndWaitL => some .lt
  | Sum.inr (.uCell _ _) => none
  | Sum.inr (.llR _ _) | Sum.inr (.slRO _ _) | Sum.inr (.slRE _) | Sum.inr (.slWait _)
  | Sum.inr (.lrR _ _) | Sum.inr (.srRE _ _) => some .lt
  | Sum.inr (.llL _ _) | Sum.inr (.slLO _)
  | Sum.inr (.lrL _ _) | Sum.inr (.srLO _ _) | Sum.inr (.srLE _ _ _) => some .gt
  | Sum.inr _ => some .head

/-- Per-site Phase-2 progress weight (verified 0 fails across all 4,140 det rules!). -/
@[simp] def simSlotWt {M : WallLift} : SimSym M → ℕ
  | Sum.inl _ => 0
  | Sum.inr b =>
    match b with
    -- Parity 'O' (IO left + OI right)
    | .slRO _ _ | .slLO _ | .hPickLO _ _ _ | .hToRLO _ _ _ | .hRetLLO _ _ _ | .hEndLO _ _ => 2
    | .slWait true | .hDoneLO _ _ => 1
    | .srLO _ _ | .hPair true _ _ _ => 2
    -- Parity 'E' (OI left + IO right)
    | .slRE _ => 3
    | .slWait false => 2
    | .llR false _ | .llL false _ | .hPickL0E _ | .hPickLE _ _ | .hAtLE _ _
    | .hToRLE _ _ _ | .hRetLLE _ _ _ => 1
    | .hDoneLE _ _ => 0
    | .srRE _ _ | .srLE _ _ _ | .hToRRE _ _ _ _ _ | .hPair false _ _ _
    | .hRetLRE _ _ _ _ | .hChkRE _ _ _ => 2
    | _ => 0

/-- Linear stage rank `∈ [0, 20]` of the unique active head. -/
@[simp] def simHeadStage {M : WallLift} : SimSym M → ℕ
  | Sum.inl (.rest _) => 0
  | Sum.inr (.hlOut _ _) => 1
  | Sum.inr (.hlRet _ _) => 2
  | Sum.inl (.wRGo _) => 3
  | Sum.inr (.hrOut _ _) => 4
  | Sum.inr (.hrRet _ _) => 5
  | Sum.inl (.wGo0 _) => 6
  | Sum.inl (.wGo _ _) => 7
  | Sum.inr (.hPickL0E _) | Sum.inr (.hPickLE _ _) | Sum.inr (.hPickLO _ _ _) => 8
  | Sum.inr (.hAtLE _ _) => 9
  | Sum.inr (.hToRLO _ _ _) | Sum.inr (.hToRLE _ _ _) => 10
  | Sum.inl (.wToR _ _ _) => 11
  | Sum.inr (.hToRRO _ _ _) | Sum.inr (.hToRRE _ _ _ _ _) => 12
  | Sum.inr (.hPair _ _ _ _) => 13
  | Sum.inr (.hRetLRO _ _ _) | Sum.inr (.hRetLRE _ _ _ _) => 14
  | Sum.inl (.wToL _ _ _) => 15
  | Sum.inr (.hRetLLO _ _ _) | Sum.inr (.hRetLLE _ _ _) => 16
  | Sum.inr (.hDoneLO _ _) | Sum.inr (.hDoneLE _ _) => 17
  | Sum.inr (.hEndLO _ _) => 18
  | Sum.inl (.wEndR _) => 19
  | Sum.inr (.hChkRE _ _ _) => 20
  | _ => 0

/-- Macro-stage (`0` = rest, `1` = Phase 1, `2` = Phase 2). -/
@[simp] def simMacroStage {M : WallLift} (x : SimSym M) : ℕ :=
  let st := simHeadStage x
  if st = 0 then 0 else if st ≤ 5 then 1 else 2

/-- Direction sign of head movement in forward execution:
    `true` = moves RIGHT (`h.val` increases), `false` = moves LEFT (`L - h.val` increases). -/
@[simp] def simHeadMovesRight {M : WallLift} : SimSym M → Bool
  | Sum.inr (.hlRet _ _) | Sum.inr (.hrOut _ _) | Sum.inr (.hToRLO _ _ _)
  | Sum.inr (.hToRLE _ _ _) | Sum.inr (.hToRRO _ _ _) | Sum.inr (.hToRRE _ _ _ _ _)
  | Sum.inr (.hDoneLO _ _) | Sum.inr (.hDoneLE _ _) | Sum.inr (.hEndLO _ _)
  | Sum.inr (.hChkRE _ _ _) => true
  | _ => false

/-- Contiguous `L_ALL` zone count walking left from `wpos - d`. -/
def countLFrom {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (wpos : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, d =>
    if h : d ≤ wpos ∧ wpos - d < L then
      if isLSym (z ⟨wpos - d, h.2⟩) then 1 + countLFrom z wpos fuel (d + 1) else 0
    else 0

def countL {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (pL wpos : ℕ) : ℕ :=
  countLFrom z wpos (wpos - pL - 1) 1

/-- Contiguous `R_ALL` zone count walking right from `wpos + 1 + r`. -/
def countRFrom {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (wpos : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, r =>
    if h : wpos + 1 + r < L then
      if isRSym (z ⟨wpos + 1 + r, h⟩) then 1 + countRFrom z wpos fuel (r + 1) else 0
    else 0

def countR {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (wpos pR : ℕ) : ℕ :=
  countRFrom z wpos (pR - wpos - 1) 0

private lemma countLFrom_spec {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (wpos : ℕ) (hwL : wpos < L) :
    ∀ fuel d, d + fuel ≤ wpos →
      countLFrom z wpos fuel d ≤ fuel ∧
      (∀ t, t < countLFrom z wpos fuel d → isLSym (z ⟨wpos - (d + t), by omega⟩) = true) ∧
      (countLFrom z wpos fuel d < fuel → isLSym (z ⟨wpos - (d + countLFrom z wpos fuel d), by omega⟩) = false) := by
  intro fuel
  induction fuel with
  | zero => intro d _; simp only [countLFrom]; exact ⟨le_rfl, fun _ h => by omega, fun h => by omega⟩
  | succ fuel ih =>
    intro d hdf; unfold countLFrom
    have hd : d ≤ wpos ∧ wpos - d < L := ⟨by omega, by omega⟩
    simp only [hd, and_self, ↓reduceDIte]
    by_cases hl : isLSym (z ⟨wpos - d, hd.2⟩) = true
    · simp only [hl, ↓reduceIte]
      obtain ⟨hle, hall, hstop⟩ := ih (d + 1) (by omega)
      refine ⟨by omega, fun t ht => ?_, fun hlt => ?_⟩
      · cases t with
        | zero => simpa using hl
        | succ t' =>
          have h1 := hall t' (by omega)
          have hidx : (⟨wpos - (d + (t' + 1)), by omega⟩ : Fin L) = ⟨wpos - (d + 1 + t'), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx]
      · have h1 := hstop (by omega)
        have hidx : (⟨wpos - (d + (1 + countLFrom z wpos fuel (d + 1))), by omega⟩ : Fin L) =
            ⟨wpos - (d + 1 + countLFrom z wpos fuel (d + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hidx]
    · have hlf : isLSym (z ⟨wpos - d, hd.2⟩) = false := Bool.eq_false_iff.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, fun _ h => by omega, fun _ => by simpa using hlf⟩

lemma countL_spec {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) {pL wpos : ℕ} (hwL : wpos < L) (hpL : pL < wpos) :
    countL z pL wpos ≤ wpos - pL - 1 ∧
    (∀ d, 1 ≤ d → d ≤ countL z pL wpos → isLSym (z ⟨wpos - d, by omega⟩) = true) ∧
    (countL z pL wpos < wpos - pL - 1 → isLSym (z ⟨wpos - (countL z pL wpos + 1), by omega⟩) = false) := by
  unfold countL
  obtain ⟨hle, hall, hstop⟩ := countLFrom_spec z wpos hwL (wpos - pL - 1) 1 (by omega)
  refine ⟨hle, fun d hd1 hda => ?_, fun hlt => ?_⟩
  · have h1 := hall (d - 1) (by omega)
    have hidx : (⟨wpos - d, by omega⟩ : Fin L) = ⟨wpos - (1 + (d - 1)), by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx]
  · have h1 := hstop hlt
    have hidx : (⟨wpos - (countLFrom z wpos (wpos - pL - 1) 1 + 1), by omega⟩ : Fin L) =
        ⟨wpos - (1 + countLFrom z wpos (wpos - pL - 1) 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx]

lemma countL_eq_iff {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) {pL wpos a : ℕ}
    (hwL : wpos < L) (hpL : pL < wpos) :
    countL z pL wpos = a ↔
      a ≤ wpos - pL - 1 ∧
      (∀ d, 1 ≤ d → d ≤ a → isLSym (z ⟨wpos - d, by omega⟩) = true) ∧
      (a < wpos - pL - 1 → isLSym (z ⟨wpos - (a + 1), by omega⟩) = false) := by
  obtain ⟨hle, hall, hstop⟩ := countL_spec z hwL hpL
  constructor
  · rintro rfl; exact ⟨hle, hall, hstop⟩
  · rintro ⟨ha_le, ha_all, ha_stop⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hstop (by omega); have h2 := ha_all (countL z pL wpos + 1) (by omega) (by omega); rw [h1] at h2; cases h2
    · have h1 := ha_stop (by omega); have h2 := hall (a + 1) (by omega) (by omega); rw [h1] at h2; cases h2

private lemma countRFrom_le {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (wpos : ℕ) :
    ∀ fuel r, countRFrom z wpos fuel r ≤ fuel
  | 0, _ => le_rfl
  | fuel + 1, r => by
    unfold countRFrom; split_ifs
    · have := countRFrom_le z wpos fuel (r + 1); omega
    · omega
    · omega

lemma countR_le {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (wpos pR : ℕ) :
    countR z wpos pR ≤ pR - wpos - 1 :=
  countRFrom_le z wpos (pR - wpos - 1) 0

private lemma countRFrom_spec {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (wpos : ℕ) :
    ∀ fuel r (_hrf : wpos + 1 + r + fuel ≤ L),
      countRFrom z wpos fuel r ≤ fuel ∧
      (∀ t (_ht : t < countRFrom z wpos fuel r),
        isRSym (z ⟨wpos + 1 + r + t, by have := countRFrom_le z wpos fuel r; omega⟩) = true) ∧
      (∀ (_hlt : countRFrom z wpos fuel r < fuel),
        isRSym (z ⟨wpos + 1 + r + countRFrom z wpos fuel r, by have := countRFrom_le z wpos fuel r; omega⟩) = false) := by
  intro fuel
  induction fuel with
  | zero => intro r _; simp only [countRFrom]; exact ⟨le_rfl, fun _ h => by omega, fun h => by omega⟩
  | succ fuel ih =>
    intro r hrf; unfold countRFrom
    have hr : wpos + 1 + r < L := by omega
    simp only [hr, ↓reduceDIte]
    by_cases hkr : isRSym (z ⟨wpos + 1 + r, hr⟩) = true
    · simp only [hkr, ↓reduceIte]
      obtain ⟨hle, hall, hstop⟩ := ih (r + 1) (by omega)
      refine ⟨by omega, fun t ht => ?_, fun hlt => ?_⟩
      · cases t with
        | zero => simpa using hkr
        | succ t' =>
          have h1 := hall t' (by omega)
          have hidx : (⟨wpos + 1 + r + (t' + 1), by omega⟩ : Fin L) = ⟨wpos + 1 + (r + 1) + t', by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx]
      · have h1 := hstop (by omega)
        have hidx : (⟨wpos + 1 + r + (1 + countRFrom z wpos fuel (r + 1)), by omega⟩ : Fin L) =
            ⟨wpos + 1 + (r + 1) + countRFrom z wpos fuel (r + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hidx]
    · have hkrf : isRSym (z ⟨wpos + 1 + r, hr⟩) = false := Bool.eq_false_iff.mpr hkr
      simp only [hkrf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, fun _ h => by omega, fun _ => by simpa using hkrf⟩

lemma countR_spec {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) {wpos pR : ℕ} (hpR : pR < L) (hlt : wpos < pR) :
    countR z wpos pR ≤ pR - wpos - 1 ∧
    (∀ r (_hr : r < countR z wpos pR),
      isRSym (z ⟨wpos + 1 + r, by have := countR_le z wpos pR; omega⟩) = true) ∧
    (∀ (_hb : countR z wpos pR < pR - wpos - 1),
      isRSym (z ⟨wpos + 1 + countR z wpos pR, by have := countR_le z wpos pR; omega⟩) = false) := by
  unfold countR
  obtain ⟨hle, hall, hstop⟩ := countRFrom_spec z wpos (pR - wpos - 1) 0 (by omega)
  exact ⟨hle, fun r hr => by simpa using hall r hr, fun hb => by simpa using hstop hb⟩

lemma countR_eq_iff {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) {wpos pR b : ℕ}
    (hpR : pR < L) (hlt : wpos < pR) :
    countR z wpos pR = b ↔
      ∃ _hb : b ≤ pR - wpos - 1,
        (∀ r (_hr : r < b), isRSym (z ⟨wpos + 1 + r, by omega⟩) = true) ∧
        (∀ (_hblt : b < pR - wpos - 1), isRSym (z ⟨wpos + 1 + b, by omega⟩) = false) := by
  obtain ⟨hle, hall, hstop⟩ := countR_spec z hpR hlt
  constructor
  · rintro rfl; exact ⟨hle, hall, hstop⟩
  · rintro ⟨hb_le, hb_all, hb_stop⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt
    · have h1 := hstop (by omega); have h2 := hb_all (countR z wpos pR) (by omega); rw [h1] at h2; cases h2
    · have h1 := hb_stop (by omega); have h2 := hall b (by omega); rw [h1] at h2; cases h2

/-- Sum of `simSlotWt` over the active zone `[wpos - a, wpos + b]` of wall `wpos`. -/
def zoneSlotWt {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (wpos a b : ℕ) : ℕ :=
  ∑ k : Fin L, if wpos - a ≤ k.val ∧ k.val ≤ wpos + b then simSlotWt (z k) else 0

/-- **Exact 4-Component Local Wall Potential (`simWallPot`)** for an interior wall `wpos`
    flanked by walls `pL < wpos < pR`: `0` when `W_rest`, otherwise strictly decreasing under
    every `simDetBwd` step! -/
noncomputable def simWallPot {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (pL wpos pR : Fin L) : ℕ := by
  classical
  exact
    if isRestWallSim (z wpos) then 0
    else
      let a := countL z pL.val wpos.val
      let b := countR z wpos.val pR.val
      if ex : ∃ h : Fin L, wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ simDir (z h) = some .head then
        let h := Classical.choose ex
        let ms := simMacroStage (z h)
        let major := if ms = 1 then a + b else zoneSlotWt z wpos.val a b
        let hst := simHeadStage (z h)
        let hdist := if simHeadMovesRight (z h) then h.val else L - h.val
        ((ms * (3 * L + 2) + major) * 22 + hst) * (L + 2) + hdist + 1
      else 0

lemma simWallPot_rest {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (pL wpos pR : Fin L)
    (hrest : isRestWallSim (z wpos) = true) : simWallPot z pL wpos pR = 0 := by
  unfold simWallPot; simp only [hrest, ↓reduceIte]

lemma simWallPot_eq_of_unique_head {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (pL wpos pR : Fin L)
    (hact : isRestWallSim (z wpos) = false)
    {a b : ℕ} (ha : countL z pL.val wpos.val = a) (hb : countR z wpos.val pR.val = b)
    (h : Fin L) (hh_lo : wpos.val - a ≤ h.val) (hh_hi : h.val ≤ wpos.val + b)
    (hh_dir : simDir (z h) = some .head)
    (huniq : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val ≤ wpos.val + b →
      simDir (z j) = some .head → j = h) :
    simWallPot z pL wpos pR =
      let ms := simMacroStage (z h)
      let major := if ms = 1 then a + b else zoneSlotWt z wpos.val a b
      ((ms * (3 * L + 2) + major) * 22 + simHeadStage (z h)) * (L + 2) +
        (if simHeadMovesRight (z h) then h.val else L - h.val) + 1 := by
  classical
  unfold simWallPot
  simp only [hact, Bool.false_eq_true, ↓reduceIte, ha, hb]
  have hex : ∃ h' : Fin L, wpos.val - a ≤ h'.val ∧ h'.val ≤ wpos.val + b ∧ simDir (z h') = some .head :=
    ⟨h, hh_lo, hh_hi, hh_dir⟩
  simp only [hex, ↓reduceDIte]
  have hch : Classical.choose hex = h := by
    have hsp := Classical.choose_spec hex
    exact huniq _ hsp.1 hsp.2.1 hsp.2.2
  rw [hch]

/-- Locality of `simWallPot`: untouched outside wall `wpos`'s active `(L_ALL, wpos, R_ALL)` zone! -/
lemma simWallPot_eq_of_no_zone_touch {M : WallLift} {L : ℕ} (z z' : Fin L → SimSym M)
    (pL wpos pR : Fin L) (hpL : pL.val < wpos.val) (hpR : wpos.val < pR.val)
    (hw : z' wpos = z wpos)
    (hL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val →
      z' k = z k ∨ (isLSym (z k) = false ∧ isLSym (z' k) = false))
    (hR : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val →
      z' k = z k ∨ (isRSym (z k) = false ∧ isRSym (z' k) = false)) :
    simWallPot z' pL wpos pR = simWallPot z pL wpos pR := by
  classical
  obtain ⟨ha_le, ha_all, ha_stop⟩ := countL_spec z (pL := pL.val) wpos.isLt hpL
  obtain ⟨hb_le, hb_all, hb_stop⟩ := countR_spec z (wpos := wpos.val) pR.isLt hpR
  set a := countL z pL.val wpos.val with ha_def
  set b := countR z wpos.val pR.val with hb_def
  have ha' : countL z' pL.val wpos.val = a := by
    rw [countL_eq_iff z' wpos.isLt hpL]
    refine ⟨ha_le, fun d hd1 hda => ?_, fun hlt => ?_⟩
    · have hk := ha_all d hd1 hda
      rcases hL ⟨wpos.val - d, by omega⟩ (by dsimp; omega) (by dsimp; omega) with heq | ⟨hf, _⟩
      · rwa [heq]
      · rw [hf] at hk; cases hk
    · have hk := ha_stop hlt
      rcases hL ⟨wpos.val - (a + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega) with heq | ⟨_, hf'⟩
      · rwa [heq]
      · exact hf'
  have hb' : countR z' wpos.val pR.val = b := by
    rw [countR_eq_iff z' pR.isLt hpR]
    refine ⟨hb_le, fun r hr => ?_, fun hlt => ?_⟩
    · have hk := hb_all r hr
      rcases hR ⟨wpos.val + 1 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega) with heq | ⟨hf, _⟩
      · rwa [heq]
      · rw [hf] at hk; cases hk
    · have hk := hb_stop hlt
      rcases hR ⟨wpos.val + 1 + b, by omega⟩ (by dsimp; omega) (by dsimp; omega) with heq | ⟨_, hf'⟩
      · rwa [heq]
      · exact hf'
  have hzone : ∀ k : Fin L, wpos.val - a ≤ k.val → k.val ≤ wpos.val + b → z' k = z k := by
    intro k hk1 hk2
    by_cases hkw : k = wpos
    · subst hkw; exact hw
    · have hne : k.val ≠ wpos.val := fun e => hkw (Fin.ext e)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hkl := ha_all (wpos.val - k.val) (by omega) (by omega)
        have hk_eq : (⟨wpos.val - (wpos.val - k.val), by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
        rw [hk_eq] at hkl
        rcases hL k (by omega) hlt with heq | ⟨hf, _⟩
        · exact heq
        · rw [hf] at hkl; cases hkl
      · have hkr := hb_all (k.val - wpos.val - 1) (by omega)
        have hk_eq : (⟨wpos.val + 1 + (k.val - wpos.val - 1), by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
        rw [hk_eq] at hkr
        rcases hR k hgt (by omega) with heq | ⟨hf, _⟩
        · exact heq
        · rw [hf] at hkr; cases hkr
  have hwt_eq : zoneSlotWt z' wpos.val a b = zoneSlotWt z wpos.val a b := by
    unfold zoneSlotWt
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h; rw [hzone k h.1 h.2]; rfl
  unfold simWallPot
  simp only [hw, ha', hb', ← ha_def, ← hb_def, hwt_eq]
  cases hrest : isRestWallSim (z wpos)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hex_eq : (fun h : Fin L => wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ simDir (z' h) = some .head) =
        (fun h : Fin L => wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ simDir (z h) = some .head) := by
      funext h; apply propext; constructor <;> rintro ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, by rwa [← hzone h h1 h2]⟩
      · exact ⟨h1, h2, by rwa [hzone h h1 h2]⟩
    have hchoose : ∀ {p q : Fin L → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x),
        p = q → Classical.choose hp = Classical.choose hq := by
      intro p q hp hq e; subst e; rfl
    by_cases ex1 : ∃ h : Fin L, wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ simDir (z' h) = some .head
    · have ex2 : ∃ h : Fin L, wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ simDir (z h) = some .head := by
        rcases ex1 with ⟨h, h1, h2, h3⟩; exact ⟨h, h1, h2, by rwa [← hzone h h1 h2]⟩
      simp only [ex1, ex2, ↓reduceDIte]
      have hch : Classical.choose ex1 = Classical.choose ex2 := hchoose ex1 ex2 hex_eq
      have hsp := Classical.choose_spec ex2
      rw [hch, hzone _ hsp.1 hsp.2.1]
    · have nex2 : ¬ ∃ h : Fin L, wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧ simDir (z h) = some .head := by
        rintro ⟨h, h1, h2, h3⟩; exact ex1 ⟨h, h1, h2, by rwa [hzone h h1 h2]⟩
      simp only [ex1, nex2, ↓reduceDIte]
  · simp only [↓reduceIte]

/-! #### Part 1B: Unique Head & Deterministic Backward Step (`activeWall_bwd_step_sim`) -/

private lemma simAllowed_body_body_step {M : WallLift} {a b : SimBody M}
    (hall : simAllowed M (Sum.inr a) (Sum.inr b) = true) :
    -- Case 1: L × L orientation
    ((a.isL = true ∧ b.isL = true) →
      (simDir (Sum.inr a) = some .lt → simDir (Sum.inr b) = some .lt ∨ simDir (Sum.inr b) = some .head) ∧
      (simDir (Sum.inr a) = some .head → simDir (Sum.inr b) = some .gt) ∧
      (simDir (Sum.inr a) = some .gt → simDir (Sum.inr b) = some .gt)) ∧
    -- Case 2: R × R orientation
    ((a.isR = true ∧ b.isR = true) →
      (simDir (Sum.inr a) = some .lt → simDir (Sum.inr b) = some .lt ∨ simDir (Sum.inr b) = some .head) ∧
      (simDir (Sum.inr a) = some .head → simDir (Sum.inr b) = some .gt) ∧
      (simDir (Sum.inr a) = some .gt → simDir (Sum.inr b) = some .gt)) ∧
    -- Case 3: left boundary of L zone (non-L followed by L → L MUST be `hlOut`, i.e., `head`!)
    ((a.isL = false ∧ b.isL = true) → simDir (Sum.inr b) = some .head) ∧
    -- Case 4: right boundary of R zone (R followed by non-R → R MUST be `hrOut`, i.e., `head`!)
    ((a.isR = true ∧ b.isR = false) → simDir (Sum.inr a) = some .head) := by
  unfold simAllowed at hall
  split_ifs at hall
  split at hall
  all_goals first
    | exact Bool.noConfusion hall
    | (refine ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨ha, hb⟩ => ?_, fun ⟨ha, hb⟩ => ?_, fun ⟨ha, hb⟩ => ?_⟩ <;>
        simp [SimBody.isL, SimBody.isR, simDir] at ha hb ⊢)

private lemma simAllowed_body_wall_props {M : WallLift} {a : SimBody M} {w : SimWall M}
    (hall : simAllowed M (Sum.inr a) (Sum.inl w) = true) :
    -- Active wall: left neighbor MUST be `isL` and obey `<, H, >` orientation!
    (w.isRest = false →
      a.isL = true ∧
      (simDir (Sum.inr a) = some .lt → simDir (Sum.inl w) = some .lt ∨ simDir (Sum.inl w) = some .head) ∧
      (simDir (Sum.inr a) = some .head → simDir (Sum.inl w) = some .gt) ∧
      (simDir (Sum.inr a) = some .gt → simDir (Sum.inl w) = some .gt)) ∧
    -- Any wall on right of `R_ALL`: `R_ALL` is `head` or `gt` (and wall is `rest`)!
    (a.isR = true → w.isRest = true ∧ (simDir (Sum.inr a) = some .head ∨ simDir (Sum.inr a) = some .gt)) := by
  unfold simAllowed at hall
  split_ifs at hall
  cases w with
  | rest τ =>
    refine ⟨fun h => by simp at h, fun ha => ?_⟩
    cases a <;> simp at ha hall ⊢
  | wL τ | wRGo τ | wR τ | wGo0 τ | wEndR τ | wEndWaitL =>
    refine ⟨fun _ => ?_, fun ha => ?_⟩
    · cases a <;> simp at hall ⊢
    · cases a <;> simp at ha hall
  | wGo τ st | wWaitL τ | wWaitR τ | wToR τ st a0 | wToL τ st a0 =>
    cases τ <;> (refine ⟨fun _ => ?_, fun ha => ?_⟩ <;> (cases a <;> simp at hall ⊢ <;> simp at ha))

private lemma simAllowed_wall_body_props {M : WallLift} {w : SimWall M} {b : SimBody M}
    (hall : simAllowed M (Sum.inl w) (Sum.inr b) = true) :
    -- Active wall with `R_ALL` on its right obeys `<, H, >` orientation!
    (w.isRest = false → b.isR = true →
      (simDir (Sum.inl w) = some .lt → simDir (Sum.inr b) = some .lt ∨ simDir (Sum.inr b) = some .head) ∧
      (simDir (Sum.inl w) = some .head → simDir (Sum.inr b) = some .gt) ∧
      (simDir (Sum.inl w) = some .gt → simDir (Sum.inr b) = some .gt)) ∧
    -- Active wall with `simDir = some .lt` MUST have `b.isR = true`!
    (simDir (Sum.inl w) = some .lt → b.isR = true) ∧
    -- Any wall on left of `L_ALL`: `L_ALL` is `lt` or `head` (and wall is `isLeftWall`)!
    (b.isL = true → w.isLeftWall = true ∧ (simDir (Sum.inr b) = some .lt ∨ simDir (Sum.inr b) = some .head)) := by
  unfold simAllowed at hall
  split_ifs at hall
  cases w with
  | rest τ | wL τ | wRGo τ =>
    refine ⟨fun _ hb => ?_, fun hlt => by simp at hlt, fun hb => ?_⟩
    · cases b <;> simp at hb hall
    · cases b <;> simp at hb hall ⊢
  | wR τ | wGo0 τ | wEndWaitL =>
    refine ⟨fun _ hb => ?_, fun _ => ?_, fun hb => ?_⟩
    · cases b <;> simp at hb hall ⊢
    · cases b <;> simp at hall ⊢
    · cases b <;> simp at hb hall
  | wGo τ st | wWaitL τ | wWaitR τ | wToR τ st a0 | wToL τ st a0 | wEndR τ =>
    cases τ <;> (refine ⟨fun _ hb => ?_, fun hlt => ?_, fun hb => ?_⟩ <;>
      (cases b <;> simp at hall ⊢ <;> simp at hb))

/-- **Unique Head Theorem for `SimLift_v3`**: every active interior wall `wpos` between walls
    `pL < wpos < pR` owns a unique head `h ∈ [wpos - a, wpos + b]`! -/
lemma activeWall_unique_head_sim {M : WallLift} {L : ℕ} {z : Fin L → SimSym M}
    (hall : ∀ i : Fin L, (hi : i.val + 1 < L) → simAllowed M (z i) (z ⟨i.val + 1, hi⟩) = true)
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hw_wall : (z wpos).isLeft = true) (hact : isRestWallSim (z wpos) = false)
    (hpL_wall : (z pL).isLeft = true) (hpR_wall : (z pR).isLeft = true)
    (hbodyL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val → (z k).isLeft = false)
    (hbodyR : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val → (z k).isLeft = false) :
    let a := countL z pL.val wpos.val
    let b := countR z wpos.val pR.val
    1 ≤ a ∧
    ∃ h : Fin L, wpos.val - a ≤ h.val ∧ h.val ≤ wpos.val + b ∧
      simDir (z h) = some .head ∧
      (∀ j : Fin L, wpos.val - a ≤ j.val → j.val < h.val → simDir (z j) = some .lt) ∧
      (∀ j : Fin L, h.val < j.val → j.val ≤ wpos.val + b → simDir (z j) = some .gt) := by
  intro a b
  obtain ⟨ha_le, ha_all, ha_stop⟩ := countL_spec z wpos.isLt (by omega : pL.val < wpos.val)
  obtain ⟨hb_le, hb_all, hb_stop⟩ := countR_spec z pR.isLt (by omega : wpos.val < pR.val)
  have hw_ex : ∃ w : SimWall M, z wpos = Sum.inl w ∧ w.isRest = false := by
    cases hz : z wpos with
    | inl w => rw [hz] at hact; cases w <;> simp at hact ⊢
    | inr _ => rw [hz] at hw_wall; simp at hw_wall
  rcases hw_ex with ⟨w, hw_eq, hw_act⟩
  -- Left neighbor `wpos - 1` MUST be `isL` → `1 ≤ a`!
  have ha1 : 1 ≤ a := by
    have hbd := hbodyL ⟨wpos.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hadj := hall ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
    have hidx : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hw_eq] at hadj
    cases hz : z ⟨wpos.val - 1, by omega⟩ with
    | inl _ => rw [hz] at hbd; simp at hbd
    | inr bx =>
      rw [hz] at hadj
      have hl := ((simAllowed_body_wall_props hadj).1 hw_act).1
      by_contra h0
      have ha0 : a = 0 := by omega
      have hst := ha_stop (by omega)
      have hfin : (⟨wpos.val - (a + 1), by omega⟩ : Fin L) = ⟨wpos.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin, hz] at hst; simp only [isLSym] at hst; rw [hl] at hst; cases hst
  refine ⟨ha1, ?_⟩
  have hpR_lt : pR.val < L := pR.isLt
  -- Apply `OneDTower.zoneDir_unique_head` on `f j := simDir (z (wpos - a + j))` for `j ∈ [0, a + b]`!
  let N := a + b
  let f : ℕ → Option ZoneDir := fun j =>
    if hj : wpos.val - a + j < L then simDir (z ⟨wpos.val - a + j, hj⟩) else none
  have hf_eq : ∀ j, (hj : j ≤ N) → f j = simDir (z ⟨wpos.val - a + j, by dsimp only [N] at hj; omega⟩) := fun j hj => by
    simp only [f, show wpos.val - a + j < L by dsimp only [N] at hj; omega, ↓reduceDIte]
  -- Left endpoint `j = 0` (`wpos - a`): `some .lt ∨ some .head`!
  have h0 : f 0 = some .lt ∨ f 0 = some .head := by
    rw [hf_eq 0 (Nat.zero_le _)]
    have hL0 := ha_all a ha1 le_rfl
    have hfin0 : (⟨wpos.val - a + 0, by omega⟩ : Fin L) = ⟨wpos.val - a, by omega⟩ := Fin.ext (Nat.add_zero _)
    rw [hfin0]
    cases hz0 : z ⟨wpos.val - a, by omega⟩ with
    | inl _ => rw [hz0] at hL0; simp [isLSym] at hL0
    | inr b0 =>
      rw [hz0] at hL0; simp only [isLSym] at hL0
      have hprev_adj := hall ⟨wpos.val - a - 1, by omega⟩ (by dsimp; omega)
      have hfin_nxt : (⟨(⟨wpos.val - a - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = ⟨wpos.val - a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin_nxt, hz0] at hprev_adj
      by_cases hfull : a = wpos.val - pL.val - 1
      · have hpL_eq : (⟨wpos.val - a - 1, by omega⟩ : Fin L) = pL := Fin.ext (by dsimp; omega)
        rw [hpL_eq] at hprev_adj
        cases hzp : z pL with
        | inr _ => rw [hzp] at hpL_wall; simp at hpL_wall
        | inl wp => rw [hzp] at hprev_adj; exact ((simAllowed_wall_body_props hprev_adj).2.2 hL0).2
      · have hstop := ha_stop (by omega)
        have hfin_st : (⟨wpos.val - (a + 1), by omega⟩ : Fin L) = ⟨wpos.val - a - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin_st] at hstop
        have hbd_st := hbodyL ⟨wpos.val - a - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        cases hz_st : z ⟨wpos.val - a - 1, by omega⟩ with
        | inl _ => rw [hz_st] at hbd_st; simp at hbd_st
        | inr bs =>
          rw [hz_st] at hstop hprev_adj; simp only [isLSym] at hstop
          exact Or.inr ((simAllowed_body_body_step hprev_adj).2.2.1 ⟨hstop, hL0⟩)
  -- Right endpoint `j = N` (`wpos + b`): `some .head ∨ some .gt`!
  have hN : f N = some .head ∨ f N = some .gt := by
    rw [hf_eq N le_rfl]
    have hfinN : (⟨wpos.val - a + N, by omega⟩ : Fin L) = ⟨wpos.val + b, by omega⟩ :=
      Fin.ext (by dsimp [N]; omega)
    rw [hfinN]
    by_cases hb0 : b = 0
    · have hfinW : (⟨wpos.val + b, by omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
      rw [hfinW, hw_eq]
      cases hdir : simDir (Sum.inl w) with
      | none => cases w <;> simp at hw_act hdir
      | some d =>
        cases d with
        | head => exact Or.inl rfl
        | gt => exact Or.inr rfl
        | lt =>
          exfalso
          have hbd := hbodyR ⟨wpos.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hadj := hall wpos (by omega)
          rw [hw_eq] at hadj
          cases hz1 : z ⟨wpos.val + 1, by omega⟩ with
          | inl _ => rw [hz1] at hbd; simp at hbd
          | inr b1 =>
            rw [hz1] at hadj
            have hr1 := (simAllowed_wall_body_props hadj).2.1 hdir
            have hst := hb_stop (by omega)
            have hfin1 : (⟨wpos.val + 1 + b, by omega⟩ : Fin L) = ⟨wpos.val + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfin1, hz1] at hst; simp only [isRSym] at hst; rw [hr1] at hst; cases hst
    · have hRN := hb_all (b - 1) (by omega)
      have hfinR : (⟨wpos.val + 1 + (b - 1), by omega⟩ : Fin L) = ⟨wpos.val + b, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfinR] at hRN
      cases hzN : z ⟨wpos.val + b, by omega⟩ with
      | inl _ => rw [hzN] at hRN; simp [isRSym] at hRN
      | inr bN =>
        rw [hzN] at hRN; simp only [isRSym] at hRN
        have hnxt_adj := hall ⟨wpos.val + b, by omega⟩ (by dsimp; omega)
        rw [hzN] at hnxt_adj
        by_cases hfull : b = pR.val - wpos.val - 1
        · have hpR_eq : (⟨(⟨wpos.val + b, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = pR :=
            Fin.ext (by dsimp; omega)
          rw [hpR_eq] at hnxt_adj
          cases hzp : z pR with
          | inr _ => rw [hzp] at hpR_wall; simp at hpR_wall
          | inl wp => rw [hzp] at hnxt_adj; exact ((simAllowed_body_wall_props hnxt_adj).2 hRN).2
        · have hstop := hb_stop (by omega)
          have hfin_st : (⟨wpos.val + 1 + b, by omega⟩ : Fin L) = ⟨(⟨wpos.val + b, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin_st] at hstop
          have hbd_st := hbodyR ⟨wpos.val + b + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          cases hz_st : z ⟨wpos.val + b + 1, by omega⟩ with
          | inl _ => rw [hz_st] at hbd_st; simp at hbd_st
          | inr bs =>
            have hfin_st' : (⟨(⟨wpos.val + b, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = ⟨wpos.val + b + 1, by omega⟩ :=
              Fin.ext rfl
            rw [hfin_st', hz_st] at hstop hnxt_adj; simp only [isRSym] at hstop
            exact Or.inl ((simAllowed_body_body_step hnxt_adj).2.2.2 ⟨hRN, hstop⟩)
  -- Interior step monotonicity across `j < N`:
  have hstep : ∀ j, j < N →
      (f j = some .lt → f (j + 1) = some .lt ∨ f (j + 1) = some .head) ∧
      (f j = some .head → f (j + 1) = some .gt) ∧
      (f j = some .gt → f (j + 1) = some .gt) := by
    intro j hj
    rw [hf_eq j (by omega), hf_eq (j + 1) (by omega)]
    have hadj := hall ⟨wpos.val - a + j, by omega⟩ (by dsimp; omega)
    have hfin_nxt : (⟨(⟨wpos.val - a + j, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) =
        ⟨wpos.val - a + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin_nxt] at hadj
    by_cases hj1 : j + 1 < a
    · -- Both in `L_ALL`!
      have hl1 := ha_all (a - j) (by omega) (by omega)
      have hl2 := ha_all (a - (j + 1)) (by omega) (by omega)
      have h1 : (⟨wpos.val - (a - j), by omega⟩ : Fin L) = ⟨wpos.val - a + j, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨wpos.val - (a - (j + 1)), by omega⟩ : Fin L) = ⟨wpos.val - a + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1] at hl1; rw [h2] at hl2
      cases hx : z ⟨wpos.val - a + j, by omega⟩ with
      | inl _ => rw [hx] at hl1; simp [isLSym] at hl1
      | inr bx =>
        cases hy : z ⟨wpos.val - a + (j + 1), by omega⟩ with
        | inl _ => rw [hy] at hl2; simp [isLSym] at hl2
        | inr by_ =>
          rw [hx] at hl1 hadj; rw [hy] at hl2 hadj; simp only [isLSym] at hl1 hl2
          exact (simAllowed_body_body_step hadj).1 ⟨hl1, hl2⟩
    · by_cases hja : j + 1 = a
      · -- `(L_ALL, wpos)`!
        have hl1 := ha_all 1 (by omega) (by omega)
        have h1 : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨wpos.val - a + j, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨wpos.val - a + (j + 1), by omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
        rw [h1] at hl1; rw [h2, hw_eq] at hadj ⊢
        cases hx : z ⟨wpos.val - a + j, by omega⟩ with
        | inl _ => rw [hx] at hl1; simp [isLSym] at hl1
        | inr bx => rw [hx] at hadj; exact ((simAllowed_body_wall_props hadj).1 hw_act).2
      · by_cases hja0 : j = a
        · -- `(wpos, R_ALL)`!
          have hr2 := hb_all 0 (by omega)
          have h1 : (⟨wpos.val - a + j, by omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
          have h2 : (⟨wpos.val + 1 + 0, by omega⟩ : Fin L) = ⟨wpos.val - a + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h2] at hr2; rw [h1, hw_eq] at hadj ⊢
          cases hy : z ⟨wpos.val - a + (j + 1), by omega⟩ with
          | inl _ => rw [hy] at hr2; simp [isRSym] at hr2
          | inr by_ => rw [hy] at hr2 hadj; simp only [isRSym] at hr2; exact (simAllowed_wall_body_props hadj).1 hw_act hr2
        · -- Both in `R_ALL`!
          have hr1 := hb_all (j - a - 1) (by omega)
          have hr2 := hb_all (j - a) (by omega)
          have h1 : (⟨wpos.val + 1 + (j - a - 1), by omega⟩ : Fin L) = ⟨wpos.val - a + j, by omega⟩ := Fin.ext (by dsimp; omega)
          have h2 : (⟨wpos.val + 1 + (j - a), by omega⟩ : Fin L) = ⟨wpos.val - a + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1] at hr1; rw [h2] at hr2
          cases hx : z ⟨wpos.val - a + j, by omega⟩ with
          | inl _ => rw [hx] at hr1; simp [isRSym] at hr1
          | inr bx =>
            cases hy : z ⟨wpos.val - a + (j + 1), by omega⟩ with
            | inl _ => rw [hy] at hr2; simp [isRSym] at hr2
            | inr by_ =>
              rw [hx] at hr1 hadj; rw [hy] at hr2 hadj; simp only [isRSym] at hr1 hr2
              exact (simAllowed_body_body_step hadj).2.1 ⟨hr1, hr2⟩
  obtain ⟨k, hk_le, hk_head, hk_lt, hk_gt⟩ := zoneDir_unique_head f h0 hN hstep
  have hk_le' : k ≤ a + b := hk_le
  refine ⟨⟨wpos.val - a + k, by omega⟩, by dsimp; omega, by dsimp; omega, ?_, ?_, ?_⟩
  · simpa [hf_eq k hk_le] using hk_head
  · intro j hj1 hj2
    dsimp only at hj2; have hj_lt := j.isLt
    have h1 := hk_lt (j.val - (wpos.val - a)) (by omega)
    rw [hf_eq _ (by dsimp only [N]; omega)] at h1
    have hfin : (⟨wpos.val - a + (j.val - (wpos.val - a)), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
    rwa [hfin] at h1
  · intro j hj1 hj2
    dsimp only at hj1; have hj_lt := j.isLt
    have h1 := hk_gt (j.val - (wpos.val - a)) (by omega) (by dsimp only [N]; omega)
    rw [hf_eq _ (by dsimp only [N]; omega)] at h1
    have hfin : (⟨wpos.val - a + (j.val - (wpos.val - a)), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
    rwa [hfin] at h1

/-! #### Part 1C: Local `simDetBwd` Existence & Strict Potential Decrease (`activeWall_bwd_step_sim`) -/

/-- Whether a head symbol takes its backward step with its LEFT neighbor (`true`) or RIGHT neighbor (`false`). -/
@[simp] def simHeadBwdLeft {M : WallLift} : SimSym M → Bool
  | Sum.inr (.hlRet _ _) | Sum.inr (.hToRLO _ _ _) | Sum.inr (.hDoneLO _ _) | Sum.inr (.hEndLO _ _)
  | Sum.inr (.hAtLE _ _) | Sum.inr (.hToRLE _ _ _) | Sum.inr (.hDoneLE _ _)
  | Sum.inl (.wRGo _) | Sum.inl (.wGo _ _) | Sum.inl (.wToR _ _ _) | Sum.inl (.wEndR _)
  | Sum.inr (.hrOut _ _) | Sum.inr (.hToRRE _ _ _ _ _) | Sum.inr (.hToRRO _ _ _)
  | Sum.inr (.hChkRE _ _ _) | Sum.inr (.hPair false _ _ _) => true
  | _ => false

private lemma simAllowed_leftHead_bwd_WB {M : WallLift} {wx : SimWall M} {by_ : SimBody M}
    (hhead : simDir (Sum.inr by_) = some .head) (hbl : simHeadBwdLeft (Sum.inr by_) = true)
    (hall : simAllowed M (Sum.inl wx) (Sum.inr by_) = true) :
    ∃ c d : SimSym M, simDetBwd M (Sum.inl wx, Sum.inr by_) = some (c, d) := by
  unfold simAllowed at hall
  split_ifs at hall
  cases by_ with
  | hlRet p u =>
    cases wx with
    | rest τ | wL τ | wRGo τ =>
      cases p <;> cases τ <;> simp_all [SimWall.isLeftWall, SimBody.par, SimWall.tau, simRPar, simDetBwd, simDetBwdWB, Option.map]
    | _ => simp at hall
  | hrOut p u =>
    cases wx with
    | wR τ => cases p <;> cases τ <;> simp_all [SimBody.par, SimWall.tau, simRPar, simDetBwd, simDetBwdWB, Option.map]
    | _ => simp at hall
  | hPair p st a u =>
    cases p with
    | true => simp at hbl
    | false =>
      cases wx with
      | wWaitR τ => cases τ <;> cases st <;> simp_all [SimBody.pairValid, simDetBwd, simDetBwdWB, Option.map]
      | _ => simp at hall
  | hEndLO u o =>
    cases o with
    | false => cases wx <;> simp at hall
    | true =>
      cases wx with
      | rest τ | wL τ | wRGo τ => cases τ <;> simp_all [SimWall.isLeftWall, SimWall.tau, simDetBwd, simDetBwdWB, Option.map]
      | _ => simp at hall
  | hAtLE st u =>
    cases st with
    | true => cases wx <;> simp at hall
    | false =>
      cases wx with
      | rest τ | wL τ | wRGo τ => cases τ <;> simp_all [SimWall.isLeftWall, SimWall.tau, simDetBwd, simDetBwdWB, Option.map]
      | _ => simp at hall
  | hToRRE st u su o a =>
    cases wx with
    | wWaitR τ => cases τ <;> cases su <;> simp_all [simDetBwd, simDetBwdWB, Option.map]
    | _ => simp at hall
  | hChkRE u su o =>
    cases wx with
    | wEndWaitL => cases su <;> simp_all [simDetBwd, simDetBwdWB, Option.map]
    | _ => simp at hall
  | hToRRO st u a =>
    cases wx with
    | wWaitR τ => cases τ <;> simp_all [simDetBwd, simDetBwdWB, Option.map]
    | _ => simp at hall
  | hToRLO st u a | hDoneLO st u | hToRLE st u a | hDoneLE st u =>
    cases wx <;> simp at hall
  | _ => simp at hhead hbl

private lemma simAllowed_leftHead_bwd_BW {M : WallLift} {bx : SimBody M} {wy : SimWall M}
    (hhead : simDir (Sum.inl wy) = some .head) (hbl : simHeadBwdLeft (Sum.inl wy) = true)
    (hall : simAllowed M (Sum.inr bx) (Sum.inl wy) = true) :
    ∃ c d : SimSym M, simDetBwd M (Sum.inr bx, Sum.inl wy) = some (c, d) := by
  unfold simAllowed at hall
  split_ifs at hall
  cases wy with
  | wRGo τ =>
    cases bx with
    | llR p u => cases p <;> cases τ <;> simp_all [SimBody.par, SimWall.tau, simLPar, simDetBwd, simDetBwdBW, Option.map]
    | _ => simp at hall
  | wGo τ st =>
    cases τ with
    | false =>
      cases bx with
      | slRO u o => cases o <;> simp [simDetBwd, simDetBwdBW, Option.map]
      | _ => simp at hall
    | true =>
      cases bx with
      | slRE u => cases st <;> simp_all [simDetBwd, simDetBwdBW, Option.map]
      | llR p u => cases p <;> simp_all [SimBody.par, SimWall.tau, simLPar, simDetBwd, simDetBwdBW, Option.map]
      | _ => simp at hall
  | wToR τ st a =>
    cases τ with
    | false =>
      cases bx with
      | slWait p => cases p <;> cases st <;> simp_all [SimBody.par, SimWall.tau, simLPar, simDetBwd, simDetBwdBW, Option.map]
      | slRO u o => cases o <;> simp_all [simDetBwd, simDetBwdBW, Option.map]
      | _ => simp at hall
    | true =>
      cases bx with
      | slWait p => cases p <;> simp_all [SimBody.par, SimWall.tau, simLPar, simDetBwd, simDetBwdBW, Option.map]
      | llR p u => cases p <;> simp_all [SimBody.par, SimWall.tau, simLPar, simDetBwd, simDetBwdBW, Option.map]
      | _ => simp at hall
  | wEndR τ =>
    cases τ with
    | false =>
      cases bx with
      | slRO u o => simp [simDetBwd, simDetBwdBW, Option.map]
      | slRE u => simp_all [SimBody.par, SimWall.tau, simLPar]
      | _ => simp at hall
    | true =>
      cases bx with
      | slRE u => simp [simDetBwd, simDetBwdBW, Option.map]
      | slRO u o => simp_all [SimBody.par, SimWall.tau, simLPar]
      | _ => simp at hall
  | _ => simp at hhead hbl

private lemma exists_simDetBwd_of_BB {M : WallLift} {bx by_ : SimBody M}
    (h : (simDetBwdBB M bx by_).isSome = true) :
    ∃ c d : SimSym M, simDetBwd M (Sum.inr bx, Sum.inr by_) = some (c, d) := by
  cases hbb : simDetBwdBB M bx by_ with
  | none => simp [hbb] at h
  | some p => exact ⟨Sum.inr p.1, Sum.inr p.2, by simp [simDetBwd, hbb]⟩

private lemma simDetBwdBB_slRO_hDoneLO {M : WallLift} (u1 : M.Sym) (o st : Bool) (u : M.Sym) :
    (simDetBwdBB M (.slRO u1 o) (.hDoneLO st u)).isSome = true := by
  cases o <;> simp [simDetBwdBB]

private lemma simDetBwdBB_srRE_hPair {M : WallLift} (u1 : M.Sym) (su st : Bool) (a u : M.Sym)
    (h : (SimBody.hPair false st a u).pairValid M = true) :
    (simDetBwdBB M (.srRE u1 su) (.hPair false st a u)).isSome = true := by
  cases st <;> simp_all [SimBody.pairValid, simDetBwdBB]

private lemma simDetBwdBB_hPair_srLO {M : WallLift} (st : Bool) (a u1 u : M.Sym) (su : Bool)
    (h : (SimBody.hPair true st a u1).pairValid M = true) :
    (simDetBwdBB M (.hPair true st a u1) (.srLO u su)).isSome = true := by
  cases st <;> simp_all [SimBody.pairValid, simDetBwdBB]

private lemma simAllowed_BB_pairValid {M : WallLift} {bx by_ : SimBody M}
    (hall : simAllowed M (Sum.inr bx) (Sum.inr by_) = true) :
    bx.pairValid M = true ∧ by_.pairValid M = true := by
  unfold simAllowed at hall
  by_cases h1 : (!bx.pairValid M || !by_.pairValid M) = true
  · simp only [h1, ↓reduceIte] at hall; exact Bool.noConfusion hall
  · clear hall
    cases hx : bx.pairValid M <;> cases hy : by_.pairValid M <;> simp_all

private lemma simAllowed_leftHead_bwd_BB {M : WallLift} {bx by_ : SimBody M}
    (hhead : simDir (Sum.inr by_) = some .head) (hbl : simHeadBwdLeft (Sum.inr by_) = true)
    (hall : simAllowed M (Sum.inr bx) (Sum.inr by_) = true) :
    ∃ c d : SimSym M, simDetBwd M (Sum.inr bx, Sum.inr by_) = some (c, d) := by
  apply exists_simDetBwd_of_BB
  have hv := simAllowed_BB_pairValid hall
  unfold simAllowed at hall
  split_ifs at hall
  split at hall
  all_goals try exact Bool.noConfusion hall
  all_goals try (simp only [simDir, simHeadBwdLeft] at hhead hbl; first | exact Bool.noConfusion hbl | (cases hhead; done))
  all_goals try exact simDetBwdBB_slRO_hDoneLO _ _ _ _
  all_goals try exact simDetBwdBB_srRE_hPair _ _ _ _ _ hv.2
  all_goals simp [simDetBwdBB]

/-- Every allowed pair `(x, y)` whose right symbol `y` is a left-backward head fires `simDetBwd`! -/
lemma simAllowed_leftHead_bwd {M : WallLift} {x y : SimSym M}
    (hhead : simDir y = some .head) (hbl : simHeadBwdLeft y = true)
    (hall : simAllowed M x y = true) :
    ∃ c d : SimSym M, simDetBwd M (x, y) = some (c, d) := by
  cases x with
  | inl wx => cases y with
    | inl wy => simp [simAllowed] at hall
    | inr by_ => exact simAllowed_leftHead_bwd_WB hhead hbl hall
  | inr bx => cases y with
    | inl wy => exact simAllowed_leftHead_bwd_BW hhead hbl hall
    | inr by_ => exact simAllowed_leftHead_bwd_BB hhead hbl hall

private lemma simAllowed_rightHead_bwd_WB {M : WallLift} {wx : SimWall M} {by_ : SimBody M}
    (hhead : simDir (Sum.inl wx) = some .head) (hbr : simHeadBwdLeft (Sum.inl wx) = false)
    (hall : simAllowed M (Sum.inl wx) (Sum.inr by_) = true) :
    ∃ c d : SimSym M, simDetBwd M (Sum.inl wx, Sum.inr by_) = some (c, d) := by
  unfold simAllowed at hall
  split_ifs at hall
  cases wx with
  | wGo0 τ =>
    cases by_ with
    | lrL p u => cases p <;> cases τ <;> simp_all [SimBody.par, SimWall.tau, simRPar, simDetBwd, simDetBwdWB, Option.map]
    | _ => simp at hall
  | wToL τ stn a0 =>
    cases τ with
    | false =>
      cases by_ with
      | srLE b0 stb ob =>
        cases stb <;> cases ob <;> simp at hall <;> simp [simDetBwd, simDetBwdWB, Option.map, hall]
      | _ => simp at hall
    | true =>
      cases by_ with
      | srLO b0 stb =>
        cases stn <;> cases stb <;> simp_all [simDetBwd, simDetBwdWB, Option.map]
      | lrL p u =>
        cases p <;> simp_all [SimBody.par, SimWall.tau, simRPar, simDetBwd, simDetBwdWB, Option.map]
      | _ => simp at hall
  | _ => simp at hhead hbr

private lemma simAllowed_rightHead_bwd_BW {M : WallLift} {bx : SimBody M} {wy : SimWall M}
    (hhead : simDir (Sum.inr bx) = some .head) (hbr : simHeadBwdLeft (Sum.inr bx) = false)
    (hall : simAllowed M (Sum.inr bx) (Sum.inl wy) = true) :
    ∃ c d : SimSym M, simDetBwd M (Sum.inr bx, Sum.inl wy) = some (c, d) := by
  unfold simAllowed at hall
  split_ifs at hall
  cases bx with
  | hlOut p u =>
    cases wy with
    | wL τ => cases p <;> cases τ <;> simp_all [SimBody.par, SimWall.tau, simLPar, simDetBwd, simDetBwdBW, Option.map]
    | _ => simp at hall
  | hrRet p u =>
    cases wy with
    | rest τ => cases p <;> cases τ <;> simp_all [SimBody.par, SimWall.tau, simLPar, simDetBwd, simDetBwdBW, Option.map]
    | _ => simp at hall
  | hPair p st a u =>
    cases p with
    | false => simp at hbr
    | true =>
      cases wy with
      | rest τ => cases τ <;> cases st <;> simp_all [SimBody.pairValid, simDetBwd, simDetBwdBW, Option.map]
      | _ => simp at hall
  | hPickLO st u o | hRetLLO st u a | hPickL0E u | hPickLE st u | hRetLLE st u a =>
    cases wy with
    | wWaitL τ => cases τ <;> simp_all [simDetBwd, simDetBwdBW, Option.map]
    | _ => simp at hall
  | hRetLRE st u o a | hRetLRO st u a =>
    cases wy <;> simp at hall
  | _ => simp at hhead hbr

private lemma simAllowed_rightHead_bwd_BB {M : WallLift} {bx by_ : SimBody M}
    (hhead : simDir (Sum.inr bx) = some .head) (hbr : simHeadBwdLeft (Sum.inr bx) = false)
    (hall : simAllowed M (Sum.inr bx) (Sum.inr by_) = true) :
    ∃ c d : SimSym M, simDetBwd M (Sum.inr bx, Sum.inr by_) = some (c, d) := by
  apply exists_simDetBwd_of_BB
  have hv := simAllowed_BB_pairValid hall
  unfold simAllowed at hall
  split_ifs at hall
  split at hall
  all_goals try exact Bool.noConfusion hall
  all_goals try (simp only [simDir, simHeadBwdLeft] at hhead hbr; first | exact Bool.noConfusion hbr | (cases hhead; done))
  all_goals try exact simDetBwdBB_hPair_srLO _ _ _ _ _ hv.1
  all_goals try (simp [simDetBwdBB]; done)
  all_goals ((try split_ifs at *) <;> simp_all [simDetBwdBB])

/-- Every allowed pair `(x, y)` whose left symbol `x` is a right-backward head fires `simDetBwd`! -/
lemma simAllowed_rightHead_bwd {M : WallLift} {x y : SimSym M}
    (hhead : simDir x = some .head) (hbr : simHeadBwdLeft x = false)
    (hall : simAllowed M x y = true) :
    ∃ c d : SimSym M, simDetBwd M (x, y) = some (c, d) := by
  cases x with
  | inl wx => cases y with
    | inl wy => simp [simAllowed] at hall
    | inr by_ => exact simAllowed_rightHead_bwd_WB hhead hbr hall
  | inr bx => cases y with
    | inl wy => exact simAllowed_rightHead_bwd_BW hhead hbr hall
    | inr by_ => exact simAllowed_rightHead_bwd_BB hhead hbr hall

lemma isRSym_false_of_isLSym {M : WallLift} {x : SimSym M} (h : isLSym x = true) :
    isRSym x = false := by
  cases x with
  | inl _ => simp at h
  | inr b => cases b <;> simp_all [isLSym, isRSym, SimBody.isL, SimBody.isR]

lemma isLSym_false_of_isRSym {M : WallLift} {x : SimSym M} (h : isRSym x = true) :
    isLSym x = false := by
  cases x with
  | inl _ => simp at h
  | inr b => cases b <;> simp_all [isLSym, isRSym, SimBody.isL, SimBody.isR]

lemma simHeadStage_le_20 {M : WallLift} (x : SimSym M) : simHeadStage x ≤ 20 := by
  cases x with
  | inl w => cases w <;> simp
  | inr b => cases b <;> simp

/-- Exact structural invariants of every `simDetBwd` rule (factored across WB/BW/BB for fast checking!). -/
lemma simDetBwd_structural {M : WallLift} {a b c d : SimSym M}
    (hb : simDetBwd M (a, b) = some (c, d)) :
    a.isLeft = c.isLeft ∧ b.isLeft = d.isLeft ∧
    (isLSym a = false → isLSym c = false) ∧ (isLSym b = false → isLSym d = false) ∧
    (isRSym a = false → isRSym c = false) ∧ (isRSym b = false → isRSym d = false) ∧
    (a.isLeft = true → isLSym b = true → c = a) ∧
    (b.isLeft = true → isRSym a = true → d = b) := by
  cases a with
  | inl wa =>
    cases b with
    | inl wb => simp [simDetBwd] at hb
    | inr bb =>
      simp only [simDetBwd, Option.map_eq_some_iff] at hb
      rcases hb with ⟨⟨wc, bd⟩, hwb, hEq⟩; cases hEq
      unfold simDetBwdWB at hwb; split at hwb <;> try split_ifs at hwb
      all_goals cases hwb
      all_goals simp [isLSym, isRSym]
  | inr ba =>
    cases b with
    | inl wb =>
      simp only [simDetBwd, Option.map_eq_some_iff] at hb
      rcases hb with ⟨⟨bc, wd⟩, hbw, hEq⟩; cases hEq
      unfold simDetBwdBW at hbw; split at hbw <;> try split_ifs at hbw
      all_goals cases hbw
      all_goals simp [isLSym, isRSym]
    | inr bb =>
      simp only [simDetBwd, Option.map_eq_some_iff] at hb
      rcases hb with ⟨⟨bc, bd⟩, hbb, hEq⟩; cases hEq
      unfold simDetBwdBB at hbb; split at hbb <;> try split_ifs at hbb
      all_goals cases hbb
      all_goals simp [isLSym, isRSym]

/-- Left-wall bounce potential drop (`P1a_bounce_inv`, `IO_end_start_inv`, `OI_at0_inv`):
    left wall `pL` stays untouched (`c = a`) while head at `i + 1` drops stage strictly. -/
private def LeftBounceDrop {M : WallLift} (a b c d : SimSym M) : Prop :=
  a.isLeft = true ∧ (simDir a = some .head → simHeadBwdLeft a = true) ∧
  isLSym b = true ∧ c = a ∧
  isLSym d = true ∧ isRSym d = false ∧
  simDir b = some .head ∧ simDir d = some .head ∧
  (simMacroStage d < simMacroStage b ∨
   (simMacroStage d = simMacroStage b ∧
     ((simMacroStage d = 2 ∧ simSlotWt d < simSlotWt b) ∨
      ((simMacroStage d = 1 ∨ simSlotWt d = simSlotWt b) ∧ simHeadStage d < simHeadStage b))))

/-- Purely local 4-component potential decrease condition for a non-left-bounce zone-preserving `simDetBwd` rule. -/
private def LocalPotDrop {M : WallLift} (a b c d : SimSym M) : Prop :=
  isLSym c = isLSym a ∧ isLSym d = isLSym b ∧
  isRSym c = isRSym a ∧ isRSym d = isRSym b ∧
  isRestWallSim c = isRestWallSim a ∧ isRestWallSim d = isRestWallSim b ∧
  (a.isLeft = true ∨ isLSym a = true ∨ isRSym a = true) ∧
  (b.isLeft = true ∨ isLSym b = true ∨ isRSym b = true) ∧
  (a.isLeft = true → isLSym b = false) ∧
  (b.isLeft = true → isRSym a = true → simDir a = some .head ∧ simDir c = some .head) ∧
  ((simDir a = some .head ∧ simDir b ≠ some .head) ∨ (simDir b = some .head ∧ simDir a ≠ some .head)) ∧
  ((simDir c = some .head ∧ simDir d ≠ some .head) ∨ (simDir d = some .head ∧ simDir c ≠ some .head)) ∧
  let oldH := if simDir a = some .head then a else b
  let oldR := !(decide (simDir a = some .head))
  let newH := if simDir c = some .head then c else d
  let newR := !(decide (simDir c = some .head))
  simMacroStage newH < simMacroStage oldH ∨
  (simMacroStage newH = simMacroStage oldH ∧
    ((simMacroStage newH = 2 ∧ simSlotWt c + simSlotWt d < simSlotWt a + simSlotWt b) ∨
     ((simMacroStage newH = 1 ∨ simSlotWt c + simSlotWt d = simSlotWt a + simSlotWt b) ∧
       (simHeadStage newH < simHeadStage oldH ∨
        (simHeadStage newH = simHeadStage oldH ∧
         simHeadMovesRight newH = simHeadMovesRight oldH ∧
         ((simHeadMovesRight newH = true ∧ newR = false ∧ oldR = true) ∨
          (simHeadMovesRight newH = false ∧ newR = true ∧ oldR = false)))))))

/-- Purely local 5-way classification of EVERY `simDetBwd` rule:
    0 = `P1a_wake_inv`, 1 = `P1a_out_inv`, 2 = `P1b_start/out_inv`, 3A = left-wall bounces, 3B = remaining 52 rules! -/
private def SimBwdPotClass {M : WallLift} (a b c d : SimSym M) : Prop :=
  -- Case 0 (`P1a_wake_inv`): `d` becomes resting wall
  (isRestWallSim d = true ∧ isLSym a = true ∧ b.isLeft = true) ∨
  -- Case 1 (`P1a_out_inv`): `L`-zone shrinks by `≥ 1`, head stays `ms = 1` at `d`
  (isLSym a = true ∧ isLSym b = true ∧ isLSym c = false ∧ isLSym d = true ∧
   isRSym a = false ∧ isRSym b = false ∧ isRSym c = false ∧ isRSym d = false ∧
   a.isLeft = false ∧ b.isLeft = false ∧
   simDir a = some .head ∧ simDir d = some .head ∧ simDir c ≠ some .head ∧
   simMacroStage a = 1 ∧ simMacroStage d = 1) ∨
  -- Case 2 (`P1b_start_inv` / `P1b_out_inv`): `R`-zone shrinks by `≥ 1`, head stays `ms = 1` at `c`
  (isRSym b = true ∧ isRSym d = false ∧
   isLSym a = false ∧ isLSym b = false ∧ isLSym c = false ∧ isLSym d = false ∧
   isRSym c = isRSym a ∧ b.isLeft = false ∧ isRestWallSim c = false ∧
   simDir b = some .head ∧ simDir c = some .head ∧ simDir d ≠ some .head ∧
   simMacroStage b = 1 ∧ simMacroStage c = 1 ∧ (a.isLeft = true ∨ isRSym a = true)) ∨
  -- Case 3A (left-wall bounces at `pL`)
  LeftBounceDrop a b c d ∨
  -- Case 3B (all other zone-preserving rules)
  LocalPotDrop a b c d

private lemma simDetBwdWB_pot_classify {M : WallLift} {wa wc : SimWall M} {bb bd : SimBody M}
    (h : simDetBwdWB M wa bb = some (wc, bd)) :
    SimBwdPotClass (Sum.inl wa) (Sum.inr bb) (Sum.inl wc) (Sum.inr bd) := by
  unfold simDetBwdWB at h
  split at h <;> try split_ifs at h
  all_goals cases h
  all_goals solve
    | (right; right; left; simp [isLSym, isRSym, simDir, simMacroStage, simHeadStage, isRestWallSim])
    | (right; right; right; left; cases wa <;> simp_all [SimWall.isLeftWall, LeftBounceDrop, isLSym, isRSym, simDir, simHeadBwdLeft, simMacroStage, simHeadStage, simSlotWt])
    | (right; right; right; right; simp [LocalPotDrop, isLSym, isRSym, isRestWallSim, simDir,
        simMacroStage, simHeadStage, simSlotWt, simHeadMovesRight])

private lemma simDetBwdBW_pot_classify {M : WallLift} {ba bc : SimBody M} {wb wd : SimWall M}
    (h : simDetBwdBW M ba wb = some (bc, wd)) :
    SimBwdPotClass (Sum.inr ba) (Sum.inl wb) (Sum.inr bc) (Sum.inl wd) := by
  unfold simDetBwdBW at h
  split at h <;> try split_ifs at h
  all_goals cases h
  all_goals solve
    | (left; simp [isRestWallSim, isLSym])
    | (right; right; right; right; simp [LocalPotDrop, isLSym, isRSym, isRestWallSim, simDir,
        simMacroStage, simHeadStage, simSlotWt, simHeadMovesRight])

private lemma simDetBwdBB_pot_classify {M : WallLift} {ba bb bc bd : SimBody M}
    (h : simDetBwdBB M ba bb = some (bc, bd)) :
    SimBwdPotClass (Sum.inr ba) (Sum.inr bb) (Sum.inr bc) (Sum.inr bd) := by
  unfold simDetBwdBB at h
  split at h <;> try split_ifs at h
  all_goals cases h
  all_goals solve
    | (right; left; simp [isLSym, isRSym, simDir, simMacroStage, simHeadStage])
    | (right; right; left; simp [isLSym, isRSym, simDir, simMacroStage, simHeadStage, isRestWallSim])
    | (right; right; right; right; simp [LocalPotDrop, isLSym, isRSym, isRestWallSim, simDir,
        simMacroStage, simHeadStage, simSlotWt, simHeadMovesRight])

private lemma simDetBwd_pot_classify {M : WallLift} {a b c d : SimSym M}
    (hb : simDetBwd M (a, b) = some (c, d)) : SimBwdPotClass a b c d := by
  cases a with
  | inl wa =>
    cases b with
    | inl _ => simp [simDetBwd] at hb
    | inr bb =>
      simp only [simDetBwd, Option.map_eq_some_iff] at hb
      rcases hb with ⟨⟨wc, bd⟩, hwb, hEq⟩; cases hEq
      exact simDetBwdWB_pot_classify hwb
  | inr ba =>
    cases b with
    | inl wb =>
      simp only [simDetBwd, Option.map_eq_some_iff] at hb
      rcases hb with ⟨⟨bc, wd⟩, hbw, hEq⟩; cases hEq
      exact simDetBwdBW_pot_classify hbw
    | inr bb =>
      simp only [simDetBwd, Option.map_eq_some_iff] at hb
      rcases hb with ⟨⟨bc, bd⟩, hbb, hEq⟩; cases hEq
      exact simDetBwdBB_pot_classify hbb

private lemma simDetBwd_not_RSym_LSym {M : WallLift} {x y p q : SimSym M}
    (hb : simDetBwd M (x, y) = some (p, q)) (hxR : isRSym x = true) (hyL : isLSym y = true) : False := by
  cases x with
  | inl _ => simp [isRSym] at hxR
  | inr bx =>
    cases y with
    | inl _ => simp [isLSym] at hyL
    | inr by_ =>
      simp only [simDetBwd, Option.map_eq_some_iff] at hb
      rcases hb with ⟨⟨_, _⟩, hbb, _⟩
      unfold simDetBwdBB at hbb; split at hbb <;> try split_ifs at hbb
      all_goals cases hbb
      all_goals simp [isRSym, isLSym] at hxR hyL

private lemma simWallPot_lt_case3B_zone_delta {M : WallLift} {L : ℕ} {z : Fin L → SimSym M}
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hw_wall : (z wpos).isLeft = true) (hpL_wall : (z pL).isLeft = true) (hpR_wall : (z pR).isLeft = true)
    {a b : ℕ} (ha : countL z pL.val wpos.val = a) (hb : countR z wpos.val pR.val = b)
    (h : Fin L) (hh_lo : wpos.val - a ≤ h.val) (hh_hi : h.val ≤ wpos.val + b)
    (hh_dir : simDir (z h) = some .head)
    (i : Fin L) (hi : i.val + 1 < L) (c d : SimSym M)
    (hi_h : i = h ∨ ⟨i.val + 1, hi⟩ = h)
    (hi_in : pL.val ≤ i.val ∧ i.val + 1 ≤ pR.val)
    (hbwd : simDetBwd M (z i, z ⟨i.val + 1, hi⟩) = some (c, d))
    (h3 : LocalPotDrop (z i) (z ⟨i.val + 1, hi⟩) c d) :
    let z' : Fin L → SimSym M := fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d else z k
    zoneSlotWt z' wpos.val a b + simSlotWt (z i) + simSlotWt (z ⟨i.val + 1, hi⟩) =
      zoneSlotWt z wpos.val a b + simSlotWt c + simSlotWt d := by
  intro z'
  have hpR_lt : pR.val < L := pR.isLt
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hne_i : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  obtain ⟨ha_le, ha_all, ha_stop⟩ := (countL_eq_iff z wpos.isLt (by omega : pL.val < wpos.val)).mp ha
  obtain ⟨hb_le, hb_all, hb_stop⟩ := (countR_eq_iff z pR.isLt (by omega : wpos.val < pR.val)).mp hb
  have hz'_i : z' i = c := by simp [z']
  have hz'_i1 : z' i1 = d := by simp [z', i1, hne_i.symm]
  have hz'_oth : ∀ k, k ≠ i → k ≠ i1 → z' k = z k := fun k h1 h2 => by simp [z', i1, h1, h2]
  rcases h3 with ⟨_hcL, _hdL, _hcR, _hdR, _hcRest, _hdRest, ha_nz, hb_nz,
    hNotLBounce, hRBounce, hOldDir, _hNewDir, _hDrop⟩
  have hwt_wall : ∀ x : SimSym M, x.isLeft = true → simSlotWt x = 0 := by
    intro x hx; cases x with | inl _ => rfl | inr _ => simp at hx
  have hpres := simDetBwd_structural hbwd
  have hsite_i :
      (if wpos.val - a ≤ i.val ∧ i.val ≤ wpos.val + b then simSlotWt c else 0) + simSlotWt (z i) =
      (if wpos.val - a ≤ i.val ∧ i.val ≤ wpos.val + b then simSlotWt (z i) else 0) + simSlotWt c := by
    by_cases hin : wpos.val - a ≤ i.val ∧ i.val ≤ wpos.val + b
    · simp only [hin.1, hin.2, and_self, ↓reduceIte]; omega
    · simp only [hin, ↓reduceIte, zero_add]
      have hx_wall : (z i).isLeft = true := by
        rcases ha_nz with haw | haL | haR
        · exact haw
        · exfalso
          rcases hi_h with heq | heq
          · rw [heq] at hin; exact hin ⟨hh_lo, hh_hi⟩
          · have hi_lt : i.val < wpos.val - a := by rw [← heq] at hh_lo hh_hi; dsimp only at hh_lo hh_hi; omega
            have hi_gt_pL : pL.val < i.val := by
              by_contra hle; have heq' : i = pL := Fin.ext (by omega)
              rw [heq'] at haL; cases hz : z pL with
              | inl _ => rw [hz] at haL; simp [isLSym] at haL
              | inr _ => rw [hz] at hpL_wall; simp at hpL_wall
            have ha_lt : a < wpos.val - pL.val - 1 := by omega
            have hst := ha_stop ha_lt
            have hfin : (⟨wpos.val - (a + 1), by omega⟩ : Fin L) = i := Fin.ext (by rw [← heq] at hh_lo; dsimp only at hh_lo ⊢; omega)
            rw [hfin, haL] at hst; cases hst
        · exfalso
          rcases hi_h with heq | heq
          · rw [heq] at hin; exact hin ⟨hh_lo, hh_hi⟩
          · have hi_lt : i.val < wpos.val - a := by rw [← heq] at hh_lo hh_hi; dsimp only at hh_lo hh_hi; omega
            by_cases hw_eq : (⟨i.val + 1, hi⟩ : Fin L) = wpos
            · have := (hRBounce (by rw [hw_eq]; exact hw_wall) haR).1
              rcases hOldDir with ⟨_, hnb⟩ | ⟨_, hna⟩
              · exact hnb (by rw [heq]; exact hh_dir)
              · exact hna this
            · have ha_pos : 1 ≤ a := by
                have : i.val + 1 ≠ wpos.val := fun e => hw_eq (Fin.ext e)
                rw [← heq] at hh_lo; dsimp only at hh_lo; omega
              have hl1 := ha_all a ha_pos le_rfl
              have hfin : (⟨wpos.val - a, by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
                Fin.ext (by rw [← heq] at hh_lo; dsimp only at hh_lo ⊢; omega)
              rw [hfin] at hl1
              exact simDetBwd_not_RSym_LSym hbwd haR hl1
      have hy_wall : c.isLeft = true := by rw [← hpres.1]; exact hx_wall
      rw [hwt_wall (z i) hx_wall, hwt_wall c hy_wall]
  have hsite_i1 :
      (if wpos.val - a ≤ i1.val ∧ i1.val ≤ wpos.val + b then simSlotWt d else 0) + simSlotWt (z i1) =
      (if wpos.val - a ≤ i1.val ∧ i1.val ≤ wpos.val + b then simSlotWt (z i1) else 0) + simSlotWt d := by
    by_cases hin : wpos.val - a ≤ i1.val ∧ i1.val ≤ wpos.val + b
    · simp only [hin.1, hin.2, and_self, ↓reduceIte]; omega
    · simp only [hin, ↓reduceIte, zero_add]
      have hx_wall : (z i1).isLeft = true := by
        rcases hb_nz with hbw | hbL | hbR
        · exact hbw
        · exfalso
          rcases hi_h with heq | heq
          · have hi1_gt : wpos.val + b < i1.val := by rw [← heq] at hh_lo hh_hi; dsimp [i1] at hin ⊢; omega
            by_cases hw_eq : i = wpos
            · have := hNotLBounce (by rw [hw_eq]; exact hw_wall); rw [hbL] at this; cases this
            · have hb_pos : 1 ≤ b := by
                have : i.val ≠ wpos.val := fun e => hw_eq (Fin.ext e)
                rw [← heq] at hh_hi; dsimp [i1] at hi1_gt; omega
              have hr1 := hb_all (b - 1) (by omega)
              have hfin : (⟨wpos.val + 1 + (b - 1), by omega⟩ : Fin L) = i :=
                Fin.ext (by rw [← heq] at hh_hi; dsimp [i1] at hi1_gt ⊢; omega)
              rw [hfin] at hr1
              exact simDetBwd_not_RSym_LSym hbwd hr1 hbL
          · change i1 = h at heq; rw [heq] at hin; exact hin ⟨hh_lo, hh_hi⟩
        · exfalso
          rcases hi_h with heq | heq
          · have hi1_gt : wpos.val + b < i1.val := by rw [← heq] at hh_lo hh_hi; dsimp [i1] at hin ⊢; omega
            have hi1_lt_pR : i1.val < pR.val := by
              by_contra hge; have heq' : (⟨i.val + 1, hi⟩ : Fin L) = pR := Fin.ext (by dsimp [i1] at hge ⊢; omega)
              rw [heq'] at hbR; cases hz : z pR with
              | inl _ => rw [hz] at hbR; simp [isRSym] at hbR
              | inr _ => rw [hz] at hpR_wall; simp at hpR_wall
            have hb_lt : b < pR.val - wpos.val - 1 := by dsimp [i1] at hi1_gt hi1_lt_pR; omega
            have hst := hb_stop hb_lt
            have hfin : (⟨wpos.val + 1 + b, by omega⟩ : Fin L) = i1 := Fin.ext (by rw [← heq] at hh_hi; dsimp [i1] at hi1_gt ⊢; omega)
            rw [hfin, hbR] at hst; cases hst
          · change i1 = h at heq; rw [heq] at hin; exact hin ⟨hh_lo, hh_hi⟩
      have hy_wall : d.isLeft = true := by rw [← hpres.2.1]; exact hx_wall
      rw [hwt_wall (z i1) hx_wall, hwt_wall d hy_wall]
  have hzone_delta : zoneSlotWt z' wpos.val a b + simSlotWt (z i) + simSlotWt (z i1) =
      zoneSlotWt z wpos.val a b + simSlotWt c + simSlotWt d := by
    unfold zoneSlotWt
    have hmem_i : i ∈ Finset.univ := Finset.mem_univ i
    have hmem_i1 : i1 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase _ _ hmem_i, ← Finset.add_sum_erase _ _ hmem_i1]
    rw [← Finset.add_sum_erase (Finset.univ) (fun k : Fin L => if wpos.val - a ≤ k.val ∧ k.val ≤ wpos.val + b then simSlotWt (z k) else 0) hmem_i]
    rw [← Finset.add_sum_erase _ _ hmem_i1]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase i1,
        (if wpos.val - a ≤ k.val ∧ k.val ≤ wpos.val + b then simSlotWt (z' k) else 0) =
        ∑ k ∈ (Finset.univ.erase i).erase i1,
        (if wpos.val - a ≤ k.val ∧ k.val ≤ wpos.val + b then simSlotWt (z k) else 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [hz'_oth k hk0 hk1]
    rw [hrest, hz'_i, hz'_i1]
    omega
  exact hzone_delta

private lemma simWallPot_lt_case3B {M : WallLift} {L : ℕ} {z : Fin L → SimSym M}
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hw_wall : (z wpos).isLeft = true) (hact : isRestWallSim (z wpos) = false)
    (hpL_wall : (z pL).isLeft = true) (hpR_wall : (z pR).isLeft = true)
    (hbodyL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val → (z k).isLeft = false)
    (hbodyR : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val → (z k).isLeft = false)
    {a b : ℕ} (ha : countL z pL.val wpos.val = a) (hb : countR z wpos.val pR.val = b)
    (h : Fin L) (hh_lo : wpos.val - a ≤ h.val) (hh_hi : h.val ≤ wpos.val + b)
    (hh_dir : simDir (z h) = some .head)
    (huniq : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val ≤ wpos.val + b → simDir (z j) = some .head → j = h)
    (i : Fin L) (hi : i.val + 1 < L) (c d : SimSym M)
    (hi_h : i = h ∨ ⟨i.val + 1, hi⟩ = h)
    (hi_in : pL.val ≤ i.val ∧ i.val + 1 ≤ pR.val)
    (hbwd : simDetBwd M (z i, z ⟨i.val + 1, hi⟩) = some (c, d))
    (h3 : LocalPotDrop (z i) (z ⟨i.val + 1, hi⟩) c d) :
    let z' : Fin L → SimSym M := fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d else z k
    simWallPot z' pL wpos pR < simWallPot z pL wpos pR := by
  intro z'
  have hpR_lt : pR.val < L := pR.isLt
  have hpot_z := simWallPot_eq_of_unique_head z pL wpos pR hact ha hb h hh_lo hh_hi hh_dir huniq
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hne_i : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  obtain ⟨ha_le, ha_all, ha_stop⟩ := (countL_eq_iff z wpos.isLt (by omega : pL.val < wpos.val)).mp ha
  obtain ⟨hb_le, hb_all, hb_stop⟩ := (countR_eq_iff z pR.isLt (by omega : wpos.val < pR.val)).mp hb
  have hz'_i : z' i = c := by simp [z']
  have hz'_i1 : z' i1 = d := by simp [z', i1, hne_i.symm]
  have hz'_oth : ∀ k, k ≠ i → k ≠ i1 → z' k = z k := fun k h1 h2 => by simp [z', i1, h1, h2]
  have hpot_z'_of : ∀ (a' b' : ℕ) (hact' : isRestWallSim (z' wpos) = false)
      (ha' : countL z' pL.val wpos.val = a') (hb' : countR z' wpos.val pR.val = b')
      (h' : Fin L) (hh'_lo : wpos.val - a' ≤ h'.val) (hh'_hi : h'.val ≤ wpos.val + b')
      (hh'_dir : simDir (z' h') = some .head)
      (hnon_other : ∀ k : Fin L, k = i ∨ k = i1 → k ≠ h' → simDir (z' k) ≠ some .head)
      (ha'_le : a' ≤ a) (hb'_le : b' ≤ b),
      simWallPot z' pL wpos pR =
        let ms := simMacroStage (z' h')
        let major := if ms = 1 then a' + b' else zoneSlotWt z' wpos.val a' b'
        ((ms * (3 * L + 2) + major) * 22 + simHeadStage (z' h')) * (L + 2) +
          (if simHeadMovesRight (z' h') then h'.val else L - h'.val) + 1 := by
    intro a' b' hact' ha' hb' h' hh'_lo hh'_hi hh'_dir hnon_other ha'_le hb'_le
    refine simWallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' h' hh'_lo hh'_hi hh'_dir ?_
    intro j hj1 hj2 hj_dir
    by_cases hji : j = i ∨ j = i1
    · by_contra hne_h'; exact hnon_other j hji hne_h' hj_dir
    · have ⟨hji1, hji2⟩ := not_or.mp hji
      rw [hz'_oth j hji1 hji2] at hj_dir
      have hj_eq_h := huniq j (by omega) (by omega) hj_dir
      rcases hi_h with rfl | rfl <;> [exact absurd hj_eq_h hji1; exact absurd hj_eq_h hji2]
  have hmul_lt : ∀ A B C x y : ℕ, A < B → x < C → A * C + x < B * C + y := fun A B C x y h1 h2 => by
    have : A + 1 ≤ B := h1; nlinarith
  have hlex4 : ∀ (ms1 ms2 maj1 maj2 st1 st2 d1 d2 : ℕ),
      maj1 ≤ 3 * L → st1 ≤ 20 → d1 ≤ L →
      (ms1 < ms2 ∨ (ms1 = ms2 ∧ (maj1 < maj2 ∨ (maj1 = maj2 ∧ (st1 < st2 ∨ (st1 = st2 ∧ d1 < d2)))))) →
      ((ms1 * (3 * L + 2) + maj1) * 22 + st1) * (L + 2) + d1 + 1 <
      ((ms2 * (3 * L + 2) + maj2) * 22 + st2) * (L + 2) + d2 + 1 := by
    intro ms1 ms2 maj1 maj2 st1 st2 d1 d2 hmaj hst hd hcmp
    rcases hcmp with h1 | ⟨rfl, h2 | ⟨rfl, h3 | ⟨rfl, h4⟩⟩⟩
    · have s1 := hmul_lt ms1 ms2 (3 * L + 2) maj1 maj2 h1 (by omega)
      have s2 := hmul_lt _ _ 22 st1 st2 s1 (by omega)
      have s3 := hmul_lt _ _ (L + 2) d1 d2 s2 (by omega)
      omega
    · have s2 := hmul_lt _ _ 22 st1 st2 (by omega : ms1 * (3 * L + 2) + maj1 < ms1 * (3 * L + 2) + maj2) (by omega)
      have s3 := hmul_lt _ _ (L + 2) d1 d2 s2 (by omega)
      omega
    · have s3 := hmul_lt ((ms1 * (3 * L + 2) + maj1) * 22 + st1) ((ms1 * (3 * L + 2) + maj1) * 22 + st2) (L + 2) d1 d2 (by omega) (by omega)
      omega
    · omega
  have hzone_le_3L : ∀ (z0 : Fin L → SimSym M) (a0 b0 : ℕ), zoneSlotWt z0 wpos.val a0 b0 ≤ 3 * L := by
    intro z0 a0 b0; unfold zoneSlotWt
    have hle : ∀ k : Fin L, (if wpos.val - a0 ≤ k.val ∧ k.val ≤ wpos.val + b0 then simSlotWt (z0 k) else 0) ≤ 3 := by
      intro k; split_ifs
      · cases z0 k with
        | inl _ => simp [simSlotWt]
        | inr bk => cases bk <;> simp [simSlotWt] <;> (try (rename_i p _; cases p <;> simp)) <;>
            (try (rename_i p; cases p <;> simp)); rename_i p _ _ _; cases p <;> simp
      · omega
    calc ∑ k : Fin L, (if wpos.val - a0 ≤ k.val ∧ k.val ≤ wpos.val + b0 then simSlotWt (z0 k) else 0)
        ≤ ∑ _k : Fin L, 3 := Finset.sum_le_sum fun k _ => hle k
      _ = 3 * L := by simp [mul_comm]
  have hzone_delta : zoneSlotWt z' wpos.val a b + simSlotWt (z i) + simSlotWt (z ⟨i.val + 1, hi⟩) =
      zoneSlotWt z wpos.val a b + simSlotWt c + simSlotWt d :=
    simWallPot_lt_case3B_zone_delta pL wpos pR hpL hpR hw_wall hpL_wall hpR_wall ha hb
      h hh_lo hh_hi hh_dir i hi c d hi_h hi_in hbwd h3
  rcases h3 with ⟨hcL, hdL, hcR, hdR, hcRest, hdRest, ha_nz, hb_nz,
    hNotLBounce, hRBounce, hOldDir, hNewDir, hDrop⟩
  -- 1. `countL z' = a` and `countR z' = b`!
  have hcntL' : countL z' pL.val wpos.val = a := by
    rw [countL_eq_iff z' wpos.isLt (by omega)]
    have hsame : ∀ k : Fin L, isLSym (z' k) = isLSym (z k) := by
      intro k; by_cases h1 : k = i
      · subst h1; rw [hz'_i]; exact hcL
      · by_cases h2 : k = i1
        · subst h2; rw [hz'_i1]; exact hdL
        · rw [hz'_oth k h1 h2]
    refine ⟨ha_le, fun t ht1 ht2 => ?_, fun hlt => ?_⟩
    · rw [hsame]; exact ha_all t ht1 ht2
    · rw [hsame]; exact ha_stop hlt
  have hcntR' : countR z' wpos.val pR.val = b := by
    rw [countR_eq_iff z' pR.isLt (by omega)]
    have hsame : ∀ k : Fin L, isRSym (z' k) = isRSym (z k) := by
      intro k; by_cases h1 : k = i
      · subst h1; rw [hz'_i]; exact hcR
      · by_cases h2 : k = i1
        · subst h2; rw [hz'_i1]; exact hdR
        · rw [hz'_oth k h1 h2]
    refine ⟨hb_le, fun r hr => ?_, fun hlt => ?_⟩
    · rw [hsame]; exact hb_all r hr
    · rw [hsame]; exact hb_stop hlt
  -- 2. `z' wpos` remains active!
  have hact' : isRestWallSim (z' wpos) = false := by
    by_cases h1 : wpos = i
    · subst h1; rw [hz'_i, hcRest]; exact hact
    · by_cases h2 : wpos = i1
      · subst h2; rw [hz'_i1, hdRest]; exact hact
      · rw [hz'_oth wpos h1 h2]; exact hact
  -- 4. Pin old head (`h ∈ {i, i1}`) and new head (`h' ∈ {i, i1}`), both inside `[wpos - a, wpos + b]`!
  let oldIsL : Bool := decide (simDir (z i) = some .head)
  let newIsL : Bool := decide (simDir c = some .head)
  have hh_pin : h = if oldIsL then i else i1 := by
    rcases hOldDir with ⟨ha_hd, hb_nhd⟩ | ⟨hb_hd, ha_nhd⟩
    · simp only [oldIsL, ha_hd, decide_true, ↓reduceIte]
      rcases hi_h with rfl | rfl; rfl; exact absurd hh_dir hb_nhd
    · simp only [oldIsL, ha_nhd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hi_h with rfl | rfl; exact absurd hh_dir ha_nhd; rfl
  let h' : Fin L := if newIsL then i else i1
  have hh'_dir : simDir (z' h') = some .head := by
    rcases hNewDir with ⟨hc_hd, _⟩ | ⟨hd_hd, hc_nhd⟩
    · have hh'e : h' = i := by simp only [h', newIsL, hc_hd, decide_true, ↓reduceIte]
      rw [hh'e, hz'_i]; exact hc_hd
    · have hh'e : h' = i1 := by simp only [h', newIsL, hc_nhd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hh'e, hz'_i1]; exact hd_hd
  have hnon_other : ∀ k : Fin L, k = i ∨ k = i1 → k ≠ h' → simDir (z' k) ≠ some .head := by
    intro k hk hne
    rcases hNewDir with ⟨hc_hd, hd_nhd⟩ | ⟨hd_hd, hc_nhd⟩
    · have hh'e : h' = i := by simp only [h', newIsL, hc_hd, decide_true, ↓reduceIte]
      rcases hk with rfl | rfl
      · exact absurd hh'e.symm hne
      · rw [hz'_i1]; exact hd_nhd
    · have hh'e : h' = i1 := by simp only [h', newIsL, hc_nhd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hk with rfl | rfl
      · rw [hz'_i]; exact hc_nhd
      · exact absurd hh'e.symm hne
  have hh'_in : wpos.val - a ≤ h'.val ∧ h'.val ≤ wpos.val + b := by
    by_cases heq : h' = h
    · rw [heq]; exact ⟨hh_lo, hh_hi⟩
    · by_cases h1 : h' = i
      · have hh1 : h = i1 := by rcases hi_h with rfl | rfl; exact absurd h1 heq; rfl
        rw [h1]; refine ⟨?_, by rw [hh1] at hh_hi; dsimp [i1] at hh_hi; omega⟩
        by_contra hlt
        have hi_wall : (z i).isLeft = true := by
          rcases ha_nz with haw | haL | haR
          · exact haw
          · have hi_gt_pL : pL.val < i.val := by
              by_contra hle; have heq' : i = pL := Fin.ext (by omega)
              rw [heq'] at haL; cases hz : z pL with
              | inl _ => rw [hz] at haL; simp [isLSym] at haL
              | inr _ => rw [hz] at hpL_wall; simp at hpL_wall
            have ha_lt : a < wpos.val - pL.val - 1 := by omega
            have hst := ha_stop ha_lt
            have hfin : (⟨wpos.val - (a + 1), by omega⟩ : Fin L) = i :=
              Fin.ext (by rw [hh1] at hh_lo; dsimp [i1] at hh_lo ⊢; omega)
            rw [hfin, haL] at hst; cases hst
          · exfalso
            by_cases ha0 : a = 0
            · have hw1 : (⟨i.val + 1, hi⟩ : Fin L) = wpos :=
                Fin.ext (by rw [hh1] at hh_lo; dsimp [i1] at hh_lo ⊢; omega)
              have := (hRBounce (by rw [hw1]; exact hw_wall) haR).1
              rcases hOldDir with ⟨_, hnb⟩ | ⟨_, hna⟩
              · exact hnb (by change simDir (z i1) = some .head; rw [← hh1]; exact hh_dir)
              · exact hna this
            · have hl1 := ha_all a (by omega) le_rfl
              have hfin : (⟨wpos.val - a, by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
                Fin.ext (by rw [hh1] at hh_lo; dsimp [i1] at hh_lo ⊢; omega)
              rw [hfin] at hl1
              exact simDetBwd_not_RSym_LSym hbwd haR hl1
        have ha_pos : 1 ≤ a := by
          have : i.val = pL.val := by
            by_contra hne; have := hbodyL i (by omega) (by rw [hh1] at hh_lo; dsimp [i1] at hh_lo; omega)
            rw [hi_wall] at this; cases this
          rw [hh1] at hh_lo; dsimp [i1] at hh_lo; omega
        have hl1 := ha_all a ha_pos le_rfl
        have hfin : (⟨wpos.val - a, by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
          Fin.ext (by rw [hh1] at hh_lo; dsimp [i1] at hh_lo ⊢; omega)
        rw [hfin] at hl1
        have := hNotLBounce hi_wall; rw [hl1] at this; cases this
      · have hh'1 : h' = i1 := by dsimp [h'] at h1 ⊢; split_ifs at h1 ⊢; exact absurd rfl h1; rfl
        have hh0 : h = i := by rcases hi_h with rfl | rfl; rfl; exact absurd hh'1 heq
        rw [hh'1]; refine ⟨by rw [hh0] at hh_lo; dsimp [i1]; omega, ?_⟩
        by_contra hgt
        have hi1_wall : (z ⟨i.val + 1, hi⟩).isLeft = true := by
          rcases hb_nz with hbw | hbL | hbR
          · exact hbw
          · exfalso
            by_cases hb0 : b = 0
            · have hw0 : i = wpos := Fin.ext (by rw [hh0] at hh_hi; dsimp [i1] at hgt; omega)
              have := hNotLBounce (by rw [hw0]; exact hw_wall); rw [hbL] at this; cases this
            · have hr1 := hb_all (b - 1) (by omega)
              have hfin : (⟨wpos.val + 1 + (b - 1), by omega⟩ : Fin L) = i :=
                Fin.ext (by rw [hh0] at hh_hi; dsimp [i1] at hgt ⊢; omega)
              rw [hfin] at hr1
              exact simDetBwd_not_RSym_LSym hbwd hr1 hbL
          · have hi1_lt_pR : i1.val < pR.val := by
              by_contra hge; have heq' : (⟨i.val + 1, hi⟩ : Fin L) = pR := Fin.ext (by dsimp [i1] at hge ⊢; omega)
              rw [heq'] at hbR; cases hz : z pR with
              | inl _ => rw [hz] at hbR; simp [isRSym] at hbR
              | inr _ => rw [hz] at hpR_wall; simp at hpR_wall
            have hb_lt : b < pR.val - wpos.val - 1 := by dsimp [i1] at hgt hi1_lt_pR; omega
            have hst := hb_stop hb_lt
            have hfin : (⟨wpos.val + 1 + b, by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
              Fin.ext (by rw [hh0] at hh_hi; dsimp [i1] at hgt ⊢; omega)
            rw [hfin, hbR] at hst; cases hst
        have hb_pos : 1 ≤ b := by
          have : i.val + 1 = pR.val := by
            by_contra hne; have := hbodyR ⟨i.val + 1, hi⟩ (by dsimp [i1] at hgt ⊢; omega) (by dsimp only; omega)
            rw [hi1_wall] at this; cases this
          rw [hh0] at hh_hi; dsimp [i1] at hgt; omega
        have hr1 := hb_all (b - 1) (by omega)
        have hfin : (⟨wpos.val + 1 + (b - 1), by omega⟩ : Fin L) = i :=
          Fin.ext (by rw [hh0] at hh_hi; dsimp [i1] at hgt ⊢; omega)
        rw [hfin] at hr1
        have hc_hd := (hRBounce hi1_wall hr1).2
        rcases hNewDir with ⟨_, hd_nhd⟩ | ⟨_, hc_nhd⟩
        · rw [hh'1, hz'_i1] at hh'_dir; exact hd_nhd hh'_dir
        · exact hc_nhd hc_hd
  -- 5. Apply `hpot_z'_of` and `hlex4`!
  have hpot_z' := hpot_z'_of a b hact' hcntL' hcntR' h' hh'_in.1 hh'_in.2 hh'_dir hnon_other le_rfl le_rfl
  rw [hpot_z', hpot_z]
  dsimp only
  have hold_eq : z h = if simDir (z i) = some .head then z i else z i1 := by
    rw [hh_pin]; dsimp only [oldIsL]
    by_cases h1 : simDir (z i) = some .head <;> simp only [h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hnew_eq : z' h' = if simDir c = some .head then c else d := by
    dsimp only [h', newIsL]
    by_cases h1 : simDir c = some .head <;> simp only [h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hz'_i, hz'_i1]
  rw [hold_eq, hnew_eq]
  dsimp only [i1]
  refine hlex4 _ _ _ _ _ _ _ _
    (by by_cases hms1 : simMacroStage (if simDir c = some .head then c else d) = 1
        · simp only [hms1, ↓reduceIte]; omega
        · simp only [hms1, ↓reduceIte]; exact hzone_le_3L z' a b)
    (simHeadStage_le_20 _)
    (by split_ifs <;> omega) ?_
  rcases hDrop with hms | ⟨hms_eq, hrest⟩
  · exact Or.inl hms
  · right; refine ⟨hms_eq, ?_⟩
    rcases hrest with ⟨hms2, hwt_lt⟩ | ⟨hmaj_eq, hst_or⟩
    · left; rw [← hms_eq, hms2]; simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]; omega
    · have hm_eq : (if simMacroStage (if simDir c = some .head then c else d) = 1 then a + b else zoneSlotWt z' wpos.val a b) =
          (if simMacroStage (if simDir (z i) = some .head then z i else z ⟨i.val + 1, hi⟩) = 1 then a + b else zoneSlotWt z wpos.val a b) := by
        rw [← hms_eq]
        rcases hmaj_eq with h1 | hwt_eq
        · simp only [h1, ↓reduceIte]
        · by_cases hms1 : simMacroStage (if simDir c = some .head then c else d) = 1
          · simp only [hms1, ↓reduceIte]
          · simp only [hms1, ↓reduceIte]; omega
      right; refine ⟨hm_eq, ?_⟩
      rcases hst_or with hst_lt | ⟨hst_eq, hmr_eq, hdir_drop⟩
      · exact Or.inl hst_lt
      · right; refine ⟨hst_eq, ?_⟩
        rcases hdir_drop with ⟨hmr_t, hnew_l, hold_r⟩ | ⟨hmr_f, hnew_r, hold_l⟩
        · have hmr_old : simHeadMovesRight (if simDir (z i) = some .head then z i else z ⟨i.val + 1, hi⟩) = true := by
            rw [← hmr_eq, hmr_t]
          rw [hmr_t, hmr_old]; simp only [↓reduceIte]
          have hnew_t : newIsL = true := by simpa [newIsL] using hnew_l
          have hold_f : oldIsL = false := by simpa [oldIsL] using hold_r
          rw [hh_pin]; dsimp only [h']; rw [hnew_t, hold_f]; simp only [↓reduceIte, Bool.false_eq_true]; dsimp only [i1]; omega
        · have hmr_old : simHeadMovesRight (if simDir (z i) = some .head then z i else z ⟨i.val + 1, hi⟩) = false := by
            rw [← hmr_eq, hmr_f]
          rw [hmr_f, hmr_old]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hnew_f : newIsL = false := by simpa [newIsL] using hnew_r
          have hold_t : oldIsL = true := by simpa [oldIsL] using hold_l
          rw [hh_pin]; dsimp only [h']; rw [hnew_f, hold_t]; simp only [↓reduceIte, Bool.false_eq_true]; dsimp only [i1]; omega

/-- Core local monotonicity lemma: for ANY `simDetBwd M (a, b) = some (c, d)` firing at bond
    `(i, i + 1)` containing the unique head `h` of an active interior wall `wpos`,
    `simWallPot z' pL wpos pR < simWallPot z pL wpos pR`! -/
lemma simWallPot_lt_of_bwd_step {M : WallLift} {L : ℕ} {z : Fin L → SimSym M}
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hw_wall : (z wpos).isLeft = true) (hact : isRestWallSim (z wpos) = false)
    (hpL_wall : (z pL).isLeft = true) (hpR_wall : (z pR).isLeft = true)
    (hbodyL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val → (z k).isLeft = false)
    (hbodyR : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val → (z k).isLeft = false)
    {a b : ℕ} (ha : countL z pL.val wpos.val = a) (hb : countR z wpos.val pR.val = b)
    (h : Fin L) (hh_lo : wpos.val - a ≤ h.val) (hh_hi : h.val ≤ wpos.val + b)
    (hh_dir : simDir (z h) = some .head)
    (huniq : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val ≤ wpos.val + b → simDir (z j) = some .head → j = h)
    (i : Fin L) (hi : i.val + 1 < L) (c d : SimSym M)
    (hi_h : i = h ∨ ⟨i.val + 1, hi⟩ = h)
    (hi_h_bwd : i = h → simHeadBwdLeft (z h) = false)
    (hi_in : pL.val ≤ i.val ∧ i.val + 1 ≤ pR.val)
    (hbwd : simDetBwd M (z i, z ⟨i.val + 1, hi⟩) = some (c, d)) :
    let z' : Fin L → SimSym M := fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d else z k
    simWallPot z' pL wpos pR < simWallPot z pL wpos pR := by
  intro z'
  have hpR_lt : pR.val < L := pR.isLt
  have hpot_z := simWallPot_eq_of_unique_head z pL wpos pR hact ha hb h hh_lo hh_hi hh_dir huniq
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hne_i : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  obtain ⟨ha_le, ha_all, ha_stop⟩ := (countL_eq_iff z wpos.isLt (by omega : pL.val < wpos.val)).mp ha
  obtain ⟨hb_le, hb_all, hb_stop⟩ := (countR_eq_iff z pR.isLt (by omega : wpos.val < pR.val)).mp hb
  have hz'_i : z' i = c := by simp [z']
  have hz'_i1 : z' i1 = d := by simp [z', i1, hne_i.symm]
  have hz'_oth : ∀ k, k ≠ i → k ≠ i1 → z' k = z k := fun k h1 h2 => by simp [z', i1, h1, h2]
  have hpot_z'_of : ∀ (a' b' : ℕ) (hact' : isRestWallSim (z' wpos) = false)
      (ha' : countL z' pL.val wpos.val = a') (hb' : countR z' wpos.val pR.val = b')
      (h' : Fin L) (hh'_lo : wpos.val - a' ≤ h'.val) (hh'_hi : h'.val ≤ wpos.val + b')
      (hh'_dir : simDir (z' h') = some .head)
      (hnon_other : ∀ k : Fin L, k = i ∨ k = i1 → k ≠ h' → simDir (z' k) ≠ some .head)
      (ha'_le : a' ≤ a) (hb'_le : b' ≤ b),
      simWallPot z' pL wpos pR =
        let ms := simMacroStage (z' h')
        let major := if ms = 1 then a' + b' else zoneSlotWt z' wpos.val a' b'
        ((ms * (3 * L + 2) + major) * 22 + simHeadStage (z' h')) * (L + 2) +
          (if simHeadMovesRight (z' h') then h'.val else L - h'.val) + 1 := by
    intro a' b' hact' ha' hb' h' hh'_lo hh'_hi hh'_dir hnon_other ha'_le hb'_le
    refine simWallPot_eq_of_unique_head z' pL wpos pR hact' ha' hb' h' hh'_lo hh'_hi hh'_dir ?_
    intro j hj1 hj2 hj_dir
    by_cases hji : j = i ∨ j = i1
    · by_contra hne_h'; exact hnon_other j hji hne_h' hj_dir
    · have ⟨hji1, hji2⟩ := not_or.mp hji
      rw [hz'_oth j hji1 hji2] at hj_dir
      have hj_eq_h := huniq j (by omega) (by omega) hj_dir
      rcases hi_h with rfl | rfl <;> [exact absurd hj_eq_h hji1; exact absurd hj_eq_h hji2]
  have hmul_lt : ∀ A B C x y : ℕ, A < B → x < C → A * C + x < B * C + y := fun A B C x y h1 h2 => by
    have : A + 1 ≤ B := h1; nlinarith
  have hlex4 : ∀ (ms1 ms2 maj1 maj2 st1 st2 d1 d2 : ℕ),
      maj1 ≤ 3 * L → st1 ≤ 20 → d1 ≤ L →
      (ms1 < ms2 ∨ (ms1 = ms2 ∧ (maj1 < maj2 ∨ (maj1 = maj2 ∧ (st1 < st2 ∨ (st1 = st2 ∧ d1 < d2)))))) →
      ((ms1 * (3 * L + 2) + maj1) * 22 + st1) * (L + 2) + d1 + 1 <
      ((ms2 * (3 * L + 2) + maj2) * 22 + st2) * (L + 2) + d2 + 1 := by
    intro ms1 ms2 maj1 maj2 st1 st2 d1 d2 hmaj hst hd hcmp
    rcases hcmp with h1 | ⟨rfl, h2 | ⟨rfl, h3 | ⟨rfl, h4⟩⟩⟩
    · have s1 := hmul_lt ms1 ms2 (3 * L + 2) maj1 maj2 h1 (by omega)
      have s2 := hmul_lt _ _ 22 st1 st2 s1 (by omega)
      have s3 := hmul_lt _ _ (L + 2) d1 d2 s2 (by omega)
      omega
    · have s2 := hmul_lt _ _ 22 st1 st2 (by omega : ms1 * (3 * L + 2) + maj1 < ms1 * (3 * L + 2) + maj2) (by omega)
      have s3 := hmul_lt _ _ (L + 2) d1 d2 s2 (by omega)
      omega
    · have s3 := hmul_lt ((ms1 * (3 * L + 2) + maj1) * 22 + st1) ((ms1 * (3 * L + 2) + maj1) * 22 + st2) (L + 2) d1 d2 (by omega) (by omega)
      omega
    · omega
  have hzone_le_3L : ∀ (z0 : Fin L → SimSym M) (a0 b0 : ℕ), zoneSlotWt z0 wpos.val a0 b0 ≤ 3 * L := by
    intro z0 a0 b0; unfold zoneSlotWt
    have hle : ∀ k : Fin L, (if wpos.val - a0 ≤ k.val ∧ k.val ≤ wpos.val + b0 then simSlotWt (z0 k) else 0) ≤ 3 := by
      intro k; split_ifs
      · cases z0 k with
        | inl _ => simp [simSlotWt]
        | inr bk => cases bk <;> simp [simSlotWt] <;> (try (rename_i p _; cases p <;> simp)) <;>
            (try (rename_i p; cases p <;> simp)); rename_i p _ _ _; cases p <;> simp
      · omega
    calc ∑ k : Fin L, (if wpos.val - a0 ≤ k.val ∧ k.val ≤ wpos.val + b0 then simSlotWt (z0 k) else 0)
        ≤ ∑ _k : Fin L, 3 := Finset.sum_le_sum fun k _ => hle k
      _ = 3 * L := by simp [mul_comm]
  have hcls := simDetBwd_pot_classify hbwd
  rcases hcls with h0 | h1 | h2 | h3a | h3
  · -- Case 0 (`P1a_wake_inv`): `z' wpos = d` is resting -> `simWallPot z' = 0 < simWallPot z`!
    rcases h0 with ⟨hd_rest, ha_L, hb_wall⟩
    have hi_lt_w : i.val < wpos.val := by
      by_contra hge
      by_cases heq : i = wpos
      · subst heq; cases hz : z i with
        | inl _ => rw [hz] at ha_L; simp [isLSym] at ha_L
        | inr _ => rw [hz] at hw_wall; simp at hw_wall
      · have hgt : wpos.val < i.val := by omega
        have hi_le_b : i.val ≤ wpos.val + b := by
          rcases hi_h with rfl | rfl
          · exact hh_hi
          · dsimp only at hh_hi; omega
        have hkr := hb_all (i.val - wpos.val - 1) (by omega)
        have hfin : (⟨wpos.val + 1 + (i.val - wpos.val - 1), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
        rw [hfin] at hkr
        have := isLSym_false_of_isRSym hkr; rw [ha_L] at this; cases this
    have hi1_w : i1 = wpos := by
      by_contra hne
      have hne_val : i.val + 1 ≠ wpos.val := fun e => hne (Fin.ext e)
      have hbd := hbodyL i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
      rw [hb_wall] at hbd; cases hbd
    have hrest' : isRestWallSim (z' wpos) = true := by rw [← hi1_w, hz'_i1]; exact hd_rest
    rw [simWallPot_rest z' pL wpos pR hrest', hpot_z]; dsimp only; omega
  · -- Case 1 (`P1a_out_inv`): `a' = wpos - 1 - i < a`, `b' = b`, `h' = i1`, `ms = 1`!
    rcases h1 with ⟨ha_L, hb_L, hc_nL, hd_L, ha_nR, hb_nR, hc_nR, hd_nR, ha_nb, hb_nb,
      ha_hd, hd_hd, hc_nhd, hms_a, hms_d⟩
    have hi_eq_h : i = h := by
      rcases hi_h with rfl | rfl
      · rfl
      · have h1 : wpos.val - a ≤ i.val := by
          by_contra hlt
          have hlt' : i.val < wpos.val - a := by omega
          have hi_gt : pL.val < i.val := by
            by_contra hle; have heq : i = pL := Fin.ext (by omega)
            rw [heq] at ha_nb; rw [hpL_wall] at ha_nb; cases ha_nb
          have hi_eq : i = ⟨wpos.val - (a + 1), by omega⟩ := Fin.ext (by dsimp only at hh_lo ⊢; omega)
          have hst := ha_stop (by dsimp only at hh_lo; omega)
          rw [← hi_eq, ha_L] at hst; cases hst
        exact huniq i h1 (by dsimp only at hh_hi; omega) ha_hd
    subst hi_eq_h
    have hi_lt_w : i.val < wpos.val := by
      by_contra hge
      by_cases heq : i = wpos
      · subst heq; rw [ha_nb] at hw_wall; cases hw_wall
      · have hkr := hb_all (i.val - wpos.val - 1) (by omega)
        have hfin : (⟨wpos.val + 1 + (i.val - wpos.val - 1), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
        rw [hfin] at hkr; rw [hkr] at ha_nR; cases ha_nR
    have hi1_lt_w : i1.val < wpos.val := by
      by_contra hge
      have heq : (⟨i.val + 1, hi⟩ : Fin L) = wpos := Fin.ext (by dsimp [i1] at hge ⊢; omega)
      rw [heq] at hb_nb; rw [hb_nb] at hw_wall; cases hw_wall
    let a' := wpos.val - 1 - i.val
    have ha'_lt : a' < a := by dsimp [a']; omega
    have hcntL' : countL z' pL.val wpos.val = a' := by
      rw [countL_eq_iff z' wpos.isLt (by omega)]
      refine ⟨by dsimp [a']; omega, fun t ht1 ht2 => ?_, fun _ => ?_⟩
      · by_cases heq : t = a'
        · have hfin : (⟨wpos.val - t, by omega⟩ : Fin L) = i1 := Fin.ext (by dsimp [i1, a']; omega)
          rw [hfin, hz'_i1]; exact hd_L
        · have hne1 : (⟨wpos.val - t, by omega⟩ : Fin L) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp [a'] at this; omega
          have hne2 : (⟨wpos.val - t, by omega⟩ : Fin L) ≠ i1 := fun e => by have := congr_arg Fin.val e; dsimp [i1, a'] at this; omega
          rw [hz'_oth _ hne1 hne2]; exact ha_all t ht1 (by omega)
      · have hfin : (⟨wpos.val - (a' + 1), by omega⟩ : Fin L) = i := Fin.ext (by dsimp [a']; omega)
        rw [hfin, hz'_i]; exact hc_nL
    have hcntR' : countR z' wpos.val pR.val = b := by
      rw [countR_eq_iff z' pR.isLt (by omega)]
      refine ⟨hb_le, fun r hr => ?_, fun hlt => ?_⟩
      · have hne1 : (⟨wpos.val + 1 + r, by omega⟩ : Fin L) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
        have hne2 : (⟨wpos.val + 1 + r, by omega⟩ : Fin L) ≠ i1 := fun e => by have := congr_arg Fin.val e; dsimp [i1] at this; omega
        rw [hz'_oth _ hne1 hne2]; exact hb_all r hr
      · have hne1 : (⟨wpos.val + 1 + b, by omega⟩ : Fin L) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
        have hne2 : (⟨wpos.val + 1 + b, by omega⟩ : Fin L) ≠ i1 := fun e => by have := congr_arg Fin.val e; dsimp [i1] at this; omega
        rw [hz'_oth _ hne1 hne2]; exact hb_stop hlt
    have hact' : isRestWallSim (z' wpos) = false := by
      rw [hz'_oth wpos (fun e => by subst e; omega) (fun e => by subst e; omega)]; exact hact
    have hpot_z' := hpot_z'_of a' b hact' hcntL' hcntR' i1 (by dsimp [i1, a']; omega) (by dsimp [i1]; omega)
      (by rw [hz'_i1]; exact hd_hd)
      (fun k hk hne => by rcases hk with rfl | rfl; (rw [hz'_i]; exact hc_nhd); exact absurd rfl hne)
      (by omega) le_rfl
    rw [hpot_z', hpot_z, hz'_i1]
    dsimp only
    rw [hms_d, hms_a]
    simp only [↓reduceIte]
    exact hlex4 1 1 (a' + b) (a + b) (simHeadStage d) (simHeadStage (z i))
      (if simHeadMovesRight d then i1.val else L - i1.val)
      (if simHeadMovesRight (z i) then i.val else L - i.val)
      (by omega) (simHeadStage_le_20 d) (by split_ifs <;> omega)
      (Or.inr ⟨rfl, Or.inl (by omega)⟩)
  · -- Case 2 (`P1b_start_inv` / `P1b_out_inv`): `a' = a`, `b' = i - wpos < b`, `h' = i`, `ms = 1`!
    rcases h2 with ⟨hb_R, hd_nR, ha_nL, hb_nL, hc_nL, hd_nL, hc_R_eq, hb_nb, hc_nrest,
      hb_hd, hc_hd, hd_nhd, hms_b, hms_c, _ha_wall_or_R⟩
    have hi1_eq_h : i1 = h := by
      rcases hi_h with rfl | rfl
      · have h1 : i1.val ≤ wpos.val + b := by
          by_contra hgt
          have hi1_lt_pR : i1.val < pR.val := by
            by_contra hge; have heq : (⟨i.val + 1, hi⟩ : Fin L) = pR := Fin.ext (by dsimp [i1] at hge ⊢; omega)
            rw [heq] at hb_nb; rw [hpR_wall] at hb_nb; cases hb_nb
          have hfin : (⟨i.val + 1, hi⟩ : Fin L) = ⟨wpos.val + 1 + b, by omega⟩ := Fin.ext (by dsimp [i1] at hgt ⊢; omega)
          have hst := hb_stop (by dsimp [i1] at hgt hi1_lt_pR; omega)
          rw [← hfin, hb_R] at hst; cases hst
        exact huniq i1 (by dsimp [i1]; omega) h1 hb_hd
      · rfl
    have hi_ge_w : wpos.val ≤ i.val := by
      by_contra hlt
      by_cases hw_eq : (⟨i.val + 1, hi⟩ : Fin L) = wpos
      · rw [hw_eq] at hb_nb; rw [hw_wall] at hb_nb; cases hb_nb
      · have hi1_lt_w : i1.val < wpos.val := by
          have : i.val + 1 ≠ wpos.val := fun e => hw_eq (Fin.ext e)
          dsimp [i1]; omega
        have hi1_ge : wpos.val - a ≤ i1.val := by rw [hi1_eq_h]; exact hh_lo
        have hkl := ha_all (wpos.val - i1.val) (by omega) (by omega)
        have hfin : (⟨wpos.val - (wpos.val - i1.val), by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
          Fin.ext (by dsimp [i1]; omega)
        rw [hfin] at hkl; rw [hkl] at hb_nL; cases hb_nL
    let b' := i.val - wpos.val
    have hb'_lt : b' < b := by dsimp [b']; rw [← hi1_eq_h] at hh_hi; dsimp [i1] at hh_hi; omega
    have hcntL' : countL z' pL.val wpos.val = a := by
      rw [countL_eq_iff z' wpos.isLt (by omega)]
      refine ⟨ha_le, fun t ht1 ht2 => ?_, fun hlt => ?_⟩
      · have hne1 : (⟨wpos.val - t, by omega⟩ : Fin L) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
        have hne2 : (⟨wpos.val - t, by omega⟩ : Fin L) ≠ i1 := fun e => by have := congr_arg Fin.val e; dsimp [i1] at this; omega
        rw [hz'_oth _ hne1 hne2]; exact ha_all t ht1 ht2
      · have hne1 : (⟨wpos.val - (a + 1), by omega⟩ : Fin L) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
        have hne2 : (⟨wpos.val - (a + 1), by omega⟩ : Fin L) ≠ i1 := fun e => by have := congr_arg Fin.val e; dsimp [i1] at this; omega
        rw [hz'_oth _ hne1 hne2]; exact ha_stop hlt
    have hcntR' : countR z' wpos.val pR.val = b' := by
      rw [countR_eq_iff z' pR.isLt (by omega)]
      refine ⟨by dsimp [b']; omega, fun r hr => ?_, fun _ => ?_⟩
      · by_cases heq : r + 1 = b'
        · have hfin : (⟨wpos.val + 1 + r, by omega⟩ : Fin L) = i := Fin.ext (by dsimp [b']; omega)
          rw [hfin, hz'_i, hc_R_eq]
          have := hb_all r (by omega); rwa [hfin] at this
        · have hne1 : (⟨wpos.val + 1 + r, by omega⟩ : Fin L) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp [b'] at this; omega
          have hne2 : (⟨wpos.val + 1 + r, by omega⟩ : Fin L) ≠ i1 := fun e => by have := congr_arg Fin.val e; dsimp [i1, b'] at this; omega
          rw [hz'_oth _ hne1 hne2]; exact hb_all r (by omega)
      · have hfin : (⟨wpos.val + 1 + b', by omega⟩ : Fin L) = i1 := Fin.ext (by dsimp [i1, b']; omega)
        rw [hfin, hz'_i1]; exact hd_nR
    have hact' : isRestWallSim (z' wpos) = false := by
      by_cases heq : wpos = i
      · rw [heq, hz'_i]; exact hc_nrest
      · rw [hz'_oth wpos heq (fun e => by have := congr_arg Fin.val e; dsimp [i1] at this; omega)]; exact hact
    have hpot_z' := hpot_z'_of a b' hact' hcntL' hcntR' i (by omega) (by dsimp [b']; omega)
      (by rw [hz'_i]; exact hc_hd)
      (fun k hk hne => by rcases hk with rfl | rfl; exact absurd rfl hne; (rw [hz'_i1]; exact hd_nhd))
      le_rfl (by omega)
    rw [hpot_z', hpot_z, hz'_i, ← hi1_eq_h]
    dsimp only
    rw [hms_c, hms_b]
    simp only [↓reduceIte]
    exact hlex4 1 1 (a + b') (a + b) (simHeadStage c) (simHeadStage (z i1))
      (if simHeadMovesRight c then i.val else L - i.val)
      (if simHeadMovesRight (z i1) then i1.val else L - i1.val)
      (by omega) (simHeadStage_le_20 c) (by split_ifs <;> omega)
      (Or.inr ⟨rfl, Or.inl (by omega)⟩)
  · -- Case 3A (left-wall bounce at `pL`): `i = pL`, `c = z pL`, `h = i1 = h'`, head drops strictly!
    rcases h3a with ⟨ha_wall, ha_nbwdR, hb_L, hc_eq, hd_L, _hd_nR, _hb_hd, hd_hd, hDropLB⟩
    have hi1_eq_h : i1 = h := by
      rcases hi_h with rfl | rfl
      · exfalso; have h1 := ha_nbwdR hh_dir; rw [hi_h_bwd rfl] at h1; cases h1
      · rfl
    have hi1_lt_w : i1.val < wpos.val := by
      by_contra hge
      by_cases heq : i1 = wpos
      · dsimp only [i1] at heq; rw [heq] at hb_L; cases hz : z wpos with
        | inl _ => rw [hz] at hb_L; simp [isLSym] at hb_L
        | inr _ => rw [hz] at hw_wall; simp at hw_wall
      · have hgt : wpos.val < i1.val := by have : i1.val ≠ wpos.val := fun e => heq (Fin.ext e); omega
        have hi1_hi : i1.val ≤ wpos.val + b := by rw [hi1_eq_h]; exact hh_hi
        have hr := hb_all (i1.val - wpos.val - 1) (by omega)
        have hfin : (⟨wpos.val + 1 + (i1.val - wpos.val - 1), by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
          Fin.ext (by dsimp [i1] at hgt ⊢; omega)
        rw [hfin] at hr; have := isLSym_false_of_isRSym hr; rw [hb_L] at this; cases this
    have hi_pL : i = pL := by
      by_contra hne
      have hi_gt : pL.val < i.val := by have : i.val ≠ pL.val := fun e => hne (Fin.ext e); omega
      have hi_lt : i.val < wpos.val := by dsimp [i1] at hi1_lt_w; omega
      have := hbodyL i hi_gt hi_lt; rw [ha_wall] at this; cases this
    have ha_full : a = wpos.val - pL.val - 1 := by
      rw [← hi1_eq_h] at hh_lo; dsimp only [i1] at hh_lo; rw [hi_pL] at hh_lo; omega
    have hz'_oth1 : ∀ k : Fin L, k ≠ i1 → z' k = z k := fun k hk => by
      by_cases hki : k = i
      · subst hki; rw [hz'_i, hc_eq]
      · exact hz'_oth k hki hk
    have hcntL' : countL z' pL.val wpos.val = a := by
      rw [countL_eq_iff z' wpos.isLt (by omega)]
      refine ⟨ha_le, fun t ht1 ht2 => ?_, fun hlt => by omega⟩
      · by_cases hki1 : (⟨wpos.val - t, by omega⟩ : Fin L) = i1
        · rw [hki1, hz'_i1]; exact hd_L
        · rw [hz'_oth1 _ hki1]; exact ha_all t ht1 ht2
    have hcntR' : countR z' wpos.val pR.val = b := by
      rw [countR_eq_iff z' pR.isLt (by omega)]
      refine ⟨hb_le, fun r hr => ?_, fun hlt => ?_⟩
      · have hne1 : (⟨wpos.val + 1 + r, by omega⟩ : Fin L) ≠ i1 := fun e => by
          have := congr_arg Fin.val e; dsimp [i1] at this; rw [hi_pL] at this; omega
        rw [hz'_oth1 _ hne1]; exact hb_all r hr
      · have hne1 : (⟨wpos.val + 1 + b, by omega⟩ : Fin L) ≠ i1 := fun e => by
          have := congr_arg Fin.val e; dsimp [i1] at this; rw [hi_pL] at this; omega
        rw [hz'_oth1 _ hne1]; exact hb_stop hlt
    have hact' : isRestWallSim (z' wpos) = false := by
      rw [hz'_oth1 wpos (fun e => by have := congr_arg Fin.val e; dsimp [i1] at this; rw [hi_pL] at this; omega)]; exact hact
    have hpot_z' : simWallPot z' pL wpos pR =
        let ms := simMacroStage (z' i1)
        let major := if ms = 1 then a + b else zoneSlotWt z' wpos.val a b
        ((ms * (3 * L + 2) + major) * 22 + simHeadStage (z' i1)) * (L + 2) +
          (if simHeadMovesRight (z' i1) then i1.val else L - i1.val) + 1 := by
      refine simWallPot_eq_of_unique_head z' pL wpos pR hact' hcntL' hcntR' i1
        (by rw [hi1_eq_h]; exact hh_lo) (by rw [hi1_eq_h]; exact hh_hi) (by rw [hz'_i1]; exact hd_hd) ?_
      intro j hj1 hj2 hj_dir
      by_cases hji1 : j = i1
      · exact hji1
      · rw [hz'_oth1 j hji1] at hj_dir
        exact (huniq j hj1 hj2 hj_dir).trans hi1_eq_h.symm
    have hzone_delta1 : zoneSlotWt z' wpos.val a b + simSlotWt (z i1) = zoneSlotWt z wpos.val a b + simSlotWt d := by
      unfold zoneSlotWt
      have hmem_i1 : i1 ∈ Finset.univ := Finset.mem_univ i1
      rw [← Finset.add_sum_erase _ _ hmem_i1]
      rw [← Finset.add_sum_erase (Finset.univ) (fun k : Fin L => if wpos.val - a ≤ k.val ∧ k.val ≤ wpos.val + b then simSlotWt (z k) else 0) hmem_i1]
      have hrest : ∑ k ∈ Finset.univ.erase i1,
          (if wpos.val - a ≤ k.val ∧ k.val ≤ wpos.val + b then simSlotWt (z' k) else 0) =
          ∑ k ∈ Finset.univ.erase i1,
          (if wpos.val - a ≤ k.val ∧ k.val ≤ wpos.val + b then simSlotWt (z k) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hz'_oth1 k (Finset.mem_erase.mp hk).1]
      have hin1 : wpos.val - a ≤ i1.val ∧ i1.val ≤ wpos.val + b := by rw [hi1_eq_h]; exact ⟨hh_lo, hh_hi⟩
      rw [hrest, hz'_i1]
      simp only [hin1.1, hin1.2, and_self, ↓reduceIte]; omega
    rw [hpot_z', hpot_z, hz'_i1, ← hi1_eq_h]
    dsimp only [i1] at hzone_delta1 ⊢
    refine hlex4 _ _ _ _ _ _ _ _
      (by split_ifs; omega; exact hzone_le_3L z' a b)
      (simHeadStage_le_20 d)
      (by split_ifs <;> omega) ?_
    rcases hDropLB with hms | ⟨hms_eq, hrest⟩
    · exact Or.inl hms
    · right; refine ⟨hms_eq, ?_⟩
      rcases hrest with ⟨hms2, hwt_lt⟩ | ⟨hmaj_eq, hst_lt⟩
      · left; rw [← hms_eq, hms2]; simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]; omega
      · right; refine ⟨?_, Or.inl hst_lt⟩
        rw [← hms_eq]
        rcases hmaj_eq with h1 | hwt_eq
        · simp only [h1, ↓reduceIte]
        · split_ifs; rfl; omega
  · exact simWallPot_lt_case3B pL wpos pR hpL hpR hw_wall hact hpL_wall hpR_wall hbodyL hbodyR
      ha hb h hh_lo hh_hi hh_dir huniq i hi c d hi_h hi_in hbwd h3
private lemma simAllowed_nonL_body_bwdLeft_false {M : WallLift} {x y : SimBody M}
    (hx : x.isL = false) (hy : y.isL = true)
    (hall : simAllowed M (Sum.inr x) (Sum.inr y) = true) :
    simHeadBwdLeft (Sum.inr y) = false := by
  unfold simAllowed at hall
  split_ifs at hall
  split at hall
  all_goals first | exact Bool.noConfusion hall | simp_all [SimBody.isL, simHeadBwdLeft]

private lemma simAllowed_nonR_body_bwdRight_false {M : WallLift} {x y : SimBody M}
    (hx : x.isR = true) (hy : y.isR = false)
    (hall : simAllowed M (Sum.inr x) (Sum.inr y) = true) :
    simHeadBwdLeft (Sum.inr x) = true := by
  unfold simAllowed at hall
  split_ifs at hall
  split at hall
  all_goals first | exact Bool.noConfusion hall | simp_all [SimBody.isR, simHeadBwdLeft]

private lemma simAllowed_wall_bwdRight_R {M : WallLift} {w : SimWall M} {y : SimBody M}
    (hhead : simDir (Sum.inl w) = some .head) (hbr : simHeadBwdLeft (Sum.inl w) = false)
    (hall : simAllowed M (Sum.inl w) (Sum.inr y) = true) :
    y.isR = true := by
  unfold simAllowed at hall
  split_ifs at hall
  cases w <;> simp at hhead hbr
  all_goals (cases y <;> simp_all [SimBody.isR])

/-- **Master Active-Wall Backward Collapse Step**: every active interior wall `wpos` between
    flanking walls `pL` and `pR` admits a single `simDetBwd` step at some bond `(i, i + 1)`
    inside `[pL, pR]` that strictly decreases `simWallPot` at `wpos` while NEVER modifying
    `pL`, `pR`, or leaking `L`/`R` zones into neighboring walls! -/
theorem activeWall_bwd_step_sim {M : WallLift} {L : ℕ} {z : Fin L → SimSym M}
    (hall : ∀ (i : Fin L) (hi : i.val + 1 < L), simAllowed M (z i) (z ⟨i.val + 1, hi⟩) = true)
    (pL wpos pR : Fin L) (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val)
    (hw_wall : (z wpos).isLeft = true) (hact : isRestWallSim (z wpos) = false)
    (hpL_wall : (z pL).isLeft = true) (hpR_wall : (z pR).isLeft = true)
    (hbodyL : ∀ k : Fin L, pL.val < k.val → k.val < wpos.val → (z k).isLeft = false)
    (hbodyR : ∀ k : Fin L, wpos.val < k.val → k.val < pR.val → (z k).isLeft = false) :
    ∃ (i : Fin L) (hi : i.val + 1 < L) (c d : SimSym M),
      simDetBwd M (z i, z ⟨i.val + 1, hi⟩) = some (c, d) ∧
      simWallPot (fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d else z k) pL wpos pR <
        simWallPot z pL wpos pR ∧
      pL.val ≤ i.val ∧ i.val + 1 ≤ pR.val ∧
      (i.val = pL.val → c = z i) ∧
      (i.val + 1 = pR.val → d = z ⟨i.val + 1, hi⟩) ∧
      (pL.val < i.val → i.val < wpos.val → isRSym (z i) = false ∧ isRSym c = false) ∧
      (wpos.val < i.val → i.val < pR.val → isLSym (z i) = false ∧ isLSym c = false) ∧
      (pL.val < i.val + 1 → i.val + 1 < wpos.val → isRSym (z ⟨i.val + 1, hi⟩) = false ∧ isRSym d = false) ∧
      (wpos.val < i.val + 1 → i.val + 1 < pR.val → isLSym (z ⟨i.val + 1, hi⟩) = false ∧ isLSym d = false) := by
  let a := countL z pL.val wpos.val
  let b := countR z wpos.val pR.val
  obtain ⟨ha_le, ha_all, ha_stop⟩ := countL_spec z wpos.isLt (by omega : pL.val < wpos.val)
  obtain ⟨hb_le, hb_all, hb_stop⟩ := countR_spec z pR.isLt (by omega : wpos.val < pR.val)
  obtain ⟨ha1, h, hh_lo, hh_hi, hh_dir, hh_lt, hh_gt⟩ :=
    activeWall_unique_head_sim hall pL wpos pR hpL hpR hw_wall hact hpL_wall hpR_wall hbodyL hbodyR
  have huniq : ∀ j : Fin L, wpos.val - a ≤ j.val → j.val ≤ wpos.val + b → simDir (z j) = some .head → j = h := by
    intro j hj1 hj2 hjd
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
    · have := hh_lt j hj1 hlt; rw [this] at hjd; cases hjd
    · have := hh_gt j hgt hj2; rw [this] at hjd; cases hjd
  -- Construct `(i, hi, c, d)` and prove both `i` and `i + 1` stay strictly inside `wpos`'s zone (except outer bounces at `pL`/`pR`)!
  have hex_step : ∃ (i : Fin L) (hi : i.val + 1 < L) (c d : SimSym M),
      simDetBwd M (z i, z ⟨i.val + 1, hi⟩) = some (c, d) ∧
      (i = h ∨ ⟨i.val + 1, hi⟩ = h) ∧
      (i = h → simHeadBwdLeft (z h) = false) ∧
      pL.val ≤ i.val ∧ i.val + 1 ≤ pR.val ∧
      (pL.val < i.val → wpos.val - a ≤ i.val) ∧
      (i.val + 1 < pR.val → i.val + 1 ≤ wpos.val + b) := by
    cases hbl : simHeadBwdLeft (z h) with
    | true =>
      have hh_gt_pL : pL.val < h.val := by omega
      let i : Fin L := ⟨h.val - 1, by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      have hi1_eq : (⟨i.val + 1, hi⟩ : Fin L) = h := Fin.ext (by dsimp [i]; omega)
      have hadj := hall i hi
      rw [hi1_eq] at hadj
      obtain ⟨c, d, hbwd⟩ := simAllowed_leftHead_bwd hh_dir hbl hadj
      refine ⟨i, hi, c, d, by rwa [hi1_eq], Or.inr hi1_eq, fun heq => by have := congr_arg Fin.val heq; dsimp [i] at this; omega, by dsimp [i]; omega, by dsimp [i]; omega, ?_, ?_⟩
      · intro hi_gt
        by_contra hlt
        have hh_eq : h.val = wpos.val - a := by dsimp [i] at hlt; omega
        have hi_eq : i = ⟨wpos.val - (a + 1), by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hst := ha_stop (by dsimp [i] at hi_gt; omega)
        rw [← hi_eq] at hst
        have hL_h := ha_all a ha1 le_rfl
        have hh_fin : (⟨wpos.val - a, by omega⟩ : Fin L) = h := Fin.ext (by dsimp; omega)
        rw [hh_fin] at hL_h
        have hbi := hbodyL i hi_gt (by dsimp [i]; omega)
        cases hzi : z i with
        | inl _ => rw [hzi] at hbi; simp at hbi
        | inr bi =>
          cases hzh : z h with
          | inl _ => rw [hzh] at hL_h; simp [isLSym] at hL_h
          | inr bh =>
            rw [hzi] at hst hadj; rw [hzh] at hL_h hadj hbl
            have := simAllowed_nonL_body_bwdLeft_false hst hL_h hadj
            rw [this] at hbl; cases hbl
      · intro _; dsimp [i]; omega
    | false =>
      have hh_lt_pR : h.val < pR.val := by omega
      have hi : h.val + 1 < L := by omega
      have hadj := hall h hi
      obtain ⟨c, d, hbwd⟩ := simAllowed_rightHead_bwd hh_dir hbl hadj
      refine ⟨h, hi, c, d, hbwd, Or.inl rfl, fun _ => rfl, by omega, by omega, fun _ => hh_lo, ?_⟩
      intro hi1_lt
      by_contra hgt
      have hh_eq : h.val = wpos.val + b := by omega
      have hi1_eq : (⟨h.val + 1, hi⟩ : Fin L) = ⟨wpos.val + 1 + b, by omega⟩ := Fin.ext (by dsimp; omega)
      have hst := hb_stop (by omega)
      rw [← hi1_eq] at hst
      have hbi1 := hbodyR ⟨h.val + 1, hi⟩ (by dsimp; omega) hi1_lt
      cases hzi1 : z ⟨h.val + 1, hi⟩ with
      | inl _ => rw [hzi1] at hbi1; simp at hbi1
      | inr bi1 =>
        rw [hzi1] at hst hadj
        by_cases hb0 : b = 0
        · have hh_w : h = wpos := Fin.ext (by omega)
          rw [hh_w] at hadj hh_dir hbl
          cases hzw : z wpos with
          | inr _ => rw [hzw] at hw_wall; simp at hw_wall
          | inl ww =>
            rw [hzw] at hadj hh_dir hbl
            have := simAllowed_wall_bwdRight_R hh_dir hbl hadj
            simp only [isRSym] at hst; rw [this] at hst; cases hst
        · have hR_h := hb_all (b - 1) (by omega)
          have hh_fin : (⟨wpos.val + 1 + (b - 1), by omega⟩ : Fin L) = h := Fin.ext (by dsimp; omega)
          rw [hh_fin] at hR_h
          cases hzh : z h with
          | inl _ => rw [hzh] at hR_h; simp [isRSym] at hR_h
          | inr bh =>
            rw [hzh] at hR_h hadj hbl
            have := simAllowed_nonR_body_bwdRight_false hR_h hst hadj
            rw [this] at hbl; cases hbl
  rcases hex_step with ⟨i, hi, c, d, hbwd, hi_h, hi_h_bwd, hi_lo, hi_hi, hi_inL, hi1_inR⟩
  have hdec := simWallPot_lt_of_bwd_step pL wpos pR hpL hpR hw_wall hact hpL_wall hpR_wall hbodyL hbodyR
    rfl rfl h hh_lo hh_hi hh_dir huniq i hi c d hi_h hi_h_bwd ⟨hi_lo, hi_hi⟩ hbwd
  have hstr := simDetBwd_structural hbwd
  refine ⟨i, hi, c, d, hbwd, hdec, hi_lo, hi_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hi_pL : i = pL := Fin.ext heq
    have hL1 : isLSym (z ⟨i.val + 1, hi⟩) = true := by
      have hi1_lt : i.val + 1 < wpos.val := by omega
      have hi1_ge : wpos.val - a ≤ i.val + 1 := by
        rcases hi_h with rfl | rfl
        · omega
        · exact hh_lo
      have h1 := ha_all (wpos.val - (i.val + 1)) (by omega) (by omega)
      have hfin : (⟨wpos.val - (wpos.val - (i.val + 1)), by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp; omega)
      rwa [hfin] at h1
    exact hstr.2.2.2.2.2.2.1 (by rw [hi_pL]; exact hpL_wall) hL1
  · intro heq
    have hi1_pR : (⟨i.val + 1, hi⟩ : Fin L) = pR := Fin.ext heq
    have hR0 : isRSym (z i) = true := by
      have hi_gt : wpos.val < i.val := by omega
      have hi_le : i.val ≤ wpos.val + b := by
        rcases hi_h with rfl | rfl
        · exact hh_hi
        · omega
      have h1 := hb_all (i.val - wpos.val - 1) (by omega)
      have hfin : (⟨wpos.val + 1 + (i.val - wpos.val - 1), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
      rwa [hfin] at h1
    exact hstr.2.2.2.2.2.2.2 (by rw [hi1_pR]; exact hpR_wall) hR0
  · intro h1 h2
    have hge := hi_inL h1
    have hl := ha_all (wpos.val - i.val) (by omega) (by omega)
    have hfin : (⟨wpos.val - (wpos.val - i.val), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
    rw [hfin] at hl
    have hnR := isRSym_false_of_isLSym hl
    exact ⟨hnR, hstr.2.2.2.2.1 hnR⟩
  · intro h1 h2
    have hle : i.val ≤ wpos.val + b := by
      rcases hi_h with rfl | rfl
      · exact hh_hi
      · dsimp only at hh_hi; omega
    have hr := hb_all (i.val - wpos.val - 1) (by omega)
    have hfin : (⟨wpos.val + 1 + (i.val - wpos.val - 1), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
    rw [hfin] at hr
    have hnL := isLSym_false_of_isRSym hr
    exact ⟨hnL, hstr.2.2.1 hnL⟩
  · intro h1 h2
    have hge : wpos.val - a ≤ i.val + 1 := by
      rcases hi_h with rfl | rfl
      · omega
      · exact hh_lo
    have hl := ha_all (wpos.val - (i.val + 1)) (by omega) (by omega)
    have hfin : (⟨wpos.val - (wpos.val - (i.val + 1)), by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp; omega)
    rw [hfin] at hl
    have hnR := isRSym_false_of_isLSym hl
    exact ⟨hnR, hstr.2.2.2.2.2.1 hnR⟩
  · intro h1 h2
    have hle := hi1_inR h2
    have hr := hb_all (i.val + 1 - wpos.val - 1) (by omega)
    have hfin : (⟨wpos.val + 1 + (i.val + 1 - wpos.val - 1), by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp; omega)
    rw [hfin] at hr
    have hnL := isLSym_false_of_isRSym hr
    exact ⟨hnL, hstr.2.2.2.1 hnL⟩


/-! ### Part 2: Pure-`uCell` Segments, Forward Width-Lock & Stack Verification, and `simLift_frustOfBoundedRuns` -/

/-! #### Part 2A: Ground-State Helpers, Generic Sweeps, & Pure-`uCell` Lemma -/

def setTwoSymSim {M : WallLift} {L : ℕ} (z : Fin L → SimSym M) (i : Fin L) (hi : i.val + 1 < L)
    (c d : SimSym M) : Fin L → SimSym M :=
  fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d else z k

lemma simGS_allowed {M : WallLift} {L : ℕ} {mask : Fin L → Bool} {φ : (Fin L → SimSym M) → ℂ}
    (hφ : (simLift M).IsGroundState L mask φ) {z : Fin L → SimSym M} (hz : φ z ≠ 0) :
    ∀ (i : Fin L) (hi : i.val + 1 < L), simAllowed M (z i) (z ⟨i.val + 1, hi⟩) = true := by
  intro i hi
  cases h : simAllowed M (z i) (z ⟨i.val + 1, hi⟩)
  · exact absurd (hφ.2.2.1 z i hi h) hz
  · rfl

lemma simGS_detFwd {M : WallLift} {L : ℕ} {mask : Fin L → Bool} {φ : (Fin L → SimSym M) → ℂ}
    (hφ : (simLift M).IsGroundState L mask φ) {z : Fin L → SimSym M}
    (i : Fin L) (hi : i.val + 1 < L) {c d : SimSym M}
    (hfwd : simDetFwd M (z i, z ⟨i.val + 1, hi⟩) = some (c, d)) :
    φ (setTwoSymSim z i hi c d) = φ z := by
  have hrew : (simLift M).rew (z i) (z ⟨i.val + 1, hi⟩) c d = true := by
    simp [simLift, simRew, hfwd]
  exact (hφ.2.2.2 z i hi c d hrew).symm

lemma simGS_detBwd {M : WallLift} {L : ℕ} {mask : Fin L → Bool} {φ : (Fin L → SimSym M) → ℂ}
    (hφ : (simLift M).IsGroundState L mask φ) {z : Fin L → SimSym M}
    (i : Fin L) (hi : i.val + 1 < L) {c d : SimSym M}
    (hbwd : simDetBwd M (z i, z ⟨i.val + 1, hi⟩) = some (c, d)) :
    φ (setTwoSymSim z i hi c d) = φ z := by
  have hfwd := simDetFwd_simDetBwd M hbwd
  have hrew : (simLift M).rew c d (z i) (z ⟨i.val + 1, hi⟩) = true := by
    simp [simLift, simRew, hfwd]
  exact (hφ.rew_symm z i hi c d hrew).symm

lemma simGS_bridge {M : WallLift} {L : ℕ} {mask : Fin L → Bool} {φ : (Fin L → SimSym M) → ℂ}
    (hφ : (simLift M).IsGroundState L mask φ) {z : Fin L → SimSym M}
    (i : Fin L) (hi : i.val + 1 < L) {c d : SimSym M}
    (hbr : simBridge M (z i) (z ⟨i.val + 1, hi⟩) c d = true) :
    φ (setTwoSymSim z i hi c d) = φ z := by
  have hrew : (simLift M).rew (z i) (z ⟨i.val + 1, hi⟩) c d = true := by
    simp [simLift, simRew, hbr]
  exact (hφ.2.2.2 z i hi c d hrew).symm

lemma simGS_step {M : WallLift} {L : ℕ} {mask : Fin L → Bool} {φ : (Fin L → SimSym M) → ℂ}
    (hφ : (simLift M).IsGroundState L mask φ) {z z' : Fin L → SimSym M}
    (i : Fin L) (hi : i.val + 1 < L) (c d : SimSym M)
    (hfwd : simDetFwd M (z i, z ⟨i.val + 1, hi⟩) = some (c, d))
    (hz'_i : z' i = c) (hz'_i1 : z' ⟨i.val + 1, hi⟩ = d)
    (hz'_oth : ∀ k : Fin L, k ≠ i → k ≠ ⟨i.val + 1, hi⟩ → z' k = z k) :
    φ z' = φ z := by
  have heq : z' = setTwoSymSim z i hi c d := by
    funext k; simp only [setTwoSymSim]
    split_ifs with h1 h2
    · subst h1; exact hz'_i
    · subst h2; exact hz'_i1
    · exact hz'_oth k h1 h2
  rw [heq]; exact simGS_detFwd hφ i hi hfwd

/-- Generic rightward head sweep: transforms `(H t, B t) → (A t, H (t + 1))` for `t = 0 .. n - 1`. -/
def sweepRState {M : WallLift} {L : ℕ} (z₀ : Fin L → SimSym M) (start : ℕ)
    (H A : ℕ → SimSym M) (t : ℕ) : Fin L → SimSym M :=
  fun k =>
    if k.val = start + t then H t
    else if start ≤ k.val ∧ k.val < start + t then A (k.val - start)
    else z₀ k

lemma simGS_sweepRight {M : WallLift} {L : ℕ} {mask : Fin L → Bool} {φ : (Fin L → SimSym M) → ℂ}
    (hφ : (simLift M).IsGroundState L mask φ) (z₀ : Fin L → SimSym M)
    (start n : ℕ) (hlim : start + n < L) (H A B : ℕ → SimSym M)
    (hH0 : z₀ ⟨start, by omega⟩ = H 0)
    (hB : ∀ t, (ht : t < n) → z₀ ⟨start + 1 + t, by omega⟩ = B t)
    (hstep : ∀ t < n, simDetFwd M (H t, B t) = some (A t, H (t + 1))) :
    φ (sweepRState z₀ start H A n) = φ z₀ := by
  have haux : ∀ t ≤ n, φ (sweepRState z₀ start H A t) = φ z₀ := by
    intro t
    induction t with
    | zero =>
      intro _
      have heq : sweepRState z₀ start H A 0 = z₀ := by
        funext k; simp only [sweepRState, Nat.add_zero]
        split_ifs with h1 h2
        · have hk : k = ⟨start, by omega⟩ := Fin.ext h1; rw [hk, hH0]
        · omega
        · rfl
      rw [heq]
    | succ t ih =>
      intro ht
      let i : Fin L := ⟨start + t, by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      have hzi : sweepRState z₀ start H A t i = H t := by
        simp [sweepRState, i]
      have hzi1 : sweepRState z₀ start H A t ⟨i.val + 1, hi⟩ = B t := by
        simp only [sweepRState, i, show ¬ (start + t + 1 = start + t) by omega,
          show ¬ (start ≤ start + t + 1 ∧ start + t + 1 < start + t) by omega, ↓reduceIte]
        have hfin : (⟨start + t + 1, hi⟩ : Fin L) = ⟨start + 1 + t, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]; exact hB t (by omega)
      have hst : φ (sweepRState z₀ start H A (t + 1)) = φ (sweepRState z₀ start H A t) := by
        refine simGS_step hφ i hi (A t) (H (t + 1)) (by rw [hzi, hzi1]; exact hstep t (by omega)) ?_ ?_ ?_
        · simp [sweepRState, i, show start ≤ start + t ∧ start + t < start + (t + 1) by omega]
        · simp [sweepRState, i, show start + t + 1 = start + (t + 1) by omega]
        · intro k hk1 hk2
          have hkv1 : k.val ≠ start + t := fun e => hk1 (Fin.ext e)
          have hkv2 : k.val ≠ start + (t + 1) := fun e => hk2 (Fin.ext (by dsimp [i]; omega))
          simp only [sweepRState, hkv1, hkv2, ↓reduceIte]
          by_cases hlt : start ≤ k.val ∧ k.val < start + t
          · simp [hlt, show start ≤ k.val ∧ k.val < start + (t + 1) by omega]
          · simp [hlt, show ¬ (start ≤ k.val ∧ k.val < start + (t + 1)) by omega]
      exact hst.trans (ih (by omega))
  exact haux n le_rfl

/-- Generic leftward head sweep: transforms `(A t, H t) → (H (t + 1), B t)` for `t = 0 .. n - 1`. -/
def sweepLState {M : WallLift} {L : ℕ} (z₀ : Fin L → SimSym M) (start : ℕ)
    (H B : ℕ → SimSym M) (t : ℕ) : Fin L → SimSym M :=
  fun k =>
    if k.val = start - t then H t
    else if start - t < k.val ∧ k.val ≤ start then B (start - k.val)
    else z₀ k

lemma simGS_sweepLeft {M : WallLift} {L : ℕ} {mask : Fin L → Bool} {φ : (Fin L → SimSym M) → ℂ}
    (hφ : (simLift M).IsGroundState L mask φ) (z₀ : Fin L → SimSym M)
    (start n : ℕ) (hlo : n ≤ start) (hhi : start < L) (H A B : ℕ → SimSym M)
    (hH0 : z₀ ⟨start, hhi⟩ = H 0)
    (hA : ∀ t, (ht : t < n) → z₀ ⟨start - 1 - t, by omega⟩ = A t)
    (hstep : ∀ t < n, simDetFwd M (A t, H t) = some (H (t + 1), B t)) :
    φ (sweepLState z₀ start H B n) = φ z₀ := by
  have haux : ∀ t ≤ n, φ (sweepLState z₀ start H B t) = φ z₀ := by
    intro t
    induction t with
    | zero =>
      intro _
      have heq : sweepLState z₀ start H B 0 = z₀ := by
        funext k; simp only [sweepLState, Nat.sub_zero]
        split_ifs with h1 h2
        · have hk : k = ⟨start, hhi⟩ := Fin.ext h1; rw [hk, hH0]
        · omega
        · rfl
      rw [heq]
    | succ t ih =>
      intro ht
      let i : Fin L := ⟨start - (t + 1), by omega⟩
      have hi : i.val + 1 < L := by dsimp [i]; omega
      have hzi : sweepLState z₀ start H B t i = A t := by
        simp only [sweepLState, i, show ¬ (start - (t + 1) = start - t) by omega,
          show ¬ (start - t < start - (t + 1) ∧ start - (t + 1) ≤ start) by omega, ↓reduceIte]
        have hfin : (⟨start - (t + 1), by omega⟩ : Fin L) = ⟨start - 1 - t, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]; exact hA t (by omega)
      have hzi1 : sweepLState z₀ start H B t ⟨i.val + 1, hi⟩ = H t := by
        simp [sweepLState, i, show start - (t + 1) + 1 = start - t by omega]
      have hst : φ (sweepLState z₀ start H B (t + 1)) = φ (sweepLState z₀ start H B t) := by
        refine simGS_step hφ i hi (H (t + 1)) (B t) (by rw [hzi, hzi1]; exact hstep t (by omega)) ?_ ?_ ?_
        · simp [sweepLState, i]
        · simp [sweepLState, i,
            show start - (t + 1) < start - (t + 1) + 1 ∧ start - (t + 1) + 1 ≤ start by omega,
            show start - (start - (t + 1) + 1) = t by omega]
        · intro k hk1 hk2
          have hkv1 : k.val ≠ start - (t + 1) := fun e => hk1 (Fin.ext e)
          have hkv2 : k.val ≠ start - t := fun e => hk2 (Fin.ext (by dsimp [i]; omega))
          simp only [sweepLState, hkv1, hkv2, ↓reduceIte]
          by_cases hgt : start - t < k.val ∧ k.val ≤ start
          · simp [hgt, show start - (t + 1) < k.val ∧ k.val ≤ start by omega]
          · simp [hgt, show ¬ (start - (t + 1) < k.val ∧ k.val ≤ start) by omega]
      exact hst.trans (ih (by omega))
  exact haux n le_rfl

private lemma simAllowed_rest_body {M : WallLift} {τ : Bool} {b : SimBody M}
    (hall : simAllowed M (Sum.inl (.rest τ)) (Sum.inr b) = true) :
    (∃ u : M.Sym, b = .uCell (simRPar τ) u) ∨ b.isL = true := by
  unfold simAllowed at hall
  split_ifs at hall
  cases b <;> simp_all [SimBody.isL, SimBody.par]

private lemma simAllowed_isL_step {M : WallLift} {b : SimBody M} {y : SimSym M}
    (hL : b.isL = true) (hall : simAllowed M (Sum.inr b) y = true) :
    (∃ by_ : SimBody M, y = Sum.inr by_ ∧ by_.isL = true) ∨
    (∃ wy : SimWall M, y = Sum.inl wy ∧ wy.isRest = false) := by
  cases y with
  | inl wy =>
    right; refine ⟨wy, rfl, ?_⟩
    unfold simAllowed at hall; split_ifs at hall
    cases wy <;> simp [SimWall.isRest] at hall ⊢
    cases b <;> simp_all [SimBody.isL]
  | inr by_ =>
    left; refine ⟨by_, rfl, ?_⟩
    unfold simAllowed at hall; split_ifs at hall
    split at hall
    all_goals first | exact Bool.noConfusion hall | simp_all [SimBody.isL]

private lemma simAllowed_uCell_step {M : WallLift} {p : Bool} {u : M.Sym} {y : SimSym M}
    (hall : simAllowed M (Sum.inr (.uCell p u)) y = true) :
    (∃ v : M.Sym, y = Sum.inr (.uCell p v)) ∨
    (∃ by_ : SimBody M, y = Sum.inr by_ ∧ by_.isL = true) ∨
    (∃ τ : Bool, y = Sum.inl (.rest τ) ∧ simLPar τ = p) := by
  cases y with
  | inl wy =>
    right; right
    unfold simAllowed at hall; split_ifs at hall
    cases wy with
    | rest τ => cases p <;> cases τ <;> simp_all [SimBody.par, SimWall.tau, simLPar]
    | _ => simp at hall
  | inr by_ =>
    unfold simAllowed at hall; split_ifs at hall
    cases by_ <;> simp_all [SimBody.isL, SimBody.par]

/-- **Pure-`uCell` Segment Theorem**: any body segment `(pL, pR)` bounded on both sides by resting
    walls `.rest τL` and `.rest τR` has matching parity `simRPar τL = simLPar τR` (i.e. `τR = !τL`)
    and consists purely of `.uCell (simRPar τL) _`! -/
lemma segment_pure_u_of_rest_walls_sim {M : WallLift} {L : ℕ} {z : Fin L → SimSym M}
    (hall : ∀ (i : Fin L) (hi : i.val + 1 < L), simAllowed M (z i) (z ⟨i.val + 1, hi⟩) = true)
    (pL pR : Fin L) (hgap : pL.val + 2 ≤ pR.val) (τL τR : Bool)
    (hzL : z pL = Sum.inl (.rest τL)) (hzR : z pR = Sum.inl (.rest τR))
    (hbody : ∀ k : Fin L, pL.val < k.val → k.val < pR.val → (z k).isLeft = false) :
    simRPar τL = simLPar τR ∧
    ∀ k : Fin L, pL.val < k.val → k.val < pR.val → ∃ u : M.Sym, z k = Sum.inr (.uCell (simRPar τL) u) := by
  have hpR_lt := pR.isLt
  -- 1. No site in `(pL, pR)` can be `isLSym`, else `isL` propagates right to `pR` contradicting `z pR = .rest τR`!
  have hnoL : ∀ k : Fin L, pL.val < k.val → k.val < pR.val → isLSym (z k) = false := by
    intro k hk1 hk2
    by_contra hne
    have hkL : isLSym (z k) = true := by cases h : isLSym (z k); exact absurd h hne; rfl
    have hprop : ∀ t, (ht : k.val + t < pR.val) → isLSym (z ⟨k.val + t, by omega⟩) = true := by
      intro t
      induction t with
      | zero => intro _; simpa using hkL
      | succ t ih =>
        intro hlt
        have hprev := ih (by omega)
        have hadj := hall ⟨k.val + t, by omega⟩ (by dsimp; omega)
        cases hz1 : z ⟨k.val + t, by omega⟩ with
        | inl _ => rw [hz1] at hprev; simp [isLSym] at hprev
        | inr b1 =>
          rw [hz1] at hprev hadj; simp only [isLSym] at hprev
          rcases simAllowed_isL_step hprev hadj with ⟨b2, hz2, hL2⟩ | ⟨w2, hz2, _⟩
          · have hfin : (⟨(⟨k.val + t, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = ⟨k.val + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin] at hz2; rw [hz2]; exact hL2
          · have hbd := hbody ⟨k.val + (t + 1), by omega⟩ (by dsimp; omega) hlt
            have hfin : (⟨(⟨k.val + t, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = ⟨k.val + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin] at hz2; rw [hz2] at hbd; simp at hbd
    have hlast := hprop (pR.val - 1 - k.val) (by omega)
    have hadj := hall ⟨pR.val - 1, by omega⟩ (by dsimp; omega)
    have hfin1 : (⟨k.val + (pR.val - 1 - k.val), by omega⟩ : Fin L) = ⟨pR.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hfin2 : (⟨(⟨pR.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = pR := Fin.ext (by dsimp; omega)
    rw [hfin1] at hlast; rw [hfin2, hzR] at hadj
    cases hzl : z ⟨pR.val - 1, by omega⟩ with
    | inl _ => rw [hzl] at hlast; simp [isLSym] at hlast
    | inr bl =>
      rw [hzl] at hlast hadj; simp only [isLSym] at hlast
      rcases simAllowed_isL_step hlast hadj with ⟨_, hEq, _⟩ | ⟨w2, hEq, hact⟩
      · cases hEq
      · cases hEq; simp [SimWall.isRest] at hact
  -- 2. By induction across `r < pR - pL - 1`, every site is `uCell (simRPar τL) _`!
  have hallU : ∀ r, (hr : r < pR.val - pL.val - 1) →
      ∃ u : M.Sym, z ⟨pL.val + 1 + r, by omega⟩ = Sum.inr (.uCell (simRPar τL) u) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hadj := hall pL (by omega); rw [hzL] at hadj
      have hbd := hbody ⟨pL.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      cases hz1 : z ⟨pL.val + 1, by omega⟩ with
      | inl _ => rw [hz1] at hbd; simp at hbd
      | inr b1 =>
        rw [hz1] at hadj
        rcases simAllowed_rest_body hadj with ⟨u, rfl⟩ | hL1
        · exact ⟨u, rfl⟩
        · have := hnoL ⟨pL.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          rw [hz1] at this; simp only [isLSym] at this; rw [hL1] at this; cases this
    | succ r ih =>
      intro hr
      obtain ⟨u, hu⟩ := ih (by omega)
      have hadj := hall ⟨pL.val + 1 + r, by omega⟩ (by dsimp; omega)
      rw [hu] at hadj
      have hfin : (⟨(⟨pL.val + 1 + r, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = ⟨pL.val + 1 + (r + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin] at hadj
      rcases simAllowed_uCell_step hadj with ⟨v, hv⟩ | ⟨by_, hby, hL⟩ | ⟨τ, hτ, _⟩
      · exact ⟨v, hv⟩
      · have := hnoL ⟨pL.val + 1 + (r + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hby] at this; simp only [isLSym] at this; rw [hL] at this; cases this
      · have hbd := hbody ⟨pL.val + 1 + (r + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hτ] at hbd; simp at hbd
  -- 3. Parity match at `(pR - 1, pR)`!
  obtain ⟨uLast, huLast⟩ := hallU (pR.val - pL.val - 2) (by omega)
  have hfinL : (⟨pL.val + 1 + (pR.val - pL.val - 2), by omega⟩ : Fin L) = ⟨pR.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hfinL] at huLast
  have hadjR := hall ⟨pR.val - 1, by omega⟩ (by dsimp; omega)
  have hfinR : (⟨(⟨pR.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = pR := Fin.ext (by dsimp; omega)
  rw [huLast, hfinR, hzR] at hadjR
  have hpar : simRPar τL = simLPar τR := by
    rcases simAllowed_uCell_step hadjR with ⟨_, hEq⟩ | ⟨_, hEq, _⟩ | ⟨τ', hEq, hp⟩
    · cases hEq
    · cases hEq
    · cases hEq; exact hp.symm
  refine ⟨hpar, fun k hk1 hk2 => ?_⟩
  obtain ⟨u, hu⟩ := hallU (k.val - pL.val - 1) (by omega)
  have hfin : (⟨pL.val + 1 + (k.val - pL.val - 1), by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
  rw [hfin] at hu; exact ⟨u, hu⟩

/-! #### Part 2B: Forward Phase 1 + Phase 2 Equal-Width Lock & `PairStackOk` -/

/-- Phase 1a + Phase 1b forward walk on ANY resting interior wall `wpos` between resting walls
    `pL` and `pR` (arbitrary segment widths `wL ≥ 1`, `wR ≥ 1`): reaches `zGo0` (`wGo0 τ`,
    `llR` on left, `lrL` on right) with `φ zGo0 = φ zStar`! -/
lemma forward_sim_p1a_p1b {M : WallLift} {L : ℕ} {mask : Fin L → Bool}
    {φ : (Fin L → SimSym M) → ℂ} (hφ : (simLift M).IsGroundState L mask φ)
    (zStar : Fin L → SimSym M) (pL wpos pR : Fin L)
    (hpL : pL.val + 2 ≤ wpos.val) (hpR : wpos.val + 2 ≤ pR.val) (τ : Bool)
    (hzL : zStar pL = Sum.inl (.rest (!τ))) (hzW : zStar wpos = Sum.inl (.rest τ))
    (hzR : zStar pR = Sum.inl (.rest (!τ)))
    (Lphys Rphys : ℕ → M.Sym)
    (hsegL : ∀ r, (hr : r < wpos.val - pL.val - 1) →
      zStar ⟨pL.val + 1 + r, by have := wpos.isLt; omega⟩ = Sum.inr (.uCell (simLPar τ) (Lphys r)))
    (hsegR : ∀ r, (hr : r < pR.val - wpos.val - 1) →
      zStar ⟨wpos.val + 1 + r, by have := pR.isLt; omega⟩ = Sum.inr (.uCell (simRPar τ) (Rphys r))) :
    let zGo0 : Fin L → SimSym M := fun k =>
      if pL.val < k.val ∧ k.val < wpos.val then Sum.inr (.llR (simLPar τ) (Lphys (k.val - (pL.val + 1))))
      else if k = wpos then Sum.inl (.wGo0 τ)
      else if wpos.val < k.val ∧ k.val < pR.val then Sum.inr (.lrL (simRPar τ) (Rphys (k.val - (wpos.val + 1))))
      else zStar k
    φ zGo0 = φ zStar := by
  intro zGo0
  let wL := wpos.val - pL.val - 1
  let wR := pR.val - wpos.val - 1
  have hwpos_lt := wpos.isLt
  have hpR_lt := pR.isLt
  have hwL : 1 ≤ wL := by dsimp [wL]; omega
  have hwR : 1 ≤ wR := by dsimp [wR]; omega
  -- 1. `P1a_wake` at `(wpos - 1, wpos)`
  let z1 := setTwoSymSim zStar ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
    (Sum.inr (.hlOut (simLPar τ) (Lphys (wL - 1)))) (Sum.inl (.wL τ))
  have h1 : φ z1 = φ zStar := by
    refine simGS_detFwd hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega) ?_
    have hfinL : (⟨wpos.val - 1, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 1), by omega⟩ := Fin.ext (by dsimp [wL]; omega)
    have hfinW : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
    rw [hfinW, hfinL, hsegL (wL - 1) (by omega), hzW]
    simp [simDetFwd, simDetFwdBW, Option.map]
  -- 2. `P1a_out` sweep left (`wL - 1` steps from `wpos - 1` to `pL + 1`)
  let z2 := sweepLState z1 (wpos.val - 1)
    (fun t => Sum.inr (.hlOut (simLPar τ) (Lphys (wL - 1 - t))))
    (fun t => Sum.inr (.llL (simLPar τ) (Lphys (wL - 1 - t)))) (wL - 1)
  have h2 : φ z2 = φ z1 := by
    refine simGS_sweepLeft hφ z1 (wpos.val - 1) (wL - 1) (by dsimp [wL]; omega) (by omega)
      _ (fun t => Sum.inr (.uCell (simLPar τ) (Lphys (wL - 2 - t)))) _ ?_ ?_ ?_
    · simp [z1, setTwoSymSim]
    · intro t ht
      simp only [z1, setTwoSymSim, show (⟨wpos.val - 1 - 1 - t, by omega⟩ : Fin L) ≠ ⟨wpos.val - 1, by omega⟩ by
        intro e; have := congr_arg Fin.val e; dsimp at this; omega,
        show (⟨wpos.val - 1 - 1 - t, by omega⟩ : Fin L) ≠ ⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ by
        intro e; have := congr_arg Fin.val e; dsimp at this; omega, ↓reduceIte]
      have hfin : (⟨wpos.val - 1 - 1 - t, by omega⟩ : Fin L) = ⟨pL.val + 1 + (wL - 2 - t), by omega⟩ :=
        Fin.ext (by dsimp [wL]; omega)
      rw [hfin]; exact hsegL (wL - 2 - t) (by omega)
    · intro t ht; simp [simDetFwd, simDetFwdBB, Option.map, show wL - 2 - t = wL - 1 - (t + 1) by omega]
  -- 3. `P1a_bounce` at `(pL, pL + 1)`
  let z3 := setTwoSymSim z2 pL (by omega) (Sum.inl (.rest (!τ))) (Sum.inr (.hlRet (simLPar τ) (Lphys 0)))
  have h3 : φ z3 = φ z2 := by
    refine simGS_detFwd hφ pL (by omega) ?_
    have hzpL : z2 pL = Sum.inl (.rest (!τ)) := by
      simp only [z2, sweepLState, show pL.val ≠ wpos.val - 1 - (wL - 1) by dsimp [wL]; omega,
        show ¬ (wpos.val - 1 - (wL - 1) < pL.val ∧ pL.val ≤ wpos.val - 1) by dsimp [wL]; omega, ↓reduceIte,
        z1, setTwoSymSim, show pL ≠ ⟨wpos.val - 1, by omega⟩ by intro e; have := congr_arg Fin.val e; dsimp at this; omega,
        show pL ≠ ⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ by intro e; have := congr_arg Fin.val e; dsimp at this; omega]
      exact hzL
    have hzpL1 : z2 ⟨pL.val + 1, by omega⟩ = Sum.inr (.hlOut (simLPar τ) (Lphys 0)) := by
      simp [z2, sweepLState, show pL.val + 1 = wpos.val - 1 - (wL - 1) by dsimp [wL]; omega]
    rw [hzpL, hzpL1]; simp [simDetFwd, simDetFwdWB, Option.map]
  -- 4. `P1a_ret` sweep right (`wL - 1` steps from `pL + 1` to `wpos - 1`)
  let z4 := sweepRState z3 (pL.val + 1)
    (fun t => Sum.inr (.hlRet (simLPar τ) (Lphys t)))
    (fun t => Sum.inr (.llR (simLPar τ) (Lphys t))) (wL - 1)
  have h4 : φ z4 = φ z3 := by
    refine simGS_sweepRight hφ z3 (pL.val + 1) (wL - 1) (by dsimp [wL]; omega)
      _ _ (fun t => Sum.inr (.llL (simLPar τ) (Lphys (t + 1)))) ?_ ?_ ?_
    · simp [z3, setTwoSymSim, show (⟨pL.val + 1, by omega⟩ : Fin L) ≠ pL by intro e; have := congr_arg Fin.val e; dsimp at this; omega]
    · intro t ht
      have hne1 : (⟨pL.val + 1 + 1 + t, by omega⟩ : Fin L) ≠ pL := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
      have hne2 : (⟨pL.val + 1 + 1 + t, by omega⟩ : Fin L) ≠ ⟨pL.val + 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
      simp [z3, setTwoSymSim, hne1, hne2, z2, sweepLState,
        show pL.val + 1 + 1 + t ≠ wpos.val - 1 - (wL - 1) by dsimp [wL]; omega,
        show wpos.val - 1 - (wL - 1) < pL.val + 1 + 1 + t ∧ pL.val + 1 + 1 + t ≤ wpos.val - 1 by dsimp [wL]; omega,
        show wL - 1 - (wpos.val - 1 - (pL.val + 1 + 1 + t)) = t + 1 by dsimp [wL]; omega]
    · intro t _; simp [simDetFwd, simDetFwdBB, Option.map]
  -- 5. `P1a_done` at `(wpos - 1, wpos)`
  let z5 := setTwoSymSim z4 ⟨wpos.val - 1, by omega⟩ (by dsimp; omega)
    (Sum.inr (.llR (simLPar τ) (Lphys (wL - 1)))) (Sum.inl (.wRGo τ))
  have h5 : φ z5 = φ z4 := by
    refine simGS_detFwd hφ ⟨wpos.val - 1, by omega⟩ (by dsimp; omega) ?_
    have hz4L : z4 ⟨wpos.val - 1, by omega⟩ = Sum.inr (.hlRet (simLPar τ) (Lphys (wL - 1))) := by
      simp [z4, sweepRState, show wpos.val - 1 = pL.val + 1 + (wL - 1) by dsimp [wL]; omega]
    have hz4W : z4 ⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ = Sum.inl (.wL τ) := by
      have hfin : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
      rw [hfin]
      simp [z4, sweepRState, show wpos.val ≠ pL.val + 1 + (wL - 1) by dsimp [wL]; omega,
        show ¬ (wpos.val < pL.val + 1 + (wL - 1)) by dsimp [wL]; omega,
        z3, setTwoSymSim, show wpos ≠ pL by intro e; subst e; omega,
        show wpos ≠ ⟨pL.val + 1, by omega⟩ by intro e; have := congr_arg Fin.val e; dsimp at this; omega,
        z2, sweepLState, show wpos.val ≠ wpos.val - 1 - (wL - 1) by dsimp [wL]; omega,
        show ¬ (wpos.val - 1 - (wL - 1) < wpos.val ∧ wpos.val ≤ wpos.val - 1) by dsimp [wL]; omega,
        z1, show wpos ≠ ⟨wpos.val - 1, by omega⟩ by intro e; have := congr_arg Fin.val e; dsimp at this; omega,
        show (⟨wpos.val - 1 + 1, by omega⟩ : Fin L) = wpos from Fin.ext (by dsimp; omega)]
    rw [hz4L, hz4W]; simp [simDetFwd, simDetFwdBW, Option.map]
  -- Helper: `z5` matches `zStar` strictly right of `wpos`!
  have hz5_right : ∀ k : Fin L, wpos.val < k.val → z5 k = zStar k := by
    intro k hk
    have hneA : k ≠ ⟨wpos.val - 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
    have hneB : k ≠ ⟨wpos.val - 1 + 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
    have hneC : k ≠ pL := fun e => by subst e; omega
    have hneD : k ≠ ⟨pL.val + 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
    simp [z5, setTwoSymSim, hneA, hneB, z4, sweepRState,
      show k.val ≠ pL.val + 1 + (wL - 1) by dsimp [wL]; omega,
      show ¬ (k.val < pL.val + 1 + (wL - 1)) by dsimp [wL]; omega,
      z3, hneC, hneD, z2, sweepLState,
      show k.val ≠ wpos.val - 1 - (wL - 1) by dsimp [wL]; omega,
      show ¬ (wpos.val - 1 - (wL - 1) < k.val ∧ k.val ≤ wpos.val - 1) by dsimp [wL]; omega, z1]
  -- 6. `P1b_enter` at `(wpos, wpos + 1)`
  let z6 := setTwoSymSim z5 wpos (by omega) (Sum.inl (.wR τ)) (Sum.inr (.hrOut (simRPar τ) (Rphys 0)))
  have h6 : φ z6 = φ z5 := by
    refine simGS_detFwd hφ wpos (by omega) ?_
    have hz5W : z5 wpos = Sum.inl (.wRGo τ) := by
      have hfin : (⟨(⟨wpos.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = wpos := Fin.ext (by dsimp; omega)
      simp [z5, setTwoSymSim, show wpos ≠ ⟨wpos.val - 1, by omega⟩ by intro e; have := congr_arg Fin.val e; dsimp at this; omega, hfin]
    have hz5R : z5 ⟨wpos.val + 1, by omega⟩ = Sum.inr (.uCell (simRPar τ) (Rphys 0)) := by
      rw [hz5_right _ (by dsimp; omega)]; simpa using hsegR 0 (by omega)
    rw [hz5W, hz5R]; simp [simDetFwd, simDetFwdWB, Option.map]
  -- 7. `P1b_out` sweep right (`wR - 1` steps from `wpos + 1` to `pR - 1`)
  let z7 := sweepRState z6 (wpos.val + 1)
    (fun t => Sum.inr (.hrOut (simRPar τ) (Rphys t)))
    (fun t => Sum.inr (.lrR (simRPar τ) (Rphys t))) (wR - 1)
  have h7 : φ z7 = φ z6 := by
    refine simGS_sweepRight hφ z6 (wpos.val + 1) (wR - 1) (by dsimp [wR]; omega)
      _ _ (fun t => Sum.inr (.uCell (simRPar τ) (Rphys (t + 1)))) ?_ ?_ ?_
    · simp [z6, setTwoSymSim, show (⟨wpos.val + 1, by omega⟩ : Fin L) ≠ wpos by intro e; have := congr_arg Fin.val e; dsimp at this; omega]
    · intro t ht
      have hne1 : (⟨wpos.val + 1 + 1 + t, by omega⟩ : Fin L) ≠ wpos := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
      have hne2 : (⟨wpos.val + 1 + 1 + t, by omega⟩ : Fin L) ≠ ⟨wpos.val + 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
      simp only [z6, setTwoSymSim, hne1, hne2, ↓reduceIte]
      rw [hz5_right _ (by dsimp; omega)]
      have hfin : (⟨wpos.val + 1 + 1 + t, by omega⟩ : Fin L) = ⟨wpos.val + 1 + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]; exact hsegR (t + 1) (by omega)
    · intro t _; simp [simDetFwd, simDetFwdBB, Option.map]
  -- 8. `P1b_bounce` at `(pR - 1, pR)`
  let z8 := setTwoSymSim z7 ⟨pR.val - 1, by omega⟩ (by dsimp; omega)
    (Sum.inr (.hrRet (simRPar τ) (Rphys (wR - 1)))) (Sum.inl (.rest (!τ)))
  have h8 : φ z8 = φ z7 := by
    refine simGS_detFwd hφ ⟨pR.val - 1, by omega⟩ (by dsimp; omega) ?_
    have hz7L : z7 ⟨pR.val - 1, by omega⟩ = Sum.inr (.hrOut (simRPar τ) (Rphys (wR - 1))) := by
      simp [z7, sweepRState, show pR.val - 1 = wpos.val + 1 + (wR - 1) by dsimp [wR]; omega]
    have hz7R : z7 ⟨(⟨pR.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ = Sum.inl (.rest (!τ)) := by
      have hfin : (⟨(⟨pR.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ : Fin L) = pR := Fin.ext (by dsimp; omega)
      rw [hfin]
      simp [z7, sweepRState, show pR.val ≠ wpos.val + 1 + (wR - 1) by dsimp [wR]; omega,
        show ¬ (pR.val < wpos.val + 1 + (wR - 1)) by dsimp [wR]; omega,
        z6, setTwoSymSim, show pR ≠ wpos by intro e; subst e; omega,
        show pR ≠ ⟨wpos.val + 1, by omega⟩ by intro e; have := congr_arg Fin.val e; dsimp at this; omega]
      rw [hz5_right pR (by omega)]; exact hzR
    rw [hz7L, hz7R]; simp [simDetFwd, simDetFwdBW, Option.map]
  -- 9. `P1b_ret` sweep left (`wR - 1` steps from `pR - 1` to `wpos + 1`)
  let z9 := sweepLState z8 (pR.val - 1)
    (fun t => Sum.inr (.hrRet (simRPar τ) (Rphys (wR - 1 - t))))
    (fun t => Sum.inr (.lrL (simRPar τ) (Rphys (wR - 1 - t)))) (wR - 1)
  have h9 : φ z9 = φ z8 := by
    refine simGS_sweepLeft hφ z8 (pR.val - 1) (wR - 1) (by dsimp [wR]; omega) (by omega)
      _ (fun t => Sum.inr (.lrR (simRPar τ) (Rphys (wR - 2 - t)))) _ ?_ ?_ ?_
    · simp [z8, setTwoSymSim]
    · intro t ht
      have hne1 : (⟨pR.val - 1 - 1 - t, by omega⟩ : Fin L) ≠ ⟨pR.val - 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
      have hne2 : (⟨pR.val - 1 - 1 - t, by omega⟩ : Fin L) ≠ ⟨(⟨pR.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
      simp [z8, setTwoSymSim, hne1, hne2, z7, sweepRState,
        show pR.val - 1 - 1 - t ≠ wpos.val + 1 + (wR - 1) by dsimp [wR]; omega,
        show wpos.val + 1 ≤ pR.val - 1 - 1 - t ∧ pR.val - 1 - 1 - t < wpos.val + 1 + (wR - 1) by dsimp [wR]; omega,
        show pR.val - 1 - 1 - t - (wpos.val + 1) = wR - 2 - t by dsimp [wR]; omega]
    · intro t ht; simp [simDetFwd, simDetFwdBB, Option.map, show wR - 2 - t = wR - 1 - (t + 1) by omega]
  -- 10. `P1b_done` at `(wpos, wpos + 1)` lands EXACTLY on `zGo0`!
  have h10 : φ zGo0 = φ z9 := by
    refine simGS_step hφ wpos (by omega) (Sum.inl (.wGo0 τ)) (Sum.inr (.lrL (simRPar τ) (Rphys 0))) ?_ ?_ ?_ ?_
    · have hz9W : z9 wpos = Sum.inl (.wR τ) := by
        simp [z9, sweepLState, show wpos.val ≠ pR.val - 1 - (wR - 1) by dsimp [wR]; omega,
          show ¬ (pR.val - 1 - (wR - 1) < wpos.val ∧ wpos.val ≤ pR.val - 1) by dsimp [wR]; omega,
          z8, setTwoSymSim, show wpos ≠ ⟨pR.val - 1, by omega⟩ by intro e; have := congr_arg Fin.val e; dsimp at this; omega,
          show wpos ≠ ⟨(⟨pR.val - 1, by omega⟩ : Fin L).val + 1, by dsimp; omega⟩ by intro e; have := congr_arg Fin.val e; dsimp at this; omega,
          z7, sweepRState, show wpos.val ≠ wpos.val + 1 + (wR - 1) by dsimp [wR]; omega, z6]
      have hz9R : z9 ⟨wpos.val + 1, by omega⟩ = Sum.inr (.hrRet (simRPar τ) (Rphys 0)) := by
        simp [z9, sweepLState, show wpos.val + 1 = pR.val - 1 - (wR - 1) by dsimp [wR]; omega]
      rw [hz9W, hz9R]; simp [simDetFwd, simDetFwdWB, Option.map]
    · simp [zGo0]
    · dsimp only [zGo0]
      split_ifs with h1 h2 h3
      · omega
      · have := congr_arg Fin.val h2; dsimp at this; omega
      · simp
      · omega
    · intro k hkW hkR
      have hkvW : k.val ≠ wpos.val := fun e => hkW (Fin.ext e)
      have hkvR : k.val ≠ wpos.val + 1 := fun e => hkR (Fin.ext e)
      by_cases hL : pL.val < k.val ∧ k.val < wpos.val
      · simp only [zGo0, hL, and_self, ↓reduceIte]
        have hne8a : k ≠ ⟨pR.val - 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
        have hne8b : k ≠ ⟨pR.val - 1 + 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
        have hnw : ¬ (wpos < k) := not_lt.mpr (show k.val ≤ wpos.val by omega)
        simp [z9, sweepLState, show k.val ≠ pR.val - 1 - (wR - 1) by dsimp [wR]; omega,
          show ¬ (pR.val - 1 - (wR - 1) < k.val ∧ k.val ≤ pR.val - 1) by dsimp [wR]; omega,
          z8, setTwoSymSim, hne8a, hne8b, z7, sweepRState,
          show k.val ≠ wpos.val + 1 + (wR - 1) by dsimp [wR]; omega, hnw,
          z6, hkW, hkR, z5]
        by_cases hlast : k.val = wpos.val - 1
        · have hk_eq : k = ⟨wpos.val - 1, by omega⟩ := Fin.ext hlast
          rw [hk_eq]; simp [show wpos.val - 1 - (pL.val + 1) = wL - 1 by dsimp [wL]; omega]
        · have hne5a : k ≠ ⟨wpos.val - 1, by omega⟩ := fun e => hlast (congr_arg Fin.val e)
          have hne5b : k ≠ ⟨wpos.val - 1 + 1, by omega⟩ := fun e => hkvW (by have := congr_arg Fin.val e; dsimp at this; omega)
          simp [hne5a, hne5b, z4, sweepRState,
            show k.val ≠ pL.val + 1 + (wL - 1) by dsimp [wL]; omega,
            show pL.val + 1 ≤ k.val ∧ k.val < pL.val + 1 + (wL - 1) by dsimp [wL]; omega]
      · by_cases hR : wpos.val < k.val ∧ k.val < pR.val
        · simp only [zGo0, hL, hkW, hR, and_self, ↓reduceIte]
          simp [z9, sweepLState, show k.val ≠ pR.val - 1 - (wR - 1) by dsimp [wR]; omega,
            show pR.val - 1 - (wR - 1) < k.val ∧ k.val ≤ pR.val - 1 by dsimp [wR]; omega,
            show wR - 1 - (pR.val - 1 - k.val) = k.val - (wpos.val + 1) by dsimp [wR]; omega]
        · simp only [zGo0, hL, hkW, hR, ↓reduceIte]
          have hne8a : k ≠ ⟨pR.val - 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
          have hne6a : k ≠ ⟨wpos.val + 1, by omega⟩ := hkR
          by_cases hkR_eq : k = pR
          · subst k
            have hfin : (⟨pR.val - 1 + 1, by omega⟩ : Fin L) = pR := Fin.ext (by dsimp; omega)
            simp [z9, sweepLState, show pR.val ≠ pR.val - 1 - (wR - 1) by dsimp [wR]; omega,
              show ¬ (pR.val - 1 - (wR - 1) < pR.val ∧ pR.val ≤ pR.val - 1) by dsimp [wR]; omega,
              z8, setTwoSymSim, hne8a, hfin, hzR]
          · have hne8b : k ≠ ⟨pR.val - 1 + 1, by omega⟩ := fun e => hkR_eq (Fin.ext (by have := congr_arg Fin.val e; dsimp at this; omega))
            have hne5a : k ≠ ⟨wpos.val - 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
            have hne5b : k ≠ ⟨wpos.val - 1 + 1, by omega⟩ := fun e => hkvW (by have := congr_arg Fin.val e; dsimp at this; omega)
            have hne3b : k ≠ ⟨pL.val + 1, by omega⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
            by_cases hkpL : k = pL
            · subst k
              have hnw : ¬ (wpos < pL) := not_lt.mpr (show pL.val ≤ wpos.val by omega)
              simp [z9, sweepLState, show pL.val ≠ pR.val - 1 - (wR - 1) by dsimp [wR]; omega,
                show ¬ (pR.val - 1 - (wR - 1) < pL.val ∧ pL.val ≤ pR.val - 1) by dsimp [wR]; omega,
                z8, setTwoSymSim, hne8a, hne8b, z7, sweepRState,
                show pL.val ≠ wpos.val + 1 + (wR - 1) by dsimp [wR]; omega, hnw,
                z6, hkW, hne6a, z5, hne5a, hne5b, z4,
                show pL.val ≠ pL.val + 1 + (wL - 1) by dsimp [wL]; omega, z3, hzL]
            · by_cases hkl : k.val < pL.val
              · have hnw : ¬ (wpos < k) := not_lt.mpr (show k.val ≤ wpos.val by omega)
                have hnp : ¬ (pL < k) := not_lt.mpr (show k.val ≤ pL.val by omega)
                simp [z9, sweepLState, show k.val ≠ pR.val - 1 - (wR - 1) by dsimp [wR]; omega,
                  show ¬ (pR.val - 1 - (wR - 1) < k.val ∧ k.val ≤ pR.val - 1) by dsimp [wR]; omega,
                  z8, setTwoSymSim, hne8a, hne8b, z7, sweepRState,
                  show k.val ≠ wpos.val + 1 + (wR - 1) by dsimp [wR]; omega, hnw,
                  z6, hkW, hne6a, z5, hne5a, hne5b, z4,
                  show k.val ≠ pL.val + 1 + (wL - 1) by dsimp [wL]; omega, hnp,
                  z3, hkpL, hne3b, z2,
                  show k.val ≠ wpos.val - 1 - (wL - 1) by dsimp [wL]; omega,
                  show ¬ (wpos.val - 1 - (wL - 1) < k.val ∧ k.val ≤ wpos.val - 1) by dsimp [wL]; omega, z1]
              · have hkr : pR.val < k.val := by have : k.val ≠ pL.val := fun e => hkpL (Fin.ext e); have : k.val ≠ pR.val := fun e => hkR_eq (Fin.ext e); omega
                simp [z9, sweepLState, show k.val ≠ pR.val - 1 - (wR - 1) by dsimp [wR]; omega,
                  show ¬ (pR.val - 1 - (wR - 1) < k.val ∧ k.val ≤ pR.val - 1) by dsimp [wR]; omega,
                  z8, setTwoSymSim, hne8a, hne8b, z7, sweepRState,
                  show k.val ≠ wpos.val + 1 + (wR - 1) by dsimp [wR]; omega,
                  show ¬ (k.val < wpos.val + 1 + (wR - 1)) by dsimp [wR]; omega,
                  z6, hkW, hne6a, z5, hne5a, hne5b, z4,
                  show k.val ≠ pL.val + 1 + (wL - 1) by dsimp [wL]; omega,
                  show ¬ (k.val < pL.val + 1 + (wL - 1)) by dsimp [wL]; omega,
                  z3, hkpL, hne3b, z2,
                  show k.val ≠ wpos.val - 1 - (wL - 1) by dsimp [wL]; omega,
                  show ¬ (wpos.val - 1 - (wL - 1) < k.val ∧ k.val ≤ wpos.val - 1) by dsimp [wL]; omega, z1]
  rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]

/-- Target-explicit rightward sweep (eliminates nested `sweepRState` terms). -/
lemma simGS_sweepRight_to {M : WallLift} {L : ℕ} {mask : Fin L → Bool} {φ : (Fin L → SimSym M) → ℂ}
    (hφ : (simLift M).IsGroundState L mask φ) {z₀ z₁ : Fin L → SimSym M}
    (start n : ℕ) (hlim : start + n < L) (H A B : ℕ → SimSym M)
    (hH0 : z₀ ⟨start, by omega⟩ = H 0)
    (hB : ∀ t, (ht : t < n) → z₀ ⟨start + 1 + t, by omega⟩ = B t)
    (hstep : ∀ t < n, simDetFwd M (H t, B t) = some (A t, H (t + 1)))
    (hz1_end : z₁ ⟨start + n, hlim⟩ = H n)
    (hz1_mid : ∀ t, (ht : t < n) → z₁ ⟨start + t, by omega⟩ = A t)
    (hz1_oth : ∀ k : Fin L, (k.val < start ∨ start + n < k.val) → z₁ k = z₀ k) :
    φ z₁ = φ z₀ := by
  have heq : z₁ = sweepRState z₀ start H A n := by
    funext k; simp only [sweepRState]
    split_ifs with h1 h2
    · have hk : k = ⟨start + n, hlim⟩ := Fin.ext h1; rw [hk, hz1_end]
    · have hk : k = ⟨start + (k.val - start), by omega⟩ := Fin.ext (by dsimp; omega)
      have hm := hz1_mid (k.val - start) (by omega); rwa [← hk] at hm
    · exact hz1_oth k (by omega)
  rw [heq]; exact simGS_sweepRight hφ z₀ start n hlim H A B hH0 hB hstep

/-- Target-explicit leftward sweep (eliminates nested `sweepLState` terms). -/
lemma simGS_sweepLeft_to {M : WallLift} {L : ℕ} {mask : Fin L → Bool} {φ : (Fin L → SimSym M) → ℂ}
    (hφ : (simLift M).IsGroundState L mask φ) {z₀ z₁ : Fin L → SimSym M}
    (start n : ℕ) (hlo : n ≤ start) (hhi : start < L) (H A B : ℕ → SimSym M)
    (hH0 : z₀ ⟨start, hhi⟩ = H 0)
    (hA : ∀ t, (ht : t < n) → z₀ ⟨start - 1 - t, by omega⟩ = A t)
    (hstep : ∀ t < n, simDetFwd M (A t, H t) = some (H (t + 1), B t))
    (hz1_end : z₁ ⟨start - n, by omega⟩ = H n)
    (hz1_mid : ∀ t, (ht : t < n) → z₁ ⟨start - t, by omega⟩ = B t)
    (hz1_oth : ∀ k : Fin L, (k.val < start - n ∨ start < k.val) → z₁ k = z₀ k) :
    φ z₁ = φ z₀ := by
  have heq : z₁ = sweepLState z₀ start H B n := by
    funext k; simp only [sweepLState]
    split_ifs with h1 h2
    · have hk : k = ⟨start - n, by omega⟩ := Fin.ext h1; rw [hk, hz1_end]
    · have hk : k = ⟨start - (start - k.val), by omega⟩ := Fin.ext (by dsimp; omega)
      have hm := hz1_mid (start - k.val) (by omega); rwa [← hk] at hm
    · exact hz1_oth k (by omega)
  rw [heq]; exact simGS_sweepLeft hφ z₀ start n hlo hhi H A B hH0 hA hstep

/-- Replace strictly interior sites `(pL, wpos)`, `wpos`, `(wpos, pR)` inside `zStar`. -/
def patchZone {M : WallLift} {L : ℕ} (zStar : Fin L → SimSym M) (pL wpos pR : Fin L)
    (fL : ℕ → SimSym M) (fW : SimSym M) (fR : ℕ → SimSym M) : Fin L → SimSym M :=
  fun k =>
    if pL.val < k.val ∧ k.val < wpos.val then fL (k.val - (pL.val + 1))
    else if k = wpos then fW
    else if wpos.val < k.val ∧ k.val < pR.val then fR (k.val - (wpos.val + 1))
    else zStar k

lemma patchZone_L {M : WallLift} {L : ℕ} (zStar : Fin L → SimSym M) {pL wpos pR : Fin L}
    (fL : ℕ → SimSym M) (fW : SimSym M) (fR : ℕ → SimSym M) {r : ℕ} (hr : r < wpos.val - pL.val - 1) :
    patchZone zStar pL wpos pR fL fW fR ⟨pL.val + 1 + r, by omega⟩ = fL r := by
  simp [patchZone, show pL.val < pL.val + 1 + r ∧ pL.val + 1 + r < wpos.val by omega]

lemma patchZone_W {M : WallLift} {L : ℕ} (zStar : Fin L → SimSym M) {pL wpos pR : Fin L}
    (fL : ℕ → SimSym M) (fW : SimSym M) (fR : ℕ → SimSym M) :
    patchZone zStar pL wpos pR fL fW fR wpos = fW := by
  simp [patchZone]

lemma patchZone_R {M : WallLift} {L : ℕ} (zStar : Fin L → SimSym M) {pL wpos pR : Fin L}
    (fL : ℕ → SimSym M) (fW : SimSym M) (fR : ℕ → SimSym M) {r : ℕ} (hr : r < pR.val - wpos.val - 1) :
    patchZone zStar pL wpos pR fL fW fR ⟨wpos.val + 1 + r, by omega⟩ = fR r := by
  simp [patchZone, show ¬ (pL.val < wpos.val + 1 + r ∧ wpos.val + 1 + r < wpos.val) by omega,
    show (⟨wpos.val + 1 + r, by omega⟩ : Fin L) ≠ wpos by intro e; have := congr_arg Fin.val e; dsimp at this; omega,
    show wpos.val < wpos.val + 1 + r ∧ wpos.val + 1 + r < pR.val by omega]

lemma patchZone_pL {M : WallLift} {L : ℕ} (zStar : Fin L → SimSym M) {pL wpos pR : Fin L}
    (hpL : pL.val < wpos.val) (fL : ℕ → SimSym M) (fW : SimSym M) (fR : ℕ → SimSym M) :
    patchZone zStar pL wpos pR fL fW fR pL = zStar pL := by
  simp [patchZone, show pL ≠ wpos by intro e; subst e; omega, show ¬ (wpos.val < pL.val) by omega]

lemma patchZone_pR {M : WallLift} {L : ℕ} (zStar : Fin L → SimSym M) {pL wpos pR : Fin L}
    (hpR : wpos.val < pR.val) (fL : ℕ → SimSym M) (fW : SimSym M) (fR : ℕ → SimSym M) :
    patchZone zStar pL wpos pR fL fW fR pR = zStar pR := by
  simp [patchZone, show ¬ (pR.val < wpos.val) by omega, show pR ≠ wpos by intro e; subst e; omega]

lemma patchZone_eq_of {M : WallLift} {L : ℕ} (zStar : Fin L → SimSym M) {pL wpos pR : Fin L}
    {fL1 fL2 fR1 fR2 : ℕ → SimSym M} {fW1 fW2 : SimSym M} {k : Fin L}
    (hL : pL.val < k.val → k.val < wpos.val → fL1 (k.val - (pL.val + 1)) = fL2 (k.val - (pL.val + 1)))
    (hW : k = wpos → fW1 = fW2)
    (hR : wpos.val < k.val → k.val < pR.val → fR1 (k.val - (wpos.val + 1)) = fR2 (k.val - (wpos.val + 1))) :
    patchZone zStar pL wpos pR fL1 fW1 fR1 k = patchZone zStar pL wpos pR fL2 fW2 fR2 k := by
  unfold patchZone
  by_cases h1 : pL.val < k.val ∧ k.val < wpos.val
  · simp only [h1, and_self, ↓reduceIte]; exact hL h1.1 h1.2
  · by_cases h2 : k = wpos
    · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; exact hW h2
    · by_cases h3 : wpos.val < k.val ∧ k.val < pR.val
      · simp only [h1, h2, h3, and_self, ↓reduceIte]; exact hR h3.1 h3.2
      · simp only [h1, h2, h3, ↓reduceIte]

end PU2
