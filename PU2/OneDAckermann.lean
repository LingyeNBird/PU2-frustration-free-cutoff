module

public import PU2.AckermannCore

@[expose] public section


/-!
# PU2.OneDAckermann: Higher-Order Functor `SimLift_v3` & Exact Lower Bound

This module implements the red-team-survived higher-order endomorphism
`simLift : WallLift → WallLift` (`SimLift_v3`) which maps any wall-mask-preserving
2-local system `M` with growth `f` to a quadratic-size system `simLift M` of dimension
`28 * M.dim^2 + 57 * M.dim + 23` (`≤ 30 * M.dim^2` for `M.dim ≥ 30`) that simulates
the full `w`-level iterated stack `IsStackGroundState M w K` — promoting `f ↦ (w ↦ f^[w] 1)`
and shattering Wave 4's `tower(Ω(log d))` barrier to Pentation `F_4(Ω(log d))` and
non-primitive-recursive Ackermann `F_{Ω(log log d)}(Ω(log log d))`!

## Contents of Part 1 (`PU2.OneDAckermann`)
1. **Alphabet & Exact Cardinality**: `SimWall M` (`8 * C + 21` states),
   `SimBody M` (`28 * C^2 + 49 * C + 2` states), `SimSym M := SimWall M ⊕ SimBody M`
   (`28 * C^2 + 57 * C + 23` states).
2. **Local Grammar & Rewrite Rules**: `simAllowed M`, `simDetFwd M`, 1-step time-symmetric
   `simBridge M`, `simRew M`, and the `WallLift` endomorphism `simLift : WallLift → WallLift`.
3. **Single-Wall Clock & Black-Box Ground-State Lower Bound (`simLift_hasPeriodicGS`)**:
   Lifts any `IsStackGroundState M w K ψ` to `(simLift M).IsGroundState ((K + 2) * (w + 1) - 1)
   (periodicMask w (K + 2)) Ψ`.

Part 2 (`PU2.OneDAckermannPart2`) proves the deterministic backward-collapse upper bound
(`simLift_frustOfBoundedRuns`) and derives all 8 flagship Pentation & Ackermann theorems
across 1D open, 1D periodic, 2D open, 2D periodic, and graded quadratic algebras (`QuadAlg`).
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: `SimLift_v3` Alphabet (`SimWall`, `SimBody`) & Exact Cardinality -/

/-- Segment parity convention (matching `OneDTower`):
    - Wall type `τ : Bool`: `false` = `'L'` (IO: left parity `'O' = true`, right parity `'E' = false`),
      `true` = `'R'` (OI: left parity `'E' = false`, right parity `'O' = true`).
    - Segment parity `p : Bool`: `false` = `'E'`, `true` = `'O'`. -/
@[simp] def simLPar (τ : Bool) : Bool := !τ
@[simp] def simRPar (τ : Bool) : Bool := τ

/-- Wall states of `SimLift_v3(M)`: `8 * M.dim + 21` states total. -/
inductive SimWall (M : WallLift) where
  | rest (τ : Bool)
  | wL (τ : Bool)
  | wRGo (τ : Bool)
  | wR (τ : Bool)
  | wGo0 (τ : Bool)
  | wWaitL (τ : Bool)
  | wWaitR (τ : Bool)
  | wEndR (τ : Bool)
  | wGo (τ st : Bool)
  | wToR (τ st : Bool) (a : M.Sym)
  | wToL (τ st : Bool) (a : M.Sym)
  | wEndWaitL
  deriving DecidableEq

/-- Body states of `SimLift_v3(M)`: `28 * M.dim^2 + 49 * M.dim + 2` states total. -/
inductive SimBody (M : WallLift) where
  -- Common to both parities `p ∈ {'E' = false, 'O' = true}`
  | slWait (p : Bool)
  | uCell (p : Bool) (u : M.Sym)
  | llL (p : Bool) (u : M.Sym)
  | llR (p : Bool) (u : M.Sym)
  | hlOut (p : Bool) (u : M.Sym)
  | hlRet (p : Bool) (u : M.Sym)
  | lrR (p : Bool) (u : M.Sym)
  | lrL (p : Bool) (u : M.Sym)
  | hrOut (p : Bool) (u : M.Sym)
  | hrRet (p : Bool) (u : M.Sym)
  | hPair (p st : Bool) (a u : M.Sym)
  -- Parity `'O'` (`p = true`): IO left segment + OI right segment
  | slRO (u : M.Sym) (o : Bool)
  | slLO (u : M.Sym)
  | hPickLO (st : Bool) (u : M.Sym) (o : Bool)
  | hDoneLO (st : Bool) (u : M.Sym)
  | hToRLO (st : Bool) (u a : M.Sym)
  | hRetLLO (st : Bool) (u a : M.Sym)
  | hEndLO (u : M.Sym) (o : Bool)
  | srLO (u : M.Sym) (su : Bool)
  | hToRRO (st : Bool) (u a : M.Sym)
  | hRetLRO (st : Bool) (u a : M.Sym)
  -- Parity `'E'` (`p = false`): OI left segment + IO right segment
  | slRE (u : M.Sym)
  | hPickL0E (u : M.Sym)
  | hPickLE (st : Bool) (u : M.Sym)
  | hAtLE (st : Bool) (u : M.Sym)
  | hDoneLE (st : Bool) (u : M.Sym)
  | hToRLE (st : Bool) (u a : M.Sym)
  | hRetLLE (st : Bool) (u a : M.Sym)
  | srRE (u : M.Sym) (su : Bool)
  | srLE (u : M.Sym) (su o : Bool)
  | hChkRE (u : M.Sym) (su o : Bool)
  | hToRRE (st : Bool) (u : M.Sym) (su o : Bool) (a : M.Sym)
  | hRetLRE (st : Bool) (u : M.Sym) (su : Bool) (a : M.Sym)
  deriving DecidableEq

/-- Combined `SimLift_v3(M)` alphabet (`28 * M.dim^2 + 57 * M.dim + 23` states). -/
abbrev SimSym (M : WallLift) := SimWall M ⊕ SimBody M

/-! #### Explicit `Fintype` Instances and Exact Cardinalities -/

def simWallEquiv (M : WallLift) : SimWall M ≃
    (Fin 8 × Bool) ⊕ (Bool × Bool) ⊕ (Bool × Bool × M.Sym) ⊕ (Bool × Bool × M.Sym) ⊕ Unit where
  toFun
    | .rest τ => Sum.inl (0, τ)
    | .wL τ => Sum.inl (1, τ)
    | .wRGo τ => Sum.inl (2, τ)
    | .wR τ => Sum.inl (3, τ)
    | .wGo0 τ => Sum.inl (4, τ)
    | .wWaitL τ => Sum.inl (5, τ)
    | .wWaitR τ => Sum.inl (6, τ)
    | .wEndR τ => Sum.inl (7, τ)
    | .wGo τ st => Sum.inr (Sum.inl (τ, st))
    | .wToR τ st a => Sum.inr (Sum.inr (Sum.inl (τ, st, a)))
    | .wToL τ st a => Sum.inr (Sum.inr (Sum.inr (Sum.inl (τ, st, a))))
    | .wEndWaitL => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl (0, τ) => .rest τ
    | Sum.inl (1, τ) => .wL τ
    | Sum.inl (2, τ) => .wRGo τ
    | Sum.inl (3, τ) => .wR τ
    | Sum.inl (4, τ) => .wGo0 τ
    | Sum.inl (5, τ) => .wWaitL τ
    | Sum.inl (6, τ) => .wWaitR τ
    | Sum.inl (7, τ) => .wEndR τ
    | Sum.inr (Sum.inl (τ, st)) => .wGo τ st
    | Sum.inr (Sum.inr (Sum.inl (τ, st, a))) => .wToR τ st a
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (τ, st, a)))) => .wToL τ st a
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .wEndWaitL
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨i, τ⟩ | ⟨τ, st⟩ | ⟨τ, st, a⟩ | ⟨τ, st, a⟩ | ⟨⟩
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl

instance (M : WallLift) : Fintype (SimWall M) := Fintype.ofEquiv _ (simWallEquiv M).symm

lemma card_simWall (M : WallLift) : Fintype.card (SimWall M) = 8 * M.dim + 21 := by
  rw [Fintype.card_congr (simWallEquiv M)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit, WallLift.dim, WallLift.wallCard, WallLift.bodyCard, WallLift.Sym]
  ring

/-- Compact 3-sector equivalence for `SimBody M` (keeps elaboration fast). -/
abbrev SimBodyRepr (M : WallLift) :=
  -- Sector 1 (Common): `2 + 18*C + 4*C^2`
  (Bool ⊕ (Fin 9 × Bool × M.Sym) ⊕ (Bool × Bool × M.Sym × M.Sym)) ⊕
  -- Sector 2 (Parity O): `13*C + 8*C^2`
  ((Fin 13 × M.Sym) ⊕ (Fin 8 × M.Sym × M.Sym)) ⊕
  -- Sector 3 (Parity E): `18*C + 16*C^2`
  ((Fin 18 × M.Sym) ⊕ (Fin 16 × M.Sym × M.Sym))

def simBodyEquiv (M : WallLift) : SimBody M ≃ SimBodyRepr M where
  toFun
    -- Sector 1
    | .slWait p => Sum.inl (Sum.inl p)
    | .uCell p u => Sum.inl (Sum.inr (Sum.inl (0, p, u)))
    | .llL p u => Sum.inl (Sum.inr (Sum.inl (1, p, u)))
    | .llR p u => Sum.inl (Sum.inr (Sum.inl (2, p, u)))
    | .hlOut p u => Sum.inl (Sum.inr (Sum.inl (3, p, u)))
    | .hlRet p u => Sum.inl (Sum.inr (Sum.inl (4, p, u)))
    | .lrR p u => Sum.inl (Sum.inr (Sum.inl (5, p, u)))
    | .lrL p u => Sum.inl (Sum.inr (Sum.inl (6, p, u)))
    | .hrOut p u => Sum.inl (Sum.inr (Sum.inl (7, p, u)))
    | .hrRet p u => Sum.inl (Sum.inr (Sum.inl (8, p, u)))
    | .hPair p st a u => Sum.inl (Sum.inr (Sum.inr (p, st, a, u)))
    -- Sector 2 (O, linear: 13*C)
    | .slRO u false => Sum.inr (Sum.inl (Sum.inl (0, u)))
    | .slRO u true => Sum.inr (Sum.inl (Sum.inl (1, u)))
    | .slLO u => Sum.inr (Sum.inl (Sum.inl (2, u)))
    | .hPickLO false u false => Sum.inr (Sum.inl (Sum.inl (3, u)))
    | .hPickLO false u true => Sum.inr (Sum.inl (Sum.inl (4, u)))
    | .hPickLO true u false => Sum.inr (Sum.inl (Sum.inl (5, u)))
    | .hPickLO true u true => Sum.inr (Sum.inl (Sum.inl (6, u)))
    | .hDoneLO false u => Sum.inr (Sum.inl (Sum.inl (7, u)))
    | .hDoneLO true u => Sum.inr (Sum.inl (Sum.inl (8, u)))
    | .hEndLO u false => Sum.inr (Sum.inl (Sum.inl (9, u)))
    | .hEndLO u true => Sum.inr (Sum.inl (Sum.inl (10, u)))
    | .srLO u false => Sum.inr (Sum.inl (Sum.inl (11, u)))
    | .srLO u true => Sum.inr (Sum.inl (Sum.inl (12, u)))
    -- Sector 2 (O, quadratic: 8*C^2)
    | .hToRLO false u a => Sum.inr (Sum.inl (Sum.inr (0, u, a)))
    | .hToRLO true u a => Sum.inr (Sum.inl (Sum.inr (1, u, a)))
    | .hRetLLO false u a => Sum.inr (Sum.inl (Sum.inr (2, u, a)))
    | .hRetLLO true u a => Sum.inr (Sum.inl (Sum.inr (3, u, a)))
    | .hToRRO false u a => Sum.inr (Sum.inl (Sum.inr (4, u, a)))
    | .hToRRO true u a => Sum.inr (Sum.inl (Sum.inr (5, u, a)))
    | .hRetLRO false u a => Sum.inr (Sum.inl (Sum.inr (6, u, a)))
    | .hRetLRO true u a => Sum.inr (Sum.inl (Sum.inr (7, u, a)))
    -- Sector 3 (E, linear: 18*C)
    | .slRE u => Sum.inr (Sum.inr (Sum.inl (0, u)))
    | .hPickL0E u => Sum.inr (Sum.inr (Sum.inl (1, u)))
    | .hPickLE false u => Sum.inr (Sum.inr (Sum.inl (2, u)))
    | .hPickLE true u => Sum.inr (Sum.inr (Sum.inl (3, u)))
    | .hAtLE false u => Sum.inr (Sum.inr (Sum.inl (4, u)))
    | .hAtLE true u => Sum.inr (Sum.inr (Sum.inl (5, u)))
    | .hDoneLE false u => Sum.inr (Sum.inr (Sum.inl (6, u)))
    | .hDoneLE true u => Sum.inr (Sum.inr (Sum.inl (7, u)))
    | .srRE u false => Sum.inr (Sum.inr (Sum.inl (8, u)))
    | .srRE u true => Sum.inr (Sum.inr (Sum.inl (9, u)))
    | .srLE u false false => Sum.inr (Sum.inr (Sum.inl (10, u)))
    | .srLE u false true => Sum.inr (Sum.inr (Sum.inl (11, u)))
    | .srLE u true false => Sum.inr (Sum.inr (Sum.inl (12, u)))
    | .srLE u true true => Sum.inr (Sum.inr (Sum.inl (13, u)))
    | .hChkRE u false false => Sum.inr (Sum.inr (Sum.inl (14, u)))
    | .hChkRE u false true => Sum.inr (Sum.inr (Sum.inl (15, u)))
    | .hChkRE u true false => Sum.inr (Sum.inr (Sum.inl (16, u)))
    | .hChkRE u true true => Sum.inr (Sum.inr (Sum.inl (17, u)))
    -- Sector 3 (E, quadratic: 16*C^2)
    | .hToRLE false u a => Sum.inr (Sum.inr (Sum.inr (0, u, a)))
    | .hToRLE true u a => Sum.inr (Sum.inr (Sum.inr (1, u, a)))
    | .hRetLLE false u a => Sum.inr (Sum.inr (Sum.inr (2, u, a)))
    | .hRetLLE true u a => Sum.inr (Sum.inr (Sum.inr (3, u, a)))
    | .hToRRE false u false false a => Sum.inr (Sum.inr (Sum.inr (4, u, a)))
    | .hToRRE false u false true a => Sum.inr (Sum.inr (Sum.inr (5, u, a)))
    | .hToRRE false u true false a => Sum.inr (Sum.inr (Sum.inr (6, u, a)))
    | .hToRRE false u true true a => Sum.inr (Sum.inr (Sum.inr (7, u, a)))
    | .hToRRE true u false false a => Sum.inr (Sum.inr (Sum.inr (8, u, a)))
    | .hToRRE true u false true a => Sum.inr (Sum.inr (Sum.inr (9, u, a)))
    | .hToRRE true u true false a => Sum.inr (Sum.inr (Sum.inr (10, u, a)))
    | .hToRRE true u true true a => Sum.inr (Sum.inr (Sum.inr (11, u, a)))
    | .hRetLRE false u false a => Sum.inr (Sum.inr (Sum.inr (12, u, a)))
    | .hRetLRE false u true a => Sum.inr (Sum.inr (Sum.inr (13, u, a)))
    | .hRetLRE true u false a => Sum.inr (Sum.inr (Sum.inr (14, u, a)))
    | .hRetLRE true u true a => Sum.inr (Sum.inr (Sum.inr (15, u, a)))
  invFun
    | Sum.inl (Sum.inl p) => .slWait p
    | Sum.inl (Sum.inr (Sum.inl (0, p, u))) => .uCell p u
    | Sum.inl (Sum.inr (Sum.inl (1, p, u))) => .llL p u
    | Sum.inl (Sum.inr (Sum.inl (2, p, u))) => .llR p u
    | Sum.inl (Sum.inr (Sum.inl (3, p, u))) => .hlOut p u
    | Sum.inl (Sum.inr (Sum.inl (4, p, u))) => .hlRet p u
    | Sum.inl (Sum.inr (Sum.inl (5, p, u))) => .lrR p u
    | Sum.inl (Sum.inr (Sum.inl (6, p, u))) => .lrL p u
    | Sum.inl (Sum.inr (Sum.inl (7, p, u))) => .hrOut p u
    | Sum.inl (Sum.inr (Sum.inl (8, p, u))) => .hrRet p u
    | Sum.inl (Sum.inr (Sum.inr (p, st, a, u))) => .hPair p st a u
    | Sum.inr (Sum.inl (Sum.inl (0, u))) => .slRO u false
    | Sum.inr (Sum.inl (Sum.inl (1, u))) => .slRO u true
    | Sum.inr (Sum.inl (Sum.inl (2, u))) => .slLO u
    | Sum.inr (Sum.inl (Sum.inl (3, u))) => .hPickLO false u false
    | Sum.inr (Sum.inl (Sum.inl (4, u))) => .hPickLO false u true
    | Sum.inr (Sum.inl (Sum.inl (5, u))) => .hPickLO true u false
    | Sum.inr (Sum.inl (Sum.inl (6, u))) => .hPickLO true u true
    | Sum.inr (Sum.inl (Sum.inl (7, u))) => .hDoneLO false u
    | Sum.inr (Sum.inl (Sum.inl (8, u))) => .hDoneLO true u
    | Sum.inr (Sum.inl (Sum.inl (9, u))) => .hEndLO u false
    | Sum.inr (Sum.inl (Sum.inl (10, u))) => .hEndLO u true
    | Sum.inr (Sum.inl (Sum.inl (11, u))) => .srLO u false
    | Sum.inr (Sum.inl (Sum.inl (12, u))) => .srLO u true
    | Sum.inr (Sum.inl (Sum.inr (0, u, a))) => .hToRLO false u a
    | Sum.inr (Sum.inl (Sum.inr (1, u, a))) => .hToRLO true u a
    | Sum.inr (Sum.inl (Sum.inr (2, u, a))) => .hRetLLO false u a
    | Sum.inr (Sum.inl (Sum.inr (3, u, a))) => .hRetLLO true u a
    | Sum.inr (Sum.inl (Sum.inr (4, u, a))) => .hToRRO false u a
    | Sum.inr (Sum.inl (Sum.inr (5, u, a))) => .hToRRO true u a
    | Sum.inr (Sum.inl (Sum.inr (6, u, a))) => .hRetLRO false u a
    | Sum.inr (Sum.inl (Sum.inr (7, u, a))) => .hRetLRO true u a
    | Sum.inr (Sum.inr (Sum.inl (i, u))) =>
      match i.val with
      | 0 => .slRE u
      | 1 => .hPickL0E u
      | 2 => .hPickLE false u
      | 3 => .hPickLE true u
      | 4 => .hAtLE false u
      | 5 => .hAtLE true u
      | 6 => .hDoneLE false u
      | 7 => .hDoneLE true u
      | 8 => .srRE u false
      | 9 => .srRE u true
      | 10 => .srLE u false false
      | 11 => .srLE u false true
      | 12 => .srLE u true false
      | 13 => .srLE u true true
      | 14 => .hChkRE u false false
      | 15 => .hChkRE u false true
      | 16 => .hChkRE u true false
      | _ => .hChkRE u true true
    | Sum.inr (Sum.inr (Sum.inr (i, u, a))) =>
      match i.val with
      | 0 => .hToRLE false u a
      | 1 => .hToRLE true u a
      | 2 => .hRetLLE false u a
      | 3 => .hRetLLE true u a
      | 4 => .hToRRE false u false false a
      | 5 => .hToRRE false u false true a
      | 6 => .hToRRE false u true false a
      | 7 => .hToRRE false u true true a
      | 8 => .hToRRE true u false false a
      | 9 => .hToRRE true u false true a
      | 10 => .hToRRE true u true false a
      | 11 => .hToRRE true u true true a
      | 12 => .hRetLRE false u false a
      | 13 => .hRetLRE false u true a
      | 14 => .hRetLRE true u false a
      | _ => .hRetLRE true u true a
  left_inv x := by
    cases x with
    | slRO u o => cases o <;> rfl
    | hPickLO st u o => cases st <;> cases o <;> rfl
    | hDoneLO st u => cases st <;> rfl
    | hToRLO st u a => cases st <;> rfl
    | hRetLLO st u a => cases st <;> rfl
    | hEndLO u o => cases o <;> rfl
    | srLO u su => cases su <;> rfl
    | hToRRO st u a => cases st <;> rfl
    | hRetLRO st u a => cases st <;> rfl
    | hPickLE st u => cases st <;> rfl
    | hAtLE st u => cases st <;> rfl
    | hDoneLE st u => cases st <;> rfl
    | hToRLE st u a => cases st <;> rfl
    | hRetLLE st u a => cases st <;> rfl
    | srRE u su => cases su <;> rfl
    | srLE u su o => cases su <;> cases o <;> rfl
    | hChkRE u su o => cases su <;> cases o <;> rfl
    | hToRRE st u su o a => cases st <;> cases su <;> cases o <;> rfl
    | hRetLRE st u su a => cases st <;> cases su <;> rfl
    | _ => rfl
  right_inv x := by
    rcases x with (p | ⟨i, p, u⟩ | ⟨p, st, a, u⟩) | (⟨i, u⟩ | ⟨i, u, a⟩) | (⟨i, u⟩ | ⟨i, u, a⟩)
    · rfl
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

instance (M : WallLift) : Fintype (SimBody M) := Fintype.ofEquiv _ (simBodyEquiv M).symm

lemma card_simBody (M : WallLift) :
    Fintype.card (SimBody M) = 28 * M.dim ^ 2 + 49 * M.dim + 2 := by
  rw [Fintype.card_congr (simBodyEquiv M)]
  simp only [SimBodyRepr, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    WallLift.dim, WallLift.wallCard, WallLift.bodyCard, WallLift.Sym]
  ring

/-! ### Part 2: Classifiers, Allowed Grammar, Deterministic Rules & 1-Step Symmetric Bridge -/

@[simp] def SimWall.tau {M : WallLift} : SimWall M → Bool
  | .rest τ | .wL τ | .wRGo τ | .wR τ | .wGo0 τ | .wWaitL τ | .wWaitR τ
  | .wEndR τ | .wGo τ _ | .wToR τ _ _ | .wToL τ _ _ => τ
  | .wEndWaitL => false

@[simp] def SimWall.isRest {M : WallLift} : SimWall M → Bool
  | .rest _ => true
  | _ => false

@[simp] def SimWall.isLeftWall {M : WallLift} : SimWall M → Bool
  | .rest _ | .wL _ | .wRGo _ => true
  | _ => false

@[simp] def SimBody.par {M : WallLift} : SimBody M → Bool
  | .slWait p | .uCell p _ | .llL p _ | .llR p _ | .hlOut p _ | .hlRet p _
  | .lrR p _ | .lrL p _ | .hrOut p _ | .hrRet p _ | .hPair p _ _ _ => p
  | .slRO _ _ | .slLO _ | .hPickLO _ _ _ | .hDoneLO _ _ | .hToRLO _ _ _
  | .hRetLLO _ _ _ | .hEndLO _ _ | .srLO _ _ | .hToRRO _ _ _ | .hRetLRO _ _ _ => true
  | .slRE _ | .hPickL0E _ | .hPickLE _ _ | .hAtLE _ _ | .hDoneLE _ _
  | .hToRLE _ _ _ | .hRetLLE _ _ _ | .srRE _ _ | .srLE _ _ _ | .hChkRE _ _ _
  | .hToRRE _ _ _ _ _ | .hRetLRE _ _ _ _ => false

@[simp] def SimBody.isL {M : WallLift} : SimBody M → Bool
  | .slWait _ | .llL _ _ | .llR _ _ | .hlOut _ _ | .hlRet _ _
  | .slRO _ _ | .slLO _ | .hPickLO _ _ _ | .hDoneLO _ _ | .hToRLO _ _ _
  | .hRetLLO _ _ _ | .hEndLO _ _
  | .slRE _ | .hPickL0E _ | .hPickLE _ _ | .hAtLE _ _ | .hDoneLE _ _
  | .hToRLE _ _ _ | .hRetLLE _ _ _ => true
  | _ => false

@[simp] def SimBody.isR {M : WallLift} : SimBody M → Bool
  | .lrR _ _ | .lrL _ _ | .hrOut _ _ | .hrRet _ _ | .hPair _ _ _ _
  | .srLO _ _ | .hToRRO _ _ _ | .hRetLRO _ _ _
  | .srRE _ _ | .srLE _ _ _ | .hChkRE _ _ _
  | .hToRRE _ _ _ _ _ | .hRetLRE _ _ _ _ => true
  | _ => false

/-- Check whether `H_pair` carries an allowed base pair when `st = false`. -/
@[simp] def SimBody.pairValid (M : WallLift) : SimBody M → Bool
  | .hPair _ false a b => M.allowed a b
  | _ => true

/-- Exact allowed nearest-neighbour bigrams of `SimLift_v3(M)`, matching
    `probe/w5_tm_simlift_full.py` (`allowed(a, b)`) rule-for-rule. -/
def simAllowed (M : WallLift) : SimSym M → SimSym M → Bool
  | Sum.inl _, Sum.inl _ => false
  -- (Body, Wall)
  | Sum.inr a, Sum.inl b =>
    if !a.pairValid M then false
    else if a.par != simLPar b.tau then false
    else match b with
    | .rest _ =>
      match a with
      | .uCell _ _ | .hrOut _ _ | .hrRet _ _ | .lrL _ _ => true
      | .srLE _ _ o => o
      | .srLO _ _ => true
      | .hChkRE _ _ o => o
      | .hPair p st _ _ => if !p then true else !st
      | .hToRRO st u a0 => !st && M.allowed a0 u
      | _ => false
    | .wL _ =>
      match a with
      | .hlOut _ _ | .hlRet _ _ | .llL _ _ => true
      | _ => false
    | .wRGo _ | .wR _ | .wGo0 _ =>
      match a with
      | .llR _ _ => true
      | _ => false
    | .wGo τ st =>
      if !τ then
        match a with | .slRO _ _ => true | _ => false
      else
        match a with | .llR _ _ => true | .slRE _ => st | _ => false
    | .wWaitL τ =>
      if !τ then
        match a with
        | .slLO _ | .hPickLO _ _ _ | .hToRLO _ _ _ | .hRetLLO _ _ _ | .hDoneLO _ _ | .hEndLO _ _ => true
        | _ => false
      else
        match a with
        | .llL _ _ | .hPickL0E _ | .hPickLE _ _ | .hAtLE _ _ | .hToRLE _ _ _ | .hRetLLE _ _ _ | .hDoneLE _ _ => true
        | _ => false
    | .wWaitR τ =>
      if !τ then
        match a with | .slWait _ => true | .slRO _ o => !o | _ => false
      else
        match a with | .slWait _ | .llR _ _ => true | _ => false
    | .wToR τ st _ =>
      if !τ then
        match a with | .slWait _ => !st | .slRO _ o => !o | _ => false
      else
        match a with | .slWait _ | .llR _ _ => true | _ => false
    | .wToL τ st _ =>
      if !τ then
        match a with | .slWait _ => true | .slRO _ o => !o | _ => false
      else
        match a with | .slWait _ => st | .llR _ _ => true | _ => false
    | .wEndR _ | .wEndWaitL =>
      match a with | .slRO _ _ | .slRE _ => true | _ => false
  -- (Wall, Body)
  | Sum.inl a, Sum.inr b =>
    if !b.pairValid M then false
    else if b.par != simRPar a.tau then false
    else match a with
    | .rest _ | .wL _ | .wRGo _ =>
      match b with
      | .uCell _ _ | .hlOut _ _ | .hlRet _ _ | .llR _ _ | .slWait _ => true
      | .slRO _ o => o
      | .slRE _ => true
      | .hPickL0E _ => true
      | .hPickLO st _ o => st && o
      | .hAtLE st _ => !st
      | .hEndLO _ o => o
      | _ => false
    | .wR _ =>
      match b with | .hrOut _ _ | .hrRet _ _ | .lrR _ _ => true | _ => false
    | .wGo0 _ =>
      match b with | .lrL _ _ => true | _ => false
    | .wGo τ _ | .wWaitL τ =>
      if !τ then
        match b with | .srLE _ su _ => !su | _ => false
      else
        match b with | .lrL _ _ | .srLO _ _ => true | _ => false
    | .wWaitR τ =>
      if !τ then
        match b with
        | .hPair _ st _ _ => !st
        | .srRE _ su => !su
        | .hToRRE _ _ su _ _ | .hRetLRE _ _ su _ => !su
        | _ => false
      else
        match b with
        | .hPair _ stp ap bp => stp || ap.isLeft || bp.isLeft
        | .lrR _ _ | .hToRRO _ _ _ | .hRetLRO _ _ _ => true
        | _ => false
    | .wEndWaitL =>
      match b with | .srRE _ su | .hChkRE _ su _ => !su | _ => false
    | .wToR τ st a0 =>
      if !τ then
        match b with
        | .lrL _ b0 => !st && M.allowed a0 b0
        | .srLE _ su _ => !su
        | _ => false
      else
        match b with | .lrL _ _ => true | _ => false
    | .wToL τ stn a0 =>
      if !τ then
        match b with
        | .srLE b0 stb ob =>
          if stb then false
          else if ob then M.allowed a0 b0 && (stn == (a0.isLeft || b0.isLeft))
          else true
        | _ => false
      else
        match b with
        | .srLO b0 stb =>
          stn && (stb || (M.allowed a0 b0 && (a0.isLeft || b0.isLeft)))
        | .lrL _ _ => true
        | _ => false
    | .wEndR τ =>
      if !τ then
        match b with | .srLE _ su _ => !su | _ => false
      else
        match b with | .srLO _ _ => true | _ => false
  -- (Body, Body)
  | Sum.inr a, Sum.inr b =>
    if !a.pairValid M || !b.pairValid M then false
    else if a.par != b.par then false
    else match a, b with
    -- Head-to-head harmless racing pause
    | .hrOut _ _, .hlOut _ _ => true
    -- Unswept U
    | .uCell _ _, .uCell _ _ | .uCell _ _, .hlOut _ _ => true
    | .hrOut _ _, .uCell _ _ => true
    -- Left-side L_ALL × L_ALL (Parity 'O': IO)
    | .llR true _, .llR true _ | .llR true _, .slWait true | .llR true _, .hlRet true _ => true
    | .llR true _, .slRO _ true | .llR true _, .hPickLO _ _ true => true
    | .slRO _ _, .slRO _ false | .slRO _ _, .hPickLO _ _ false | .slRO _ _, .hDoneLO _ _
    | .slRO _ _, .hEndLO _ false => true
    | .slRO _ false, .hToRLO _ _ _ | .slRO _ false, .hRetLLO _ _ _ => true
    | .slWait true, .slRO _ false | .slWait true, .hToRLO _ _ _ | .slWait true, .hRetLLO _ _ _ => true
    | .llL true _, .llL true _ | .slLO _, .slLO _ => true
    | .hlOut true _, .llL true _ | .hlRet true _, .llL true _ => true
    | .hPickLO _ _ _, .slLO _ | .hToRLO _ _ _, .slLO _ | .hRetLLO _ _ _, .slLO _
    | .hDoneLO _ _, .slLO _ | .hEndLO _ _, .slLO _ => true
    -- Left-side L_ALL × L_ALL (Parity 'E': OI)
    | .slRE _, .slRE _ | .slRE _, .llR false _ | .slRE _, .slWait false
    | .slRE _, .hPickLE _ _ | .slRE _, .hAtLE _ _ | .slRE _, .hDoneLE _ _ => true
    | .llR false _, .llR false _ | .llR false _, .hlRet false _ | .llR false _, .hPickL0E _
    | .llR false _, .hPickLE _ _ | .llR false _, .hToRLE _ _ _ | .llR false _, .hRetLLE _ _ _
    | .llR false _, .hDoneLE _ _ => true
    | .slWait false, .llR false _ | .slWait false, .hToRLE _ _ _ | .slWait false, .hRetLLE _ _ _ => true
    | .llL false _, .llL false _ => true
    | .hlOut false _, .llL false _ | .hlRet false _, .llL false _ | .hPickL0E _, .llL false _
    | .hPickLE _ _, .llL false _ | .hAtLE _ _, .llL false _ | .hToRLE _ _ _, .llL false _
    | .hRetLLE _ _ _, .llL false _ | .hDoneLE _ _, .llL false _ => true
    -- Right-side R_ALL × R_ALL (Parity 'E': IO)
    | .lrR false _, .lrR false _ | .srRE _ _, .srRE _ _ => true
    | .srLE _ _ false, .srLE _ _ _ | .srLE _ _ true, .lrL false _ | .lrL false _, .lrL false _ => true
    | .lrR false _, .hrOut false _ | .lrR false _, .hrRet false _ => true
    | .srRE _ _, .hToRRE _ _ _ _ _ | .srRE _ _, .hPair false _ _ _
    | .srRE _ _, .hRetLRE _ _ _ _ | .srRE _ _, .hChkRE _ _ _ => true
    | .hrRet false _, .lrL false _ | .hPair false _ _ _, .lrL false _ => true
    | .hToRRE st _ _ o a0, .lrL false b0 => o && (st || M.allowed a0 b0)
    | .hToRRE _ _ _ false _, .srLE _ _ _ => true
    | .hRetLRE stn _ _ a0, .srLE b0 stb ob =>
      if ob then (stb || M.allowed a0 b0) && (stn == (stb || a0.isLeft || b0.isLeft))
      else true
    | .hChkRE _ _ false, .srLE _ _ _ => true
    -- Right-side R_ALL × R_ALL (Parity 'O': OI)
    | .lrR true _, .lrR true _ => true
    | .lrL true _, .lrL true _ | .lrL true _, .srLO _ _ | .srLO _ _, .srLO _ _ => true
    | .lrR true _, .hrOut true _ | .lrR true _, .hrRet true _ | .lrR true _, .hToRRO _ _ _
    | .lrR true _, .hPair true _ _ _ | .lrR true _, .hRetLRO _ _ _ => true
    | .hrRet true _, .lrL true _ | .hToRRO _ _ _, .lrL true _ | .hPair true _ _ _, .srLO _ _ => true
    | .hToRRO st u a0, .srLO _ _ => st || M.allowed a0 u
    | .hRetLRO stn _ a0, .srLO b0 stb =>
      (stb || M.allowed a0 b0) && (stn == (stb || a0.isLeft || b0.isLeft))
    | .hRetLRO _ _ _, .lrL true _ => true
    | _, _ => false

/-- Sector-factored deterministic forward rules `(Wall, Body) → (Wall, Body)`. -/
def simDetFwdWB (M : WallLift) : SimWall M → SimBody M → Option (SimWall M × SimBody M)
  -- P1a_bounce
  | w, .hlOut pL u =>
    if w.isLeftWall && pL == simRPar w.tau then some (w, .hlRet pL u) else none
  -- P1b_enter
  | .wRGo τ, .uCell pR u =>
    if pR == simRPar τ then some (.wR τ, .hrOut pR u) else none
  -- P1b_done
  | .wR τ, .hrRet pR u =>
    if pR == simRPar τ then some (.wGo0 τ, .lrL pR u) else none
  -- IO_pair0
  | .wToR false false a, .lrL false b =>
    if M.allowed a b then some (.wWaitR false, .hPair false false a b) else none
  -- IO_enterR
  | .wToR false st a, .srLE u false o =>
    some (.wWaitR false, .hToRRE st u false o a)
  -- IO_adv0
  | .wWaitR false, .hPair false false a b =>
    if M.allowed a b then some (.wToL false (a.isLeft || b.isLeft) a, .srLE b false true) else none
  -- IO_retL_W
  | .wWaitR false, .hRetLRE st u false a =>
    some (.wToL false st a, .srLE u false false)
  -- IO_end_start
  | w, .hPickLO true u true =>
    if w.isLeftWall && w.tau == true then some (w, .hEndLO u true) else none
  -- IO_end_enterR
  | .wEndR false, .srLE u false o =>
    some (.wEndWaitL, .hChkRE u false o)
  -- OI_at0
  | w, .hPickL0E u =>
    if w.isLeftWall && w.tau == false then some (w, .hAtLE false u) else none
  -- OI_enterR
  | .wToR true st a, .lrL true u =>
    some (.wWaitR true, .hToRRO st u a)
  -- OI_adv_last
  | .wWaitR true, .hPair true st a b =>
    if (st || M.allowed a b) && (st || a.isLeft || b.isLeft) then
      some (.wToL true true a, .srLO b st)
    else none
  -- OI_retL_W
  | .wWaitR true, .hRetLRO st u a =>
    some (.wToL true st a, .lrL true u)
  | _, _ => none

/-- Sector-factored deterministic forward rules `(Body, Wall) → (Body, Wall)`. -/
def simDetFwdBW (M : WallLift) : SimBody M → SimWall M → Option (SimBody M × SimWall M)
  -- P1a_wake
  | .uCell pL u, .rest τ =>
    if pL == simLPar τ then some (.hlOut pL u, .wL τ) else none
  -- P1a_done
  | .hlRet pL u, .wL τ =>
    if pL == simLPar τ then some (.llR pL u, .wRGo τ) else none
  -- P1b_bounce
  | .hrOut pR u, .rest τo =>
    if pR == simLPar τo then some (.hrRet pR u, .rest τo) else none
  -- IO_pick0
  | .llR true a, .wGo0 false =>
    some (.slWait true, .wToR false false a)
  -- IO_pick_start
  | .slRO u o, .wGo false st =>
    some (.hPickLO st u o, .wWaitL false)
  -- IO_toR_W
  | .hToRLO st u a, .wWaitL false =>
    some (.slRO u false, .wToR false st a)
  -- IO_write0
  | .slWait true, .wToL false st a =>
    some (.slRO a true, .wGo false st)
  -- IO_retL_enter
  | .slRO u false, .wToL false st a =>
    some (.hRetLLO st u a, .wWaitL false)
  -- IO_doneL_W
  | .hDoneLO st u, .wWaitL false =>
    some (.slRO u false, .wGo false st)
  -- IO_end_crossW
  | .hEndLO u o, .wWaitL false =>
    some (.slRO u o, .wEndR false)
  -- OI_pick0_start
  | .llR false u, .wGo0 true =>
    some (.hPickL0E u, .wWaitL true)
  -- OI_pick_start
  | .llR false u, .wGo true st =>
    some (.hPickLE st u, .wWaitL true)
  -- OI_grab_last
  | .hAtLE st u, .wWaitL true =>
    some (.slWait false, .wToR true st u)
  -- OI_toR_W
  | .hToRLE st u a, .wWaitL true =>
    some (.llR false u, .wToR true st a)
  -- OI_pair0
  | .hToRRO false u a, .rest false =>
    if M.allowed a u then some (.hPair true false a u, .rest false) else none
  -- OI_write_last
  | .slWait false, .wToL true true a =>
    some (.slRE a, .wGo true true)
  -- OI_retL_enter
  | .llR false u, .wToL true st a =>
    some (.hRetLLE st u a, .wWaitL true)
  -- OI_doneL_W
  | .hDoneLE st u, .wWaitL true =>
    some (.llR false u, .wGo true st)
  -- OI_end_check
  | .slRE u, .wGo true true =>
    some (.slRE u, .wEndR true)
  | _, _ => none

/-- Sector-factored deterministic forward rules `(Body, Body) → (Body, Body)`. -/
def simDetFwdBB (M : WallLift) : SimBody M → SimBody M → Option (SimBody M × SimBody M)
  -- P1a_out
  | .uCell pL v, .hlOut pL' u =>
    if pL == pL' then some (.hlOut pL v, .llL pL u) else none
  -- P1a_ret
  | .hlRet pL u, .llL pL' v =>
    if pL == pL' then some (.llR pL u, .hlRet pL v) else none
  -- P1b_out
  | .hrOut pR u, .uCell pR' v =>
    if pR == pR' then some (.lrR pR u, .hrOut pR v) else none
  -- P1b_ret
  | .lrR pR v, .hrRet pR' u =>
    if pR == pR' then some (.hrRet pR v, .lrL pR u) else none
  -- IO_pick_stepL
  | .slRO v ov, .hPickLO st u false =>
    some (.hPickLO st v ov, .slLO u)
  -- IO_pick_grab
  | .llR true v, .hPickLO st u true =>
    some (.slWait true, .hToRLO st u v)
  -- IO_toR_L
  | .hToRLO st u a, .slLO v =>
    some (.slRO u false, .hToRLO st v a)
  -- IO_toR_R
  | .hToRRE st u su false a, .srLE v sv ov =>
    some (.srRE u su, .hToRRE st v sv ov a)
  -- IO_pair
  | .hToRRE st u su true a, .lrL false b =>
    if st || M.allowed a b then some (.srRE u su, .hPair false st a b) else none
  -- IO_adv
  | .srRE u su, .hPair false st a b =>
    if st || M.allowed a b then
      some (.hRetLRE (st || a.isLeft || b.isLeft) u su a, .srLE b st true)
    else none
  -- IO_retL_R
  | .srRE v sv, .hRetLRE st u su a =>
    some (.hRetLRE st v sv a, .srLE u su false)
  -- IO_retL_L
  | .slRO v false, .hRetLLO st u a =>
    some (.hRetLLO st v a, .slLO u)
  -- IO_write
  | .slWait true, .hRetLLO st u a =>
    some (.slRO a true, .hDoneLO st u)
  -- IO_doneL_step
  | .hDoneLO st u, .slLO v =>
    some (.slRO u false, .hDoneLO st v)
  -- IO_end_stepL
  | .hEndLO u o, .slLO v =>
    some (.slRO u o, .hEndLO v false)
  -- IO_end_stepR
  | .hChkRE u su false, .srLE v sv ov =>
    some (.srRE u su, .hChkRE v sv ov)
  -- OI_pick0_stepL
  | .llR false v, .hPickL0E u =>
    some (.hPickL0E v, .llL false u)
  -- OI_pick_stepL
  | .llR false v, .hPickLE st u =>
    some (.hPickLE st v, .llL false u)
  -- OI_at
  | .slRE v, .hPickLE st u =>
    some (.slRE v, .hAtLE st u)
  -- OI_grab
  | .hAtLE st u, .llL false v =>
    some (.slWait false, .hToRLE st v u)
  -- OI_toR_L
  | .hToRLE st u a, .llL false v =>
    some (.llR false u, .hToRLE st v a)
  -- OI_toR_R
  | .hToRRO st u a, .lrL true v =>
    some (.lrR true u, .hToRRO st v a)
  -- OI_pair
  | .hToRRO st u a, .srLO v sv =>
    if st || M.allowed a u then some (.hPair true st a u, .srLO v sv) else none
  -- OI_adv
  | .lrR true u, .hPair true st a b =>
    if st || M.allowed a b then
      some (.hRetLRO (st || a.isLeft || b.isLeft) u a, .srLO b st)
    else none
  -- OI_retL_R
  | .lrR true v, .hRetLRO st u a =>
    some (.hRetLRO st v a, .lrL true u)
  -- OI_retL_L
  | .llR false v, .hRetLLE st u a =>
    some (.hRetLLE st v a, .llL false u)
  -- OI_write
  | .slWait false, .hRetLLE st u a =>
    some (.slRE a, .hDoneLE st u)
  -- OI_doneL_step
  | .hDoneLE st u, .llL false v =>
    some (.llR false u, .hDoneLE st v)
  | _, _ => none

/-- Single-valued forward deterministic 2-local rewrite rules of `SimLift_v3(M)`,
    matching `probe/w5_tm_simlift_full.py` lines 113–362 (`0` LHS/RHS overlaps!). -/
def simDetFwd (M : WallLift) : SimSym M × SimSym M → Option (SimSym M × SimSym M)
  | (Sum.inl _, Sum.inl _) => none
  | (Sum.inl w, Sum.inr b) => (simDetFwdWB M w b).map fun p => (Sum.inl p.1, Sum.inr p.2)
  | (Sum.inr b, Sum.inl w) => (simDetFwdBW M b w).map fun p => (Sum.inr p.1, Sum.inl p.2)
  | (Sum.inr b1, Sum.inr b2) => (simDetFwdBB M b1 b2).map fun p => (Sum.inr p.1, Sum.inr p.2)

/-- 1-step time-symmetric bridge rules of `SimLift_v3(M)`: applies `M.rew` directly at
    `H_pair(p, false, a, b)` (active slot `st = false`). -/
def simBridge (M : WallLift) : SimSym M → SimSym M → SimSym M → SimSym M → Bool
  -- IO_bridge0
  | Sum.inl (.wWaitR false), Sum.inr (.hPair false false a b),
    Sum.inl (.wWaitR false), Sum.inr (.hPair false false a' b') =>
    M.rew a b a' b' || M.rew a' b' a b
  -- IO_bridge
  | Sum.inr (.srRE u su), Sum.inr (.hPair false false a b),
    Sum.inr (.srRE u' su'), Sum.inr (.hPair false false a' b') =>
    (u == u') && (su == su') && (M.rew a b a' b' || M.rew a' b' a b)
  -- OI_bridge0
  | Sum.inr (.hPair true false a b), Sum.inl (.rest false),
    Sum.inr (.hPair true false a' b'), Sum.inl (.rest false) =>
    M.rew a b a' b' || M.rew a' b' a b
  -- OI_bridge
  | Sum.inr (.hPair true false a b), Sum.inr (.srLO v sv),
    Sum.inr (.hPair true false a' b'), Sum.inr (.srLO v' sv') =>
    (v == v') && (sv == sv') && (M.rew a b a' b' || M.rew a' b' a b)
  | _, _, _, _ => false

/-- Combined rewrite predicate of `SimLift_v3(M)`. -/
def simRew (M : WallLift) (a b c d : SimSym M) : Bool :=
  (simDetFwd M (a, b) == some (c, d)) || simBridge M a b c d

lemma simDetFwd_preserves_isLeft (M : WallLift) {a b c d : SimSym M}
    (h : simDetFwd M (a, b) = some (c, d)) :
    a.isLeft = c.isLeft ∧ b.isLeft = d.isLeft := by
  cases a <;> cases b <;> simp only [simDetFwd, Option.map_eq_some_iff] at h
  · cases h
  · rcases h with ⟨⟨_, _⟩, _, hEq⟩; cases hEq; exact ⟨rfl, rfl⟩
  · rcases h with ⟨⟨_, _⟩, _, hEq⟩; cases hEq; exact ⟨rfl, rfl⟩
  · rcases h with ⟨⟨_, _⟩, _, hEq⟩; cases hEq; exact ⟨rfl, rfl⟩

lemma simBridge_preserves_isLeft (M : WallLift) {a b c d : SimSym M}
    (h : simBridge M a b c d = true) :
    a.isLeft = c.isLeft ∧ b.isLeft = d.isLeft := by
  unfold simBridge at h
  split at h <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

lemma simRew_preserves_isLeft (M : WallLift) {a b c d : SimSym M}
    (h : simRew M a b c d = true) :
    a.isLeft = c.isLeft ∧ b.isLeft = d.isLeft := by
  simp only [simRew, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with hdet | hbr
  · exact simDetFwd_preserves_isLeft M hdet
  · exact simBridge_preserves_isLeft M hbr

instance (M : WallLift) : Nonempty (SimBody M) := ⟨.slWait false⟩

/-- **The Higher-Order Functor `SimLift_v3 : WallLift → WallLift`**! -/
def simLift (M : WallLift) : WallLift where
  Wall := SimWall M
  Body := SimBody M
  nonemptyBody := ⟨.slWait false⟩
  allowed := simAllowed M
  rew := simRew M
  hWallPres := fun _ _ _ _ h => simRew_preserves_isLeft M h

lemma simLift_dim (M : WallLift) :
    (simLift M).dim = 28 * M.dim ^ 2 + 57 * M.dim + 23 := by
  change Fintype.card (SimWall M) + Fintype.card (SimBody M) = _
  rw [card_simWall, card_simBody]
  ring

lemma simLift_dim_le_30 (M : WallLift) (hM : 30 ≤ M.dim) :
    (simLift M).dim ≤ 30 * M.dim ^ 2 := by
  rw [simLift_dim]
  nlinarith

lemma simLift_dim_ge (M : WallLift) : M.dim ≤ (simLift M).dim := by
  rw [simLift_dim]
  nlinarith

lemma simLift_nonemptyBody (M : WallLift) : Nonempty (simLift M).Body :=
  ⟨.slWait false⟩


/-! ### Part 3: Single-Wall Clock, Multi-Wall `renderSimConfig`, & Exact Lower Bound -/

/-- Segment parity in `periodicMask w (K + 2)`:
    `s = 0` is `'E'` (`false`), `s = 1` is `'O'` (`true`), alternating. -/
@[simp] def simSegPar (s : ℕ) : Bool := decide (s % 2 = 1)

/-- Wall type of wall `m` (between segment `m` and segment `m + 1`):
    `m = 0` is `'R'` (`true`, OI), `m = 1` is `'L'` (`false`, IO), alternating. -/
@[simp] def simWallTau (m : ℕ) : Bool := decide (m % 2 = 0)

lemma simLPar_wallTau (m : ℕ) : simLPar (simWallTau m) = simSegPar m := by
  simp only [simLPar, simWallTau, simSegPar]
  have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

lemma simRPar_wallTau (m : ℕ) : simRPar (simWallTau m) = simSegPar (m + 1) := by
  simp only [simRPar, simWallTau, simSegPar]
  have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h with h | h <;> simp [h, Nat.add_mod]

/-- Total-function `stAt` on `ℕ → M.Sym` (avoids `Fin` casts inside cell rendering). -/
def stAtFn {M : WallLift} (SL SR : ℕ → M.Sym) : ℕ → Bool
  | 0 => false
  | j + 1 => stAtFn SL SR j || (SL j).isLeft || (SR j).isLeft

lemma stAtFn_eq_stAt {M : WallLift} {w : ℕ} (u₀ : M.Sym) (a b : Fin w → M.Sym) :
    ∀ k : ℕ, k ≤ w →
      stAtFn (fun j => if hj : j < w then a ⟨j, hj⟩ else u₀)
             (fun j => if hj : j < w then b ⟨j, hj⟩ else u₀) k = stAt a b k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [stAtFn, stAt, ih (by omega), show k < w by omega, ↓reduceDIte, Bool.or_assoc]

/-- Padded macro-slot lookup for `periodicMask w (K + 2)`:
    segments `0` and `K + 1` hold dummy symbol `u₀`; segments `1 .. K` hold `S 0 .. S (K - 1)`. -/
def padSlot {M : WallLift} {w K : ℕ} (u₀ : M.Sym) (S : Fin K → Fin w → M.Sym)
    (s j : ℕ) : M.Sym :=
  if hs : 1 ≤ s ∧ s < K + 1 then
    if hj : j < w then S ⟨s - 1, by omega⟩ ⟨j, hj⟩ else u₀
  else u₀

/-- Total-function local `StackOk` on a pair of macro segments `(SL, SR)` of width `w`. -/
def PairStackOk {M : WallLift} (w : ℕ) (SL SR : ℕ → M.Sym) : Prop :=
  stAtFn SL SR w = true ∧
  ∀ j : ℕ, j < w → stAtFn SL SR j = false → M.allowed (SL j) (SR j) = true

/-- Global `StackOk` across all `K - 1` bonds of `S : Fin K → Fin w → M.Sym`. -/
def StackOk {M : WallLift} (w K : ℕ) (S : Fin K → Fin w → M.Sym) : Prop :=
  (∀ (m : Fin K) (hm : m.val + 1 < K), stAt (S m) (S ⟨m.val + 1, hm⟩) w = true) ∧
  (∀ (m : Fin K) (hm : m.val + 1 < K) (j : Fin w),
    stAt (S m) (S ⟨m.val + 1, hm⟩) j.val = false →
    M.allowed (S m j) (S ⟨m.val + 1, hm⟩ j) = true)

lemma stackOk_of_isStackGS {M : WallLift} {w K : ℕ}
    {ψ : (Fin K → Fin w → M.Sym) → ℂ} (hψ : IsStackGroundState M w K ψ)
    {S : Fin K → Fin w → M.Sym} (hS : ψ S ≠ 0) : StackOk w K S := by
  refine ⟨fun m hm => ?_, fun m hm j hst => ?_⟩
  · by_contra hf
    have hst0 : stAt (S m) (S ⟨m.val + 1, hm⟩) w = false := Bool.eq_false_iff.mpr hf
    have hall := (stAt_eq_false_iff (S m) (S ⟨m.val + 1, hm⟩) w).mp hst0
    exact hS (hψ.2.1 S m hm (fun j => hall j j.isLt))
  · by_contra hf
    have hforb : M.allowed (S m j) (S ⟨m.val + 1, hm⟩ j) = false := Bool.eq_false_iff.mpr hf
    have hpre := (stAt_eq_false_iff (S m) (S ⟨m.val + 1, hm⟩) j.val).mp hst
    exact hS (hψ.2.2.1 S m hm j hpre hforb)

lemma pairStackOk_of_stackOk {M : WallLift} {w K : ℕ} (u₀ : M.Sym)
    {S : Fin K → Fin w → M.Sym} (hok : StackOk w K S)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < K) :
    PairStackOk w (padSlot u₀ S m) (padSlot u₀ S (m + 1)) := by
  let a : Fin w → M.Sym := S ⟨m - 1, by omega⟩
  let b : Fin w → M.Sym := S ⟨m, hm2⟩
  have hSL : padSlot u₀ S m = fun j => if hj : j < w then a ⟨j, hj⟩ else u₀ := by
    funext j; simp [padSlot, a, hm1, show m < K + 1 by omega]
  have hSR : padSlot u₀ S (m + 1) = fun j => if hj : j < w then b ⟨j, hj⟩ else u₀ := by
    funext j
    have h1 : 1 ≤ m + 1 ∧ m + 1 < K + 1 := by omega
    simp only [padSlot, h1, and_self, ↓reduceDIte, b, show m + 1 - 1 = m by omega]
  rw [hSL, hSR]
  have hm_idx : (⟨(⟨m - 1, by omega⟩ : Fin K).val + 1, by dsimp; omega⟩ : Fin K) = ⟨m, hm2⟩ :=
    Fin.ext (by dsimp; omega)
  refine ⟨?_, fun j hj hst => ?_⟩
  · rw [stAtFn_eq_stAt u₀ a b w le_rfl]
    have := hok.1 ⟨m - 1, by omega⟩ (by dsimp; omega)
    rwa [hm_idx] at this
  · rw [stAtFn_eq_stAt u₀ a b j (by omega)] at hst
    simp only [hj, ↓reduceDIte]
    have hst' : stAt (S ⟨m - 1, by omega⟩) (S ⟨(⟨m - 1, by omega⟩ : Fin K).val + 1, by dsimp; omega⟩) j = false := by
      rw [hm_idx]; exact hst
    have := hok.2 ⟨m - 1, by omega⟩ (by dsimp; omega) ⟨j, hj⟩ hst'
    rwa [hm_idx] at this

/-- Parameter-free single-wall clock for `SimLift_v3` (35 linear stages across Phase 0, 1, 2). -/
inductive SimClock where
  | rest
  | p1aOut (d : ℕ)
  | p1aRet (d : ℕ)
  | p1aDone
  | p1bOut (d : ℕ)
  | p1bRet (d : ℕ)
  | p1bDone
  -- Phase 2 IO (`τ = false`)
  | ioGo (j : ℕ)
  | ioPickL (j pos : ℕ)
  | ioToRL (j pos : ℕ)
  | ioWToR (j : ℕ)
  | ioToRR (j pos : ℕ)
  | ioPair (j : ℕ)
  | ioRetLR (j pos : ℕ)
  | ioWToL (j : ℕ)
  | ioRetLL (j pos : ℕ)
  | ioDoneL (j pos : ℕ)
  | ioEndGo
  | ioEndPick (pos : ℕ)
  | ioEndL (pos : ℕ)
  | ioEndW
  | ioChkR (pos : ℕ)
  -- Phase 2 OI (`τ = true`)
  | oiGo (j : ℕ)
  | oiPickL (j pos : ℕ)
  | oiAtL (j : ℕ)
  | oiToRL (j pos : ℕ)
  | oiWToR (j : ℕ)
  | oiToRR (j pos : ℕ)
  | oiPair (j : ℕ)
  | oiRetLR (j pos : ℕ)
  | oiWToL (j : ℕ)
  | oiRetLL (j pos : ℕ)
  | oiDoneL (j pos : ℕ)
  | oiEndGo
  | oiEndW
  deriving DecidableEq

/-- Left-segment ownership width `a ≤ w`. -/
@[simp] def SimClock.a (w : ℕ) : SimClock → ℕ
  | .rest => 0
  | .p1aOut d => d + 1
  | _ => w

/-- Right-segment ownership width `b ≤ w`. -/
@[simp] def SimClock.b (w : ℕ) : SimClock → ℕ
  | .rest | .p1aOut _ | .p1aRet _ | .p1aDone => 0
  | .p1bOut d => d + 1
  | _ => w

/-- Single-wall validity predicate for wall type `τ` (`false = IO`, `true = OI`) and width `w ≥ 1`. -/
def SimClock.valid (τ : Bool) (w : ℕ) : SimClock → Prop
  | .rest => True
  | .p1aOut d => d < w
  | .p1aRet d => d < w
  | .p1aDone => True
  | .p1bOut d => d < w
  | .p1bRet d => d < w
  | .p1bDone => True
  -- IO (`τ = false`)
  | .ioGo j => τ = false ∧ 1 ≤ j ∧ j < w
  | .ioPickL j pos => τ = false ∧ 1 ≤ j ∧ j < w ∧ pos < j
  | .ioToRL j pos => τ = false ∧ 1 ≤ j ∧ j < w ∧ pos < j
  | .ioWToR j => τ = false ∧ j < w
  | .ioToRR j pos => τ = false ∧ 1 ≤ j ∧ j < w ∧ pos < j
  | .ioPair j => τ = false ∧ j < w
  | .ioRetLR j pos => τ = false ∧ 1 ≤ j ∧ j < w ∧ pos < j
  | .ioWToL j => τ = false ∧ j < w
  | .ioRetLL j pos => τ = false ∧ 1 ≤ j ∧ j < w ∧ pos < j
  | .ioDoneL j pos => τ = false ∧ 1 ≤ j ∧ j < w ∧ pos < j
  | .ioEndGo => τ = false
  | .ioEndPick pos => τ = false ∧ pos < w
  | .ioEndL pos => τ = false ∧ pos < w
  | .ioEndW => τ = false
  | .ioChkR pos => τ = false ∧ pos < w
  -- OI (`τ = true`)
  | .oiGo j => τ = true ∧ 1 ≤ j ∧ j < w
  | .oiPickL j pos => τ = true ∧ j < w ∧ pos < w - j
  | .oiAtL j => τ = true ∧ j < w
  | .oiToRL j pos => τ = true ∧ j + 1 < w ∧ pos < w - 1 - j
  | .oiWToR j => τ = true ∧ j < w
  | .oiToRR j pos => τ = true ∧ j < w ∧ pos < w - j
  | .oiPair j => τ = true ∧ j < w
  | .oiRetLR j pos => τ = true ∧ j + 1 < w ∧ pos < w - 1 - j
  | .oiWToL j => τ = true ∧ j < w
  | .oiRetLL j pos => τ = true ∧ j + 1 < w ∧ pos < w - 1 - j
  | .oiDoneL j pos => τ = true ∧ j + 1 < w ∧ pos < w - 1 - j
  | .oiEndGo => τ = true
  | .oiEndW => τ = true

/-- Boundary cap for wall `m = 0` (no left wall: can only do `rest` or `p1aOut`). -/
def SimClock.okAtLeftEnd : SimClock → Prop
  | .rest | .p1aOut _ => True
  | _ => False

/-- Boundary cap for wall `m = K` (no right wall: cannot bounce `p1bRet` or enter Phase 2). -/
def SimClock.okAtRightEnd : SimClock → Prop
  | .rest | .p1aOut _ | .p1aRet _ | .p1aDone | .p1bOut _ => True
  | _ => False

lemma SimClock.a_le {τ : Bool} {w : ℕ} {c : SimClock} (hc : c.valid τ w) : c.a w ≤ w := by
  cases c <;> simp_all [SimClock.valid]

lemma SimClock.b_le {τ : Bool} {w : ℕ} {c : SimClock} (hc : c.valid τ w) : c.b w ≤ w := by
  cases c <;> simp_all [SimClock.valid]

/-- Wall symbol rendered by clock `c` for wall type `τ`, width `w`, and flanking macro segments `SL, SR`. -/
def simWallCell {M : WallLift} (τ : Bool) (_w : ℕ) (SL SR : ℕ → M.Sym) : SimClock → SimWall M
  | .rest => .rest τ
  | .p1aOut _ | .p1aRet _ => .wL τ
  | .p1aDone => .wRGo τ
  | .p1bOut _ | .p1bRet _ => .wR τ
  | .p1bDone => .wGo0 τ
  | .ioGo j | .oiGo j => .wGo τ (stAtFn SL SR j)
  | .ioPickL _ _ | .ioToRL _ _ | .ioRetLL _ _ | .ioDoneL _ _ | .ioEndPick _ | .ioEndL _
  | .oiPickL _ _ | .oiAtL _ | .oiToRL _ _ | .oiRetLL _ _ | .oiDoneL _ _ => .wWaitL τ
  | .ioWToR j | .oiWToR j => .wToR τ (stAtFn SL SR j) (SL j)
  | .ioToRR _ _ | .ioPair _ | .ioRetLR _ _ | .oiToRR _ _ | .oiPair _ | .oiRetLR _ _ => .wWaitR τ
  | .ioWToL j | .oiWToL j => .wToL τ (stAtFn SL SR (j + 1)) (SL j)
  | .ioEndGo | .oiEndGo => .wGo τ true
  | .ioEndW | .oiEndW => .wEndR τ
  | .ioChkR _ => .wEndWaitL

/-- Left-segment cell (`r < w`, owned when `w - r ≤ c.a w`) rendered by clock `c`. -/
def simLeftCell {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock) (r : ℕ) : SimBody M :=
  let pL := simLPar τ
  let u := if pL then SL (w - 1 - r) else SL r
  match c with
  | .rest => .uCell pL u
  | .p1aOut d => if r = w - 1 - d then .hlOut pL u else .llL pL u
  | .p1aRet d => if r < d then .llR pL u else if r = d then .hlRet pL u else .llL pL u
  | .p1aDone | .p1bOut _ | .p1bRet _ | .p1bDone => .llR pL u
  -- IO (`pL = true`, `'O'`, slot `j` at `r = w - 1 - j`)
  | .ioGo j => if r < w - j then .llR true (SL (w - 1 - r)) else .slRO (SL (w - 1 - r)) (decide (r = w - j))
  | .ioPickL j pos =>
    let st := stAtFn SL SR j
    let hpos := w - j + pos
    let uO := SL (w - 1 - r)
    if r < w - j then .llR true uO
    else if r < hpos then .slRO uO (decide (r = w - j))
    else if r = hpos then .hPickLO st uO (decide (pos = 0))
    else .slLO uO
  | .ioToRL j pos =>
    let st := stAtFn SL SR j
    let hpos := w - j + pos
    let uO := SL (w - 1 - r)
    if r < w - 1 - j then .llR true uO
    else if r = w - 1 - j then .slWait true
    else if r < hpos then .slRO uO false
    else if r = hpos then .hToRLO st uO (SL j)
    else .slLO uO
  | .ioWToR j | .ioToRR j _ | .ioPair j | .ioRetLR j _ | .ioWToL j =>
    let uO := SL (w - 1 - r)
    if r < w - 1 - j then .llR true uO
    else if r = w - 1 - j then .slWait true
    else .slRO uO false
  | .ioRetLL j pos =>
    let stn := stAtFn SL SR (j + 1)
    let hpos := w - j + pos
    let uO := SL (w - 1 - r)
    if r < w - 1 - j then .llR true uO
    else if r = w - 1 - j then .slWait true
    else if r < hpos then .slRO uO false
    else if r = hpos then .hRetLLO stn uO (SL j)
    else .slLO uO
  | .ioDoneL j pos =>
    let stn := stAtFn SL SR (j + 1)
    let hpos := w - j + pos
    let uO := SL (w - 1 - r)
    if r < w - 1 - j then .llR true uO
    else if r < hpos then .slRO uO (decide (r = w - 1 - j))
    else if r = hpos then .hDoneLO stn uO
    else .slLO uO
  | .ioEndGo | .ioEndW | .ioChkR _ => .slRO (SL (w - 1 - r)) (decide (r = 0))
  | .ioEndPick pos =>
    let uO := SL (w - 1 - r)
    if r < pos then .slRO uO (decide (r = 0))
    else if r = pos then .hPickLO true uO (decide (pos = 0))
    else .slLO uO
  | .ioEndL pos =>
    let uO := SL (w - 1 - r)
    if r < pos then .slRO uO (decide (r = 0))
    else if r = pos then .hEndLO uO (decide (pos = 0))
    else .slLO uO
  -- OI (`pL = false`, `'E'`, slot `j` at `r = j`)
  | .oiGo j => if r < j then .slRE (SL r) else .llR false (SL r)
  | .oiPickL j pos =>
    let st := stAtFn SL SR j
    let hpos := j + pos
    if r < j then .slRE (SL r)
    else if r < hpos then .llR false (SL r)
    else if r = hpos then if j = 0 then .hPickL0E (SL r) else .hPickLE st (SL r)
    else .llL false (SL r)
  | .oiAtL j =>
    let st := stAtFn SL SR j
    if r < j then .slRE (SL r)
    else if r = j then .hAtLE st (SL r)
    else .llL false (SL r)
  | .oiToRL j pos =>
    let st := stAtFn SL SR j
    let hpos := j + 1 + pos
    if r < j then .slRE (SL r)
    else if r = j then .slWait false
    else if r < hpos then .llR false (SL r)
    else if r = hpos then .hToRLE st (SL r) (SL j)
    else .llL false (SL r)
  | .oiWToR j | .oiToRR j _ | .oiPair j | .oiRetLR j _ | .oiWToL j =>
    if r < j then .slRE (SL r)
    else if r = j then .slWait false
    else .llR false (SL r)
  | .oiRetLL j pos =>
    let stn := stAtFn SL SR (j + 1)
    let hpos := j + 1 + pos
    if r < j then .slRE (SL r)
    else if r = j then .slWait false
    else if r < hpos then .llR false (SL r)
    else if r = hpos then .hRetLLE stn (SL r) (SL j)
    else .llL false (SL r)
  | .oiDoneL j pos =>
    let stn := stAtFn SL SR (j + 1)
    let hpos := j + 1 + pos
    if r ≤ j then .slRE (SL r)
    else if r < hpos then .llR false (SL r)
    else if r = hpos then .hDoneLE stn (SL r)
    else .llL false (SL r)
  | .oiEndGo | .oiEndW => .slRE (SL r)

/-- Right-segment cell (`r < w`, owned when `r < c.b w`) rendered by clock `c`. -/
def simRightCell {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock) (r : ℕ) : SimBody M :=
  let pR := simRPar τ
  let u := if pR then SR (w - 1 - r) else SR r
  match c with
  | .rest | .p1aOut _ | .p1aRet _ | .p1aDone => .uCell pR u
  | .p1bOut d => if r < d then .lrR pR u else .hrOut pR u
  | .p1bRet d =>
    let hpos := w - 1 - d
    if r < hpos then .lrR pR u else if r = hpos then .hrRet pR u else .lrL pR u
  | .p1bDone => .lrL pR u
  -- IO (`pR = false`, `'E'`, slot `j` at `r = j`)
  | .ioGo j | .ioPickL j _ | .ioToRL j _ | .ioWToR j =>
    if r < j then .srLE (SR r) (stAtFn SL SR r) (decide (r + 1 = j)) else .lrL false (SR r)
  | .ioToRR j pos =>
    let st := stAtFn SL SR j
    let su := stAtFn SL SR r
    if r < pos then .srRE (SR r) su
    else if r = pos then .hToRRE st (SR r) su (decide (pos + 1 = j)) (SL j)
    else if r < j then .srLE (SR r) su (decide (r + 1 = j))
    else .lrL false (SR r)
  | .ioPair j =>
    let st := stAtFn SL SR j
    let su := stAtFn SL SR r
    if r < j then .srRE (SR r) su
    else if r = j then .hPair false st (SL j) (SR j)
    else .lrL false (SR r)
  | .ioRetLR j pos =>
    let stn := stAtFn SL SR (j + 1)
    let su := stAtFn SL SR r
    if r < pos then .srRE (SR r) su
    else if r = pos then .hRetLRE stn (SR r) su (SL j)
    else if r ≤ j then .srLE (SR r) su (decide (r = j))
    else .lrL false (SR r)
  | .ioWToL j | .ioRetLL j _ | .ioDoneL j _ =>
    let su := stAtFn SL SR r
    if r ≤ j then .srLE (SR r) su (decide (r = j)) else .lrL false (SR r)
  | .ioEndGo | .ioEndPick _ | .ioEndL _ | .ioEndW =>
    .srLE (SR r) (stAtFn SL SR r) (decide (r + 1 = w))
  | .ioChkR pos =>
    let su := stAtFn SL SR r
    if r < pos then .srRE (SR r) su
    else if r = pos then .hChkRE (SR r) su (decide (pos + 1 = w))
    else .srLE (SR r) su (decide (r + 1 = w))
  -- OI (`pR = true`, `'O'`, slot `j` at `r = w - 1 - j`)
  | .oiGo j | .oiPickL j _ | .oiAtL j | .oiToRL j _ | .oiWToR j =>
    let uO := SR (w - 1 - r)
    if r < w - j then .lrL true uO else .srLO uO (stAtFn SL SR (w - 1 - r))
  | .oiToRR j pos =>
    let st := stAtFn SL SR j
    let uO := SR (w - 1 - r)
    if r < pos then .lrR true uO
    else if r = pos then .hToRRO st uO (SL j)
    else if r < w - j then .lrL true uO
    else .srLO uO (stAtFn SL SR (w - 1 - r))
  | .oiPair j =>
    let st := stAtFn SL SR j
    let uO := SR (w - 1 - r)
    if r < w - 1 - j then .lrR true uO
    else if r = w - 1 - j then .hPair true st (SL j) (SR j)
    else .srLO uO (stAtFn SL SR (w - 1 - r))
  | .oiRetLR j pos =>
    let stn := stAtFn SL SR (j + 1)
    let uO := SR (w - 1 - r)
    if r < pos then .lrR true uO
    else if r = pos then .hRetLRO stn uO (SL j)
    else if r < w - 1 - j then .lrL true uO
    else .srLO uO (stAtFn SL SR (w - 1 - r))
  | .oiWToL j | .oiRetLL j _ | .oiDoneL j _ =>
    let uO := SR (w - 1 - r)
    if r < w - 1 - j then .lrL true uO else .srLO uO (stAtFn SL SR (w - 1 - r))
  | .oiEndGo | .oiEndW =>
    .srLO (SR (w - 1 - r)) (stAtFn SL SR (w - 1 - r))

/-- Deterministic single-wall next-step function (verified 100% across all 534 states for `w=1..4`). -/
def SimClock.nextStep (τ : Bool) (w : ℕ) : SimClock → Option SimClock
  | .rest => some (.p1aOut 0)
  | .p1aOut d => if d + 1 < w then some (.p1aOut (d + 1)) else some (.p1aRet 0)
  | .p1aRet d => if d + 1 < w then some (.p1aRet (d + 1)) else some .p1aDone
  | .p1aDone => some (.p1bOut 0)
  | .p1bOut d => if d + 1 < w then some (.p1bOut (d + 1)) else some (.p1bRet 0)
  | .p1bRet d => if d + 1 < w then some (.p1bRet (d + 1)) else some .p1bDone
  | .p1bDone => if !τ then some (.ioWToR 0) else some (.oiPickL 0 (w - 1))
  -- IO
  | .ioGo j => some (.ioPickL j (j - 1))
  | .ioPickL j pos => if 0 < pos then some (.ioPickL j (pos - 1)) else some (.ioToRL j 0)
  | .ioToRL j pos => if pos + 1 < j then some (.ioToRL j (pos + 1)) else some (.ioWToR j)
  | .ioWToR j => if j = 0 then some (.ioPair 0) else some (.ioToRR j 0)
  | .ioToRR j pos => if pos + 1 < j then some (.ioToRR j (pos + 1)) else some (.ioPair j)
  | .ioPair j => if j = 0 then some (.ioWToL 0) else some (.ioRetLR j (j - 1))
  | .ioRetLR j pos => if 0 < pos then some (.ioRetLR j (pos - 1)) else some (.ioWToL j)
  | .ioWToL j => if j = 0 then (if w = 1 then some .ioEndGo else some (.ioGo 1)) else some (.ioRetLL j (j - 1))
  | .ioRetLL j pos => if 0 < pos then some (.ioRetLL j (pos - 1)) else some (.ioDoneL j 0)
  | .ioDoneL j pos =>
    if pos + 1 < j then some (.ioDoneL j (pos + 1))
    else if j + 1 < w then some (.ioGo (j + 1)) else some .ioEndGo
  | .ioEndGo => some (.ioEndPick (w - 1))
  | .ioEndPick pos => if 0 < pos then some (.ioEndPick (pos - 1)) else some (.ioEndL 0)
  | .ioEndL pos => if pos + 1 < w then some (.ioEndL (pos + 1)) else some .ioEndW
  | .ioEndW => some (.ioChkR 0)
  | .ioChkR pos => if pos + 1 < w then some (.ioChkR (pos + 1)) else none
  -- OI
  | .oiGo j => some (.oiPickL j (w - 1 - j))
  | .oiPickL j pos => if 0 < pos then some (.oiPickL j (pos - 1)) else some (.oiAtL j)
  | .oiAtL j => if j + 1 < w then some (.oiToRL j 0) else some (.oiWToR j)
  | .oiToRL j pos => if pos + 1 < w - 1 - j then some (.oiToRL j (pos + 1)) else some (.oiWToR j)
  | .oiWToR j => some (.oiToRR j 0)
  | .oiToRR j pos => if pos + 1 < w - j then some (.oiToRR j (pos + 1)) else some (.oiPair j)
  | .oiPair j => if j + 1 < w then some (.oiRetLR j (w - 2 - j)) else some (.oiWToL j)
  | .oiRetLR j pos => if 0 < pos then some (.oiRetLR j (pos - 1)) else some (.oiWToL j)
  | .oiWToL j => if j + 1 < w then some (.oiRetLL j (w - 2 - j)) else some .oiEndGo
  | .oiRetLL j pos => if 0 < pos then some (.oiRetLL j (pos - 1)) else some (.oiDoneL j 0)
  | .oiDoneL j pos => if pos + 1 < w - 1 - j then some (.oiDoneL j (pos + 1)) else some (.oiGo (j + 1))
  | .oiEndGo => some .oiEndW
  | .oiEndW => none

/-- Multi-wall clock validity on `periodicMask w (K + 2)` (has `K + 1` walls `m = 0 .. K`). -/
def SimValidClocks (w K : ℕ) (ts : Fin (K + 1) → SimClock) : Prop :=
  (∀ m : Fin (K + 1), (ts m).valid (simWallTau m.val) w) ∧
  (∀ (m : Fin (K + 1)) (hm : m.val + 1 < K + 1),
    (ts m).b w + (ts ⟨m.val + 1, hm⟩).a w ≤ w) ∧
  (ts ⟨0, by omega⟩).okAtLeftEnd ∧
  (ts ⟨K, by omega⟩).okAtRightEnd

/-- Render a body cell in segment `s` (`0 ≤ s < K + 2`) at offset `r < w`. -/
def renderSimBody {M : WallLift} (w K : ℕ) (u₀ : M.Sym) (S : Fin K → Fin w → M.Sym)
    (ts : Fin (K + 1) → SimClock) (s r : ℕ) : SimBody M :=
  if _hs0 : 0 < s then
    if hs1 : s - 1 < K + 1 then
      if r < (ts ⟨s - 1, hs1⟩).b w then
        simRightCell (simWallTau (s - 1)) w (padSlot u₀ S (s - 1)) (padSlot u₀ S s) (ts ⟨s - 1, hs1⟩) r
      else if hs : s < K + 1 then
        if w - r ≤ (ts ⟨s, hs⟩).a w then
          simLeftCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs⟩) r
        else .uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - r else r))
      else .uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - r else r))
    else .uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - r else r))
  else if hs : s < K + 1 then
    if w - r ≤ (ts ⟨s, hs⟩).a w then
      simLeftCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs⟩) r
    else .uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - r else r))
  else .uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - r else r))

/-- Render the full multi-wall configuration on `Fin ((K + 2) * (w + 1) - 1)` with mask
    `periodicMask w (K + 2)`. -/
def renderSimConfig {M : WallLift} (w K : ℕ) (u₀ : M.Sym) (S : Fin K → Fin w → M.Sym)
    (ts : Fin (K + 1) → SimClock) : Fin ((K + 2) * (w + 1) - 1) → SimSym M :=
  fun i =>
    let s := i.val / (w + 1)
    let r := i.val % (w + 1)
    if r = w then
      if hs : s < K + 1 then
        Sum.inl (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs⟩))
      else Sum.inl (.rest (simWallTau s))
    else
      Sum.inr (renderSimBody w K u₀ S ts s r)

/-- Canonical resting configuration `restSimConfig S = renderSimConfig S (fun _ => .rest)`. -/
def restSimConfig {M : WallLift} (w K : ℕ) (u₀ : M.Sym) (S : Fin K → Fin w → M.Sym) :
    Fin ((K + 2) * (w + 1) - 1) → SimSym M :=
  renderSimConfig w K u₀ S (fun _ => .rest)

lemma renderSimConfig_mask {M : WallLift} (w K : ℕ) (u₀ : M.Sym) (S : Fin K → Fin w → M.Sym)
    (ts : Fin (K + 1) → SimClock) (i : Fin ((K + 2) * (w + 1) - 1)) :
    (renderSimConfig w K u₀ S ts i).isLeft = periodicMask w (K + 2) i := by
  dsimp only [renderSimConfig, periodicMask]
  split_ifs <;> simp_all

/-- Update wall `m`'s clock to `c'`. -/
def updateSimClock {K : ℕ} (ts : Fin (K + 1) → SimClock) (m : Fin (K + 1)) (c' : SimClock) :
    Fin (K + 1) → SimClock :=
  fun m' => if m' = m then c' else ts m'

lemma updateSimClock_idem_rev {K : ℕ} (ts : Fin (K + 1) → SimClock) (m : Fin (K + 1)) (c : SimClock) :
    updateSimClock (updateSimClock ts m c) m (ts m) = ts := by
  funext m'; simp only [updateSimClock]; split_ifs with h <;> [subst h; skip] <;> rfl

/-- Own macro-symbol stored in any non-`slWait` body cell. -/
@[simp] def SimBody.ownSym {M : WallLift} : SimBody M → Option M.Sym
  | .slWait _ => none
  | .uCell _ u | .llL _ u | .llR _ u | .hlOut _ u | .hlRet _ u
  | .lrR _ u | .lrL _ u | .hrOut _ u | .hrRet _ u | .hPair _ _ _ u
  | .slRO u _ | .slLO u | .hPickLO _ u _ | .hDoneLO _ u | .hToRLO _ u _
  | .hRetLLO _ u _ | .hEndLO u _ | .srLO u _ | .hToRRO _ u _ | .hRetLRO _ u _
  | .slRE u | .hPickL0E u | .hPickLE _ u | .hAtLE _ u | .hDoneLE _ u
  | .hToRLE _ u _ | .hRetLLE _ u _ | .srRE u _ | .srLE u _ _ | .hChkRE u _ _
  | .hToRRE _ u _ _ _ | .hRetLRE _ u _ _ => some u

/-- Carried left-slot symbol `a` stored in any carrier wall or head. -/
@[simp] def simCarrySym {M : WallLift} : SimSym M → Option M.Sym
  | Sum.inl (.wToR _ _ a) | Sum.inl (.wToL _ _ a) => some a
  | Sum.inr (.hPair _ _ a _) | Sum.inr (.hToRLO _ _ a) | Sum.inr (.hRetLLO _ _ a)
  | Sum.inr (.hToRRO _ _ a) | Sum.inr (.hRetLRO _ _ a) | Sum.inr (.hToRLE _ _ a)
  | Sum.inr (.hRetLLE _ _ a) | Sum.inr (.hToRRE _ _ _ _ a) | Sum.inr (.hRetLRE _ _ _ a) => some a
  | _ => none

/-- Extract the canonical macro tape `Fin K → Fin w → M.Sym` from ANY configuration on
    `periodicMask w (K + 2)`: reads `ownSym` at each site, falling back to the unique
    `simCarrySym` in wall `s + 1`'s window when the site is `slWait`. -/
def extractMacro {M : WallLift} (w K : ℕ) (u₀ : M.Sym)
    (z : Fin ((K + 2) * (w + 1) - 1) → SimSym M) : Fin K → Fin w → M.Sym :=
  fun s j =>
    let seg := s.val + 1
    let r := if simSegPar seg then w - 1 - j.val else j.val
    let idxVal := seg * (w + 1) + r
    if hidx : idxVal < (K + 2) * (w + 1) - 1 then
      match z ⟨idxVal, hidx⟩ with
      | Sum.inr b =>
        match b.ownSym with
        | some u => u
        | none =>
          -- `slWait` at `(seg, r)`: search wall `seg`'s window `[seg*(w+1) .. seg*(w+1) + 2*w]`
          let win := (List.range (2 * w + 1)).findSome? fun off =>
            if hoff : seg * (w + 1) + off < (K + 2) * (w + 1) - 1 then
              simCarrySym (z ⟨seg * (w + 1) + off, hoff⟩)
            else none
          win.getD u₀
      | Sum.inl _ => u₀
    else u₀

/-! #### Part 3B: Macro-Extraction Identity `extractMacro_renderSimConfig` -/

private lemma list_findSome_eq_some_of_all_eq {α β : Type*} (l : List α) (f : α → Option β) (a : β)
    (hall : ∀ x ∈ l, f x = none ∨ f x = some a)
    (hex : ∃ x ∈ l, f x = some a) : l.findSome? f = some a := by
  induction l with
  | nil => rcases hex with ⟨_, hmem, _⟩; cases hmem
  | cons hd tl ih =>
    simp only [List.findSome?_cons]
    rcases hall hd (List.mem_cons_self ..) with hnone | hsome
    · rw [hnone]
      apply ih (fun x hx => hall x (List.mem_cons_of_mem hd hx))
      rcases hex with ⟨x, hmem, hfx⟩
      rcases List.mem_cons.mp hmem with rfl | htl
      · rw [hnone] at hfx; cases hfx
      · exact ⟨x, htl, hfx⟩
    · rw [hsome]

lemma simLeftCell_ownSym {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) (r : ℕ) (_hr : r < w) {u : M.Sym}
    (hu : (simLeftCell τ w SL SR c r).ownSym = some u) :
    u = if simLPar τ then SL (w - 1 - r) else SL r := by
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone | p1bOut _ | p1bRet _ | p1bDone =>
    simp only [simLeftCell] at hu
    split_ifs at hu ⊢ <;> simp only [SimBody.ownSym, Option.some.injEq] at hu <;> exact hu.symm
  | ioGo _ | ioPickL _ _ | ioDoneL _ _ | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW | ioChkR _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    simp only [simLeftCell] at hu
    try split_ifs at hu
    all_goals (simp only [SimBody.ownSym, Option.some.injEq] at hu; exact hu.symm)
  | ioToRL _ _ | ioWToR _ | ioToRR _ _ | ioPair _ | ioRetLR _ _ | ioWToL _ | ioRetLL _ _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    simp only [simLeftCell] at hu
    split_ifs at hu <;> simp_all [SimBody.ownSym]
  | oiGo _ | oiPickL _ _ | oiAtL _ | oiDoneL _ _ | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    simp only [simLeftCell] at hu
    try split_ifs at hu
    all_goals (simp only [SimBody.ownSym, Option.some.injEq] at hu; exact hu.symm)
  | oiToRL _ _ | oiWToR _ | oiToRR _ _ | oiPair _ | oiRetLR _ _ | oiWToL _ | oiRetLL _ _ =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    simp only [simLeftCell] at hu
    split_ifs at hu <;> simp_all [SimBody.ownSym]

lemma simRightCell_ownSym {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) (r : ℕ) (_hr : r < w) :
    (simRightCell τ w SL SR c r).ownSym = some (if simRPar τ then SR (w - 1 - r) else SR r) := by
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone | p1bOut _ | p1bRet _ | p1bDone =>
    simp only [simRightCell]; split_ifs <;> rfl
  | ioPair j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simRightCell, simRPar, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · rfl
    · subst h2; rfl
    · rfl
  | oiPair j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simRightCell, simRPar, ↓reduceIte]
    split_ifs with h1 h2
    · rfl
    · subst h2; simp only [SimBody.ownSym]; congr 2; omega
    · rfl
  | ioGo _ | ioPickL _ _ | ioToRL _ _ | ioWToR _ | ioToRR _ _ | ioRetLR _ _
  | ioWToL _ | ioRetLL _ _ | ioDoneL _ _ | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW | ioChkR _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    simp only [simRightCell, simRPar, Bool.false_eq_true, ↓reduceIte]
    try split_ifs
    all_goals simp [SimBody.ownSym]
  | oiGo _ | oiPickL _ _ | oiAtL _ | oiToRL _ _ | oiWToR _ | oiToRR _ _ | oiRetLR _ _
  | oiWToL _ | oiRetLL _ _ | oiDoneL _ _ | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    simp only [simRightCell, simRPar, ↓reduceIte]
    try split_ifs
    all_goals simp [SimBody.ownSym]

lemma simLeftCell_ownSym_none_carrier {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym)
    (c : SimClock) (hc : c.valid τ w) (r : ℕ) (hr : r < w)
    (hnone : (simLeftCell τ w SL SR c r).ownSym = none) :
    c.a w = w ∧ c.b w = w ∧
    let a0 := if simLPar τ then SL (w - 1 - r) else SL r
    (∀ r' < w, simCarrySym (Sum.inr (simLeftCell τ w SL SR c r')) = none ∨
               simCarrySym (Sum.inr (simLeftCell τ w SL SR c r')) = some a0) ∧
    (simCarrySym (Sum.inl (simWallCell τ w SL SR c)) = none ∨
     simCarrySym (Sum.inl (simWallCell τ w SL SR c)) = some a0) ∧
    (∀ r' < w, simCarrySym (Sum.inr (simRightCell τ w SL SR c r')) = none ∨
               simCarrySym (Sum.inr (simRightCell τ w SL SR c r')) = some a0) ∧
    ((∃ r' < w, simCarrySym (Sum.inr (simLeftCell τ w SL SR c r')) = some a0) ∨
     simCarrySym (Sum.inl (simWallCell τ w SL SR c)) = some a0 ∨
     (∃ r' < w, simCarrySym (Sum.inr (simRightCell τ w SL SR c r')) = some a0)) := by
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone | p1bOut _ | p1bRet _ | p1bDone
  | ioGo _ | ioPickL _ _ | ioDoneL _ _ | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW | ioChkR _
  | oiGo _ | oiPickL _ _ | oiAtL _ | oiDoneL _ _ | oiEndGo | oiEndW =>
    simp only [simLeftCell] at hnone
    try split_ifs at hnone
    all_goals simp [SimBody.ownSym] at hnone
  | ioToRL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    have hr_eq : r = w - 1 - j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar false then SL (w - 1 - r) else SL r) = SL j := by
      simp only [simLPar, Bool.not_false, ↓reduceIte, hr_eq, show w - 1 - (w - 1 - j) = j by omega]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inl ⟨w - j + pos, by omega, ?_⟩⟩
    · simp only [simLeftCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simLeftCell, ha0, show ¬ (w - j + pos < w - 1 - j) by omega,
        show ¬ (w - j + pos = w - 1 - j) by omega, show ¬ (w - j + pos < w - j + pos) by omega,
        ↓reduceIte, simCarrySym]
  | ioWToR j =>
    rcases hc with ⟨rfl, hjw⟩
    have hr_eq : r = w - 1 - j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar false then SL (w - 1 - r) else SL r) = SL j := by
      simp only [simLPar, Bool.not_false, ↓reduceIte, hr_eq, show w - 1 - (w - 1 - j) = j by omega]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inr (by simp only [simWallCell, simCarrySym, ha0]), fun r' _ => ?_,
      Or.inr (Or.inl (by simp only [simWallCell, simCarrySym, ha0]))⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell]; split_ifs <;> simp [simCarrySym]
  | ioToRR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    have hr_eq : r = w - 1 - j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar false then SL (w - 1 - r) else SL r) = SL j := by
      simp only [simLPar, Bool.not_false, ↓reduceIte, hr_eq, show w - 1 - (w - 1 - j) = j by omega]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inr (Or.inr ⟨pos, by omega, ?_⟩)⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0, show ¬ (pos < pos) by omega, ↓reduceIte, simCarrySym]
  | ioPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hr_eq : r = w - 1 - j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar false then SL (w - 1 - r) else SL r) = SL j := by
      simp only [simLPar, Bool.not_false, ↓reduceIte, hr_eq, show w - 1 - (w - 1 - j) = j by omega]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inr (Or.inr ⟨j, hjw, ?_⟩)⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0, show ¬ (j < j) by omega, ↓reduceIte, simCarrySym]
  | ioRetLR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    have hr_eq : r = w - 1 - j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar false then SL (w - 1 - r) else SL r) = SL j := by
      simp only [simLPar, Bool.not_false, ↓reduceIte, hr_eq, show w - 1 - (w - 1 - j) = j by omega]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inr (Or.inr ⟨pos, by omega, ?_⟩)⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0, show ¬ (pos < pos) by omega, ↓reduceIte, simCarrySym]
  | ioWToL j =>
    rcases hc with ⟨rfl, hjw⟩
    have hr_eq : r = w - 1 - j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar false then SL (w - 1 - r) else SL r) = SL j := by
      simp only [simLPar, Bool.not_false, ↓reduceIte, hr_eq, show w - 1 - (w - 1 - j) = j by omega]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inr (by simp only [simWallCell, simCarrySym, ha0]), fun r' _ => ?_,
      Or.inr (Or.inl (by simp only [simWallCell, simCarrySym, ha0]))⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell]; split_ifs <;> simp [simCarrySym]
  | ioRetLL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    have hr_eq : r = w - 1 - j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar false then SL (w - 1 - r) else SL r) = SL j := by
      simp only [simLPar, Bool.not_false, ↓reduceIte, hr_eq, show w - 1 - (w - 1 - j) = j by omega]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inl ⟨w - j + pos, by omega, ?_⟩⟩
    · simp only [simLeftCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simLeftCell, ha0, show ¬ (w - j + pos < w - 1 - j) by omega,
        show ¬ (w - j + pos = w - 1 - j) by omega, show ¬ (w - j + pos < w - j + pos) by omega,
        ↓reduceIte, simCarrySym]
  | oiToRL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    have hr_eq : r = j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar true then SL (w - 1 - r) else SL r) = SL j := by simp [hr_eq]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inl ⟨j + 1 + pos, by omega, ?_⟩⟩
    · simp only [simLeftCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simLeftCell, ha0, show ¬ (j + 1 + pos < j) by omega,
        show ¬ (j + 1 + pos = j) by omega, show ¬ (j + 1 + pos < j + 1 + pos) by omega,
        ↓reduceIte, simCarrySym]
  | oiWToR j =>
    rcases hc with ⟨rfl, hjw⟩
    have hr_eq : r = j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar true then SL (w - 1 - r) else SL r) = SL j := by simp [hr_eq]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inr (by simp only [simWallCell, simCarrySym, ha0]), fun r' _ => ?_,
      Or.inr (Or.inl (by simp only [simWallCell, simCarrySym, ha0]))⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell]; split_ifs <;> simp [simCarrySym]
  | oiToRR j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    have hr_eq : r = j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar true then SL (w - 1 - r) else SL r) = SL j := by simp [hr_eq]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inr (Or.inr ⟨pos, by omega, ?_⟩)⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0, show ¬ (pos < pos) by omega, ↓reduceIte, simCarrySym]
  | oiPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hr_eq : r = j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar true then SL (w - 1 - r) else SL r) = SL j := by simp [hr_eq]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inr (Or.inr ⟨w - 1 - j, by omega, ?_⟩)⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0, show ¬ (w - 1 - j < w - 1 - j) by omega, ↓reduceIte, simCarrySym]
  | oiRetLR j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    have hr_eq : r = j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar true then SL (w - 1 - r) else SL r) = SL j := by simp [hr_eq]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inr (Or.inr ⟨pos, by omega, ?_⟩)⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell, ha0, show ¬ (pos < pos) by omega, ↓reduceIte, simCarrySym]
  | oiWToL j =>
    rcases hc with ⟨rfl, hjw⟩
    have hr_eq : r = j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar true then SL (w - 1 - r) else SL r) = SL j := by simp [hr_eq]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inr (by simp only [simWallCell, simCarrySym, ha0]), fun r' _ => ?_,
      Or.inr (Or.inl (by simp only [simWallCell, simCarrySym, ha0]))⟩
    · simp only [simLeftCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell]; split_ifs <;> simp [simCarrySym]
  | oiRetLL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    have hr_eq : r = j := by
      simp only [simLeftCell] at hnone; split_ifs at hnone <;> simp [SimBody.ownSym] at hnone; omega
    have ha0 : (if simLPar true then SL (w - 1 - r) else SL r) = SL j := by simp [hr_eq]
    refine ⟨rfl, rfl, fun r' _ => ?_, Or.inl rfl, fun r' _ => ?_, Or.inl ⟨j + 1 + pos, by omega, ?_⟩⟩
    · simp only [simLeftCell, ha0]; split_ifs <;> simp [simCarrySym]
    · simp only [simRightCell]; split_ifs <;> simp [simCarrySym]
    · simp only [simLeftCell, ha0, show ¬ (j + 1 + pos < j) by omega,
        show ¬ (j + 1 + pos = j) by omega, show ¬ (j + 1 + pos < j + 1 + pos) by omega,
        ↓reduceIte, simCarrySym]

private lemma sim_div_mod_site (w s r : ℕ) (hr : r < w + 1) :
    (s * (w + 1) + r) / (w + 1) = s ∧ (s * (w + 1) + r) % (w + 1) = r := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Master macro-extraction identity: `extractMacro (renderSimConfig S ts) = S` for EVERY
    valid clock assignment `ts` and EVERY macro tape `S`! -/
theorem extractMacro_renderSimConfig {M : WallLift} {w K : ℕ} (hw : 1 ≤ w)
    (u₀ : M.Sym) (S : Fin K → Fin w → M.Sym)
    (ts : Fin (K + 1) → SimClock) (hts : SimValidClocks w K ts) :
    extractMacro w K u₀ (renderSimConfig w K u₀ S ts) = S := by
  rcases hts with ⟨hval, hnoov, _, hRcap⟩
  funext s j
  have hj_lt : j.val < w := j.isLt
  let seg := s.val + 1
  let r := if simSegPar seg then w - 1 - j.val else j.val
  have hr_lt : r < w := by
    change (if simSegPar seg then w - 1 - j.val else j.val) < w
    split_ifs <;> omega
  have hseg_lt : seg < K + 1 := by dsimp [seg]; omega
  have hslot_back : (if simSegPar seg then w - 1 - r else r) = j.val := by
    change (if simSegPar seg then w - 1 - (if simSegPar seg then w - 1 - j.val else j.val)
            else (if simSegPar seg then w - 1 - j.val else j.val)) = j.val
    split_ifs <;> omega
  have hpad_eq : padSlot u₀ S seg (if simSegPar seg then w - 1 - r else r) = S s j := by
    rw [hslot_back]
    have h1 : 1 ≤ seg ∧ seg < K + 1 := by dsimp [seg]; omega
    simp only [padSlot, h1, and_self, ↓reduceDIte, j.isLt, seg, Nat.add_sub_cancel, Fin.eta]
  have hpad_ite : (if simSegPar seg then padSlot u₀ S seg (w - 1 - r) else padSlot u₀ S seg r) = S s j := by
    rw [← apply_ite (padSlot u₀ S seg)]; exact hpad_eq
  have hidx_lt : seg * (w + 1) + r < (K + 2) * (w + 1) - 1 := by
    have h1 : (seg + 1) * (w + 1) ≤ (K + 2) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (seg + 1) * (w + 1) = seg * (w + 1) + w + 1 := by ring
    omega
  obtain ⟨hdiv, hmod⟩ := sim_div_mod_site w seg r (by omega)
  have hrender : renderSimConfig w K u₀ S ts ⟨seg * (w + 1) + r, hidx_lt⟩ =
      Sum.inr (renderSimBody w K u₀ S ts seg r) := by
    simp only [renderSimConfig, hdiv, hmod, show r ≠ w by omega, ↓reduceIte]
  simp only [extractMacro, show s.val + 1 = seg from rfl,
    show (if simSegPar seg then w - 1 - j.val else j.val) = r from rfl,
    hidx_lt, ↓reduceDIte, hrender]
  have hs0 : 0 < seg := by dsimp [seg]; omega
  have hs1 : seg - 1 < K + 1 := by dsimp [seg]; omega
  simp only [renderSimBody, hs0, hs1, hseg_lt, ↓reduceDIte]
  by_cases hrb : r < (ts ⟨seg - 1, hs1⟩).b w
  · simp only [hrb, ↓reduceIte]
    have hown := simRightCell_ownSym (simWallTau (seg - 1)) w (padSlot u₀ S (seg - 1))
      (padSlot u₀ S seg) (ts ⟨seg - 1, hs1⟩) (hval ⟨seg - 1, hs1⟩) r hr_lt
    have hpar : simRPar (simWallTau (seg - 1)) = simSegPar seg := by
      simpa [show seg - 1 + 1 = seg by omega] using simRPar_wallTau (seg - 1)
    rw [hpar, hpad_ite] at hown
    rw [hown]
  · simp only [hrb, ↓reduceIte]
    by_cases hla : w - r ≤ (ts ⟨seg, hseg_lt⟩).a w
    · simp only [hla, ↓reduceIte]
      cases hown : (simLeftCell (simWallTau seg) w (padSlot u₀ S seg) (padSlot u₀ S (seg + 1))
          (ts ⟨seg, hseg_lt⟩) r).ownSym with
      | some u =>
        have hu := simLeftCell_ownSym (simWallTau seg) w (padSlot u₀ S seg) (padSlot u₀ S (seg + 1))
          (ts ⟨seg, hseg_lt⟩) (hval ⟨seg, hseg_lt⟩) r hr_lt hown
        rw [simLPar_wallTau, hpad_ite] at hu
        exact hu
      | none =>
        obtain ⟨ha_w, hb_w, hLcar, hWcar, hRcar, hexCar⟩ :=
          simLeftCell_ownSym_none_carrier (simWallTau seg) w (padSlot u₀ S seg) (padSlot u₀ S (seg + 1))
            (ts ⟨seg, hseg_lt⟩) (hval ⟨seg, hseg_lt⟩) r hr_lt hown
        have ha0_eq : (if simLPar (simWallTau seg) then padSlot u₀ S seg (w - 1 - r) else padSlot u₀ S seg r) = S s j := by
          rw [simLPar_wallTau]; exact hpad_ite
        rw [ha0_eq] at hLcar hWcar hRcar hexCar
        have hprev_b0 : (ts ⟨seg - 1, hs1⟩).b w = 0 := by
          have hov := hnoov ⟨seg - 1, hs1⟩ (by dsimp; omega)
          have hsub_seg : seg - 1 + 1 = seg := Nat.sub_add_cancel (by dsimp [seg]; omega)
          have hidx : (⟨(⟨seg - 1, hs1⟩ : Fin (K + 1)).val + 1, by dsimp; omega⟩ : Fin (K + 1)) = ⟨seg, hseg_lt⟩ :=
            Fin.ext hsub_seg
          rw [hidx, ha_w] at hov; omega
        have hseg_ltK : seg < K := by
          by_contra hge
          have hEqK : (⟨seg, hseg_lt⟩ : Fin (K + 1)) = ⟨K, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hEqK] at hb_w hown
          have hcap := hRcap
          cases htsK : ts ⟨K, by omega⟩ <;> rw [htsK] at hcap hown
          all_goals first
            | exact False.elim hcap
            | (simp only [simLeftCell] at hown; split_ifs at hown; all_goals simp [SimBody.ownSym] at hown)
        have hwin_lt : ∀ off, off < 2 * w + 1 → seg * (w + 1) + off < (K + 2) * (w + 1) - 1 := by
          intro off hoff
          have h1 : (seg + 2) * (w + 1) ≤ (K + 2) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          have h2 : (seg + 2) * (w + 1) = seg * (w + 1) + 2 * w + 2 := by ring
          omega
        have hwin_val : ∀ off (hoff : off < 2 * w + 1),
            renderSimConfig w K u₀ S ts ⟨seg * (w + 1) + off, hwin_lt off hoff⟩ =
              if off < w then
                Sum.inr (simLeftCell (simWallTau seg) w (padSlot u₀ S seg) (padSlot u₀ S (seg + 1)) (ts ⟨seg, hseg_lt⟩) off)
              else if off = w then
                Sum.inl (simWallCell (simWallTau seg) w (padSlot u₀ S seg) (padSlot u₀ S (seg + 1)) (ts ⟨seg, hseg_lt⟩))
              else
                Sum.inr (simRightCell (simWallTau seg) w (padSlot u₀ S seg) (padSlot u₀ S (seg + 1)) (ts ⟨seg, hseg_lt⟩) (off - (w + 1))) := by
          intro off hoff
          by_cases h1 : off < w
          · obtain ⟨hd, hm⟩ := sim_div_mod_site w seg off (by omega)
            simp only [h1, ↓reduceIte, renderSimConfig, hd, hm, show off ≠ w by omega,
              renderSimBody, hs0, hs1, ↓reduceDIte, hprev_b0, Nat.not_lt_zero, hseg_lt, ha_w,
              show w - off ≤ w by omega]
          · by_cases h2 : off = w
            · subst off
              obtain ⟨hd, hm⟩ := sim_div_mod_site w seg w (by omega)
              simp only [lt_irrefl, ↓reduceIte, renderSimConfig, hd, hm, hseg_lt, ↓reduceDIte]
            · have hgt : w + 1 ≤ off := by omega
              have hrem : off - (w + 1) < w := by omega
              have hrewrite : seg * (w + 1) + off = (seg + 1) * (w + 1) + (off - (w + 1)) := by ring_nf; omega
              obtain ⟨hd, hm⟩ := sim_div_mod_site w (seg + 1) (off - (w + 1)) (by omega)
              rw [← hrewrite] at hd hm
              have hpos1 : 0 < seg + 1 := by omega
              have hsub1 : seg + 1 - 1 = seg := by omega
              simp only [h1, h2, ↓reduceIte, renderSimConfig, hd, hm, show off - (w + 1) ≠ w by omega,
                renderSimBody, hpos1, show seg + 1 - 1 < K + 1 by omega, ↓reduceDIte]
              have hfin : (⟨seg + 1 - 1, by omega⟩ : Fin (K + 1)) = ⟨seg, hseg_lt⟩ := Fin.ext hsub1
              rw [hfin, hb_w]
              simp only [hrem, ↓reduceIte, hsub1]
        have hfind : ((List.range (2 * w + 1)).findSome? fun off =>
              if hoff : seg * (w + 1) + off < (K + 2) * (w + 1) - 1 then
                simCarrySym (renderSimConfig w K u₀ S ts ⟨seg * (w + 1) + off, hoff⟩)
              else none) = some (S s j) := by
          apply list_findSome_eq_some_of_all_eq
          · intro off hoff
            rw [List.mem_range] at hoff
            simp only [hwin_lt off hoff, ↓reduceDIte, hwin_val off hoff]
            split_ifs with h1 h2
            · exact hLcar off h1
            · exact hWcar
            · exact hRcar (off - (w + 1)) (by omega)
          · rcases hexCar with ⟨r', hr', hcr⟩ | hcw | ⟨r', hr', hcr⟩
            · refine ⟨r', List.mem_range.mpr (by omega), ?_⟩
              simp only [hwin_lt r' (by omega), ↓reduceDIte, hwin_val r' (by omega), hr', ↓reduceIte, hcr]
            · refine ⟨w, List.mem_range.mpr (by omega), ?_⟩
              simp only [hwin_lt w (by omega), ↓reduceDIte, hwin_val w (by omega), lt_irrefl, ↓reduceIte, hcw]
            · refine ⟨w + 1 + r', List.mem_range.mpr (by omega), ?_⟩
              simp only [hwin_lt (w + 1 + r') (by omega), ↓reduceDIte, hwin_val (w + 1 + r') (by omega),
                show ¬ (w + 1 + r' < w) by omega, show ¬ (w + 1 + r' = w) by omega, ↓reduceIte,
                show w + 1 + r' - (w + 1) = r' by omega, hcr]
        rw [hfind]; rfl
    · simp only [hla, ↓reduceIte, SimBody.ownSym]
      exact hpad_eq


/-! #### Part 3C: Allowed-Bigram Soundness (`renderSimConfig_allowed`) & Bridge Step (`renderSimConfig_bridge_step`) -/

/-- Whether clock `c` has entered Phase 2 (`io*` or `oi*`). -/
@[simp] def SimClock.isPhase2 : SimClock → Bool
  | .rest | .p1aOut _ | .p1aRet _ | .p1aDone | .p1bOut _ | .p1bRet _ | .p1bDone => false
  | _ => true

lemma SimClock.isPhase2_false_of_okAtLeftEnd {c : SimClock} (h : c.okAtLeftEnd) : c.isPhase2 = false := by
  cases c <;> simp [okAtLeftEnd] at h ⊢

lemma SimClock.isPhase2_false_of_okAtRightEnd {c : SimClock} (h : c.okAtRightEnd) : c.isPhase2 = false := by
  cases c <;> simp [okAtRightEnd] at h ⊢

lemma simWallCell_tau {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) : (simWallCell τ w SL SR c).tau = τ := by
  cases c with
  | ioChkR _ => rcases hc with ⟨rfl, _⟩; rfl
  | _ => rfl

lemma simLeftCell_par {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) (r : ℕ) : (simLeftCell τ w SL SR c r).par = simLPar τ := by
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone | p1bOut _ | p1bRet _ | p1bDone =>
    simp only [simLeftCell]; split_ifs <;> rfl
  | ioGo _ | ioPickL _ _ | ioToRL _ _ | ioWToR _ | ioToRR _ _ | ioPair _ | ioRetLR _ _
  | ioWToL _ | ioRetLL _ _ | ioDoneL _ _ | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW | ioChkR _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simLeftCell]; (try split_ifs) <;> rfl
  | oiGo _ | oiPickL _ _ | oiAtL _ | oiToRL _ _ | oiWToR _ | oiToRR _ _ | oiPair _ | oiRetLR _ _
  | oiWToL _ | oiRetLL _ _ | oiDoneL _ _ | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simLeftCell]; (try split_ifs) <;> rfl

lemma simRightCell_par {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) (r : ℕ) : (simRightCell τ w SL SR c r).par = simRPar τ := by
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone | p1bOut _ | p1bRet _ | p1bDone =>
    simp only [simRightCell]; split_ifs <;> rfl
  | ioGo _ | ioPickL _ _ | ioToRL _ _ | ioWToR _ | ioToRR _ _ | ioPair _ | ioRetLR _ _
  | ioWToL _ | ioRetLL _ _ | ioDoneL _ _ | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW | ioChkR _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simRightCell]; (try split_ifs) <;> rfl
  | oiGo _ | oiPickL _ _ | oiAtL _ | oiToRL _ _ | oiWToR _ | oiToRR _ _ | oiPair _ | oiRetLR _ _
  | oiWToL _ | oiRetLL _ _ | oiDoneL _ _ | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simRightCell]; (try split_ifs) <;> rfl

lemma simLeftCell_pairValid {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock) (r : ℕ) :
    (simLeftCell τ w SL SR c r).pairValid M = true := by
  cases c <;> simp only [simLeftCell] <;> (try split_ifs) <;> rfl

lemma simRightCell_pairValid {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) (hok : c.isPhase2 = true → PairStackOk w SL SR) (r : ℕ) :
    (simRightCell τ w SL SR c r).pairValid M = true := by
  cases c with
  | ioPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [simRightCell]; split_ifs with h1 h2
    · rfl
    · cases hst : stAtFn SL SR j
      · simpa [SimBody.pairValid] using hp.2 j hjw hst
      · rfl
    · rfl
  | oiPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [simRightCell]; split_ifs with h1 h2
    · rfl
    · cases hst : stAtFn SL SR j
      · simpa [SimBody.pairValid] using hp.2 j hjw hst
      · rfl
    · rfl
  | _ => simp only [simRightCell]; (try split_ifs) <;> rfl

lemma simWallCell_isLeftWall_of_b_zero {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) {c : SimClock} (hb : c.b w = 0) :
    (simWallCell τ w SL SR c).isLeftWall = true := by
  cases c <;> simp [SimClock.b] at hb <;> first | rfl | omega

lemma simClock_eq_rest_of_a_zero {w : ℕ} (hw : 1 ≤ w) {c : SimClock} (ha : c.a w = 0) :
    c = .rest := by
  cases c <;> simp [SimClock.a] at ha <;> first | rfl | omega

lemma simLeftCell_adj_allowed {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) (r : ℕ) (hr : r + 1 < w) (ha : w - r ≤ c.a w) :
    simAllowed M (Sum.inr (simLeftCell τ w SL SR c r)) (Sum.inr (simLeftCell τ w SL SR c (r + 1))) = true := by
  cases c with
  | rest => simp [SimClock.a] at ha; omega
  | p1aOut d =>
    simp only [SimClock.a] at ha; simp only [SimClock.valid] at hc
    simp only [simLeftCell]
    split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1aRet d =>
    simp only [SimClock.valid] at hc; simp only [simLeftCell]
    split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1aDone | p1bOut _ | p1bRet _ | p1bDone =>
    cases τ <;> rfl
  | ioGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    simp only [simLeftCell]
    split_ifs with h1 h2
    · rfl
    · simp only [show r + 1 = w - j by omega, decide_true]; rfl
    · omega
    · simp only [show r + 1 ≠ w - j by omega, decide_false]; rfl
  | ioPickL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> try omega
    all_goals first
      | rfl
      | (simp only [show r + 1 = w - j by omega, decide_true]; rfl)
      | (simp only [show r + 1 ≠ w - j by omega, decide_false]; rfl)
      | (simp only [show pos = 0 by omega, decide_true]; rfl)
      | (simp only [show pos ≠ 0 by omega, decide_false]; rfl)
  | ioToRL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | ioWToR j | ioToRR j _ | ioPair j | ioRetLR j _ | ioWToL j =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | ioRetLL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | ioDoneL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell]
    split_ifs <;> try omega
    all_goals first
      | rfl
      | (simp only [show r + 1 = w - 1 - j by omega, decide_true]; rfl)
      | (simp only [show r + 1 ≠ w - 1 - j by omega, decide_false]; rfl)
  | ioEndGo | ioEndW | ioChkR _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    simp only [simLeftCell, show r + 1 ≠ 0 by omega, decide_false]; rfl
  | ioEndPick pos =>
    rcases hc with ⟨rfl, hpos⟩
    simp only [simLeftCell]
    split_ifs <;> try omega
    all_goals first
      | rfl
      | (simp only [show pos ≠ 0 by omega, decide_false]; rfl)
  | ioEndL pos =>
    rcases hc with ⟨rfl, hpos⟩
    simp only [simLeftCell]
    split_ifs <;> try omega
    all_goals first
      | rfl
      | (simp only [show pos ≠ 0 by omega, decide_false]; rfl)
  | oiGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiPickL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiAtL j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiToRL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiWToR j | oiToRR j _ | oiPair j | oiRetLR j _ | oiWToL j =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiRetLL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiDoneL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; rfl

lemma simLeftCell_wall_allowed {M : WallLift} (τ : Bool) (w : ℕ) (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) (hok : c.isPhase2 = true → PairStackOk w SL SR) (ha : 1 ≤ c.a w) :
    simAllowed M (Sum.inr (simLeftCell τ w SL SR c (w - 1))) (Sum.inl (simWallCell τ w SL SR c)) = true := by
  cases c with
  | rest => simp [SimClock.a] at ha
  | p1aOut d =>
    simp only [SimClock.valid] at hc; simp only [simLeftCell, simWallCell]
    split_ifs <;> cases τ <;> rfl
  | p1aRet d =>
    simp only [SimClock.valid] at hc; simp only [simLeftCell, simWallCell]
    split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1aDone | p1bOut _ | p1bRet _ | p1bDone =>
    cases τ <;> rfl
  | ioGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    simp only [simLeftCell, simWallCell, show ¬ (w - 1 < w - j) by omega, ↓reduceIte, simAllowed]; rfl
  | ioPickL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell, simWallCell]
    split_ifs <;> first | omega | rfl
  | ioToRL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell, simWallCell]
    split_ifs <;> first | omega | rfl
  | ioWToR j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simLeftCell, simWallCell]
    split_ifs with h1 h2
    · omega
    · have hj0 : j = 0 := by omega
      subst hj0; simp [stAtFn, simAllowed]
    · rfl
  | ioToRR j _ | ioPair j | ioRetLR j _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    have hjw : j < w := by simp only [SimClock.valid] at hc; omega
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | ioWToL j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | ioRetLL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | ioDoneL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | ioEndGo | ioEndW | ioChkR _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; rfl
  | ioEndPick pos | ioEndL pos =>
    rcases hc with ⟨rfl, hpos⟩
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | oiGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    simp only [simLeftCell, simWallCell, show ¬ (w - 1 < j) by omega, ↓reduceIte]; rfl
  | oiPickL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | oiAtL j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | oiToRL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | oiWToR j | oiToRR j _ | oiPair j | oiRetLR j _ =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ
    have hjw : j < w := by simp only [SimClock.valid] at hc; omega
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | oiWToL j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [simLeftCell, simWallCell]
    split_ifs with h1 h2
    · omega
    · have hj_last : j + 1 = w := by omega
      rw [hj_last, hp.1]; rfl
    · rfl
  | oiRetLL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | oiDoneL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell, simWallCell]; split_ifs <;> first | omega | rfl
  | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; rfl

lemma simWall_rightCell_allowed {M : WallLift} (τ : Bool) (w : ℕ) (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) (hok : c.isPhase2 = true → PairStackOk w SL SR) (hb : 1 ≤ c.b w) :
    simAllowed M (Sum.inl (simWallCell τ w SL SR c)) (Sum.inr (simRightCell τ w SL SR c 0)) = true := by
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone => simp [SimClock.b] at hb
  | p1bOut d =>
    simp only [SimClock.valid] at hc; simp only [simWallCell, simRightCell]
    split_ifs <;> cases τ <;> rfl
  | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [simWallCell, simRightCell]
    split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1bDone => cases τ <;> rfl
  | ioGo j | ioPickL j _ | ioToRL j _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    have hj1 : 1 ≤ j := by simp only [SimClock.valid] at hc; omega
    subst hτ
    simp only [simWallCell, simRightCell, show 0 < j by omega, ↓reduceIte, stAtFn]; rfl
  | ioWToR j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [simWallCell, simRightCell]
    split_ifs with h0
    · simp [stAtFn, simAllowed]
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [simAllowed, SimBody.pairValid, Bool.not_true, SimBody.par, SimWall.tau,
        simRPar, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, stAtFn,
        Bool.true_and]
      exact hp.2 0 hjw rfl
  | ioToRR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simWallCell, simRightCell]; split_ifs <;> first | omega | simp [stAtFn, simAllowed]
  | ioPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [simWallCell, simRightCell]
    split_ifs with h0 h0'
    · simp [stAtFn, simAllowed]
    · have hj0 : j = 0 := by omega
      subst hj0
      simp [stAtFn, simAllowed, SimBody.pairValid, hp.2 0 hjw rfl]
    · omega
  | ioRetLR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simWallCell, simRightCell]; split_ifs <;> first | omega | simp [stAtFn, simAllowed]
  | ioWToL j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [simWallCell, simRightCell, Nat.zero_le, ↓reduceIte, stAtFn]
    by_cases hj0 : j = 0
    · subst hj0
      simp [simAllowed, stAtFn, hp.2 0 hjw rfl]
    · simp [simAllowed, show ¬ (0 = j) by omega]
  | ioRetLL j _ | ioDoneL j _ =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simWallCell, simRightCell, Nat.zero_le, ↓reduceIte, stAtFn]; rfl
  | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simWallCell, simRightCell, stAtFn]; rfl
  | ioChkR pos =>
    rcases hc with ⟨rfl, hpos⟩
    simp only [simWallCell, simRightCell]; split_ifs <;> first | omega | (simp only [stAtFn]; rfl)
  | oiGo j | oiPickL j _ | oiAtL j | oiToRL j _ =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simWallCell, simRightCell]; split_ifs <;> rfl
  | oiWToR j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simWallCell, simRightCell, show 0 < w - j by omega, ↓reduceIte]; rfl
  | oiToRR j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simWallCell, simRightCell]; split_ifs <;> first | omega | rfl
  | oiPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [simWallCell, simRightCell]
    split_ifs with h1 h2
    · rfl
    · have hj_last : j + 1 = w := by omega
      have hst_w : (stAtFn SL SR j || (SL j).isLeft || (SR j).isLeft) = true := by
        simpa [stAtFn, ← hj_last] using hp.1
      have hpv : (SimBody.hPair true (stAtFn SL SR j) (SL j) (SR j)).pairValid M = true := by
        cases hst : stAtFn SL SR j
        · simpa [SimBody.pairValid] using hp.2 j hjw hst
        · rfl
      simp only [simAllowed, hpv, Bool.not_true, SimBody.par, SimWall.tau, simRPar,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simpa [Bool.or_assoc] using hst_w
    · omega
  | oiRetLR j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simWallCell, simRightCell]; split_ifs <;> first | omega | rfl
  | oiWToL j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [simWallCell, simRightCell]
    split_ifs with h1
    · rfl
    · have hj_last : j + 1 = w := by omega
      have hw1 : w - 1 - 0 = j := by omega
      have hst_w : stAtFn SL SR (j + 1) = true := by rw [hj_last]; exact hp.1
      simp only [simAllowed, SimBody.pairValid, Bool.not_true, SimBody.par, SimWall.tau, simRPar,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hw1, hst_w, Bool.true_and]
      cases hst : stAtFn SL SR j
      · have hdisj : (SL j).isLeft = true ∨ (SR j).isLeft = true := by
          simp only [stAtFn, hst, Bool.false_or, Bool.or_eq_true] at hst_w; exact hst_w
        have hal := hp.2 j hjw hst
        rcases hdisj with h | h <;> simp [hal, h]
      · simp
  | oiRetLL j _ | oiDoneL j _ =>
    rcases hc with ⟨rfl, hjw, _⟩
    simp only [simWallCell, simRightCell, show 0 < w - 1 - j by omega, ↓reduceIte]; rfl
  | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; rfl

lemma simRightCell_adj_allowed {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym) (c : SimClock)
    (hc : c.valid τ w) (hok : c.isPhase2 = true → PairStackOk w SL SR)
    (r : ℕ) (hr : r + 1 < c.b w) :
    simAllowed M (Sum.inr (simRightCell τ w SL SR c r)) (Sum.inr (simRightCell τ w SL SR c (r + 1))) = true := by
  have hrb_le := c.b_le hc
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone => simp [SimClock.b] at hr
  | p1bOut d =>
    simp only [SimClock.b] at hr; simp only [simRightCell]
    split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.b] at hr; simp only [simRightCell]
    split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1bDone => cases τ <;> rfl
  | ioGo j | ioPickL j _ | ioToRL j _ | ioWToR j =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simRightCell]
    split_ifs <;> try omega
    all_goals first
      | rfl
      | (simp only [show r + 1 ≠ j by omega, decide_false]; rfl)
      | (simp only [show r + 1 = j by omega, decide_true]; rfl)
  | ioToRR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    have hp := hok rfl
    simp only [simRightCell]
    split_ifs <;> try omega
    all_goals first
      | rfl
      | (simp only [show r + 1 ≠ j by omega, decide_false]; rfl)
      | (simp only [show r + 1 = j by omega, decide_true]; rfl)
      | (simp only [show pos + 1 ≠ j by omega, decide_false]; rfl)
      | (simp only [show pos + 1 = j by omega, decide_true, show r + 1 = j by omega,
          simAllowed, SimBody.pairValid, Bool.not_true, Bool.or_self, SimBody.par,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and];
         cases hst : stAtFn SL SR j; exact hp.2 j hjw hst; rfl)
  | ioPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    have hpv : (SimBody.hPair false (stAtFn SL SR j) (SL j) (SR j)).pairValid M = true := by
      cases hst : stAtFn SL SR j; simpa [SimBody.pairValid] using hp.2 j hjw hst; rfl
    simp only [simRightCell]
    split_ifs <;> try omega
    all_goals first | rfl | (simp only [simAllowed, hpv]; rfl)
  | ioRetLR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    have hp := hok rfl
    simp only [simRightCell]
    split_ifs <;> try omega
    all_goals first
      | rfl
      | (simp only [show r ≠ j by omega, decide_false]; rfl)
      | (simp only [show r = j by omega, decide_true]; rfl)
      | (by_cases hre : r + 1 = j
         · rw [hre]
           simp only [↓reduceIte, simAllowed,
             SimBody.pairValid, Bool.not_true, Bool.or_self, SimBody.par, bne_self_eq_false,
             Bool.false_eq_true, stAtFn, Bool.or_assoc, beq_self_eq_true, Bool.and_true]
           cases hst : stAtFn SL SR j
           · exact hp.2 j hjw hst
           · rfl
         · simp only [hre, decide_false]; rfl)
  | ioWToL j | ioRetLL j _ | ioDoneL j _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simRightCell]
    split_ifs <;> try omega
    all_goals first
      | rfl
      | (simp only [show r ≠ j by omega, decide_false]; rfl)
      | (simp only [show r = j by omega, decide_true]; rfl)
  | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [SimClock.b] at hr
    simp only [simRightCell, show r + 1 ≠ w by omega, decide_false]; rfl
  | ioChkR pos =>
    rcases hc with ⟨rfl, hpos⟩; simp only [SimClock.b] at hr
    simp only [simRightCell]
    split_ifs <;> try omega
    all_goals first
      | rfl
      | (simp only [show pos + 1 ≠ w by omega, decide_false]; rfl)
      | (simp only [show r + 1 ≠ w by omega, decide_false]; rfl)
  | oiGo j | oiPickL j _ | oiAtL j | oiToRL j _ | oiWToR j =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simRightCell]; split_ifs <;> first | omega | rfl
  | oiToRR j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    have hp := hok rfl
    simp only [simRightCell]; split_ifs <;> try (first | omega | rfl)
    have hrj : w - 1 - r = j := by omega
    simp only [simAllowed, SimBody.pairValid, Bool.not_true, Bool.or_self, SimBody.par,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrj]
    cases hst : stAtFn SL SR j; exact hp.2 j hjw hst; rfl
  | oiPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    have hpv : (SimBody.hPair true (stAtFn SL SR j) (SL j) (SR j)).pairValid M = true := by
      cases hst : stAtFn SL SR j; simpa [SimBody.pairValid] using hp.2 j hjw hst; rfl
    simp only [simRightCell]; split_ifs <;> try (first | omega | rfl)
    all_goals (simp only [simAllowed, hpv]; rfl)
  | oiRetLR j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    have hp := hok rfl
    simp only [simRightCell]; split_ifs <;> try (first | omega | rfl)
    have hrj : w - 1 - (r + 1) = j := by omega
    simp only [simAllowed, SimBody.pairValid, Bool.not_true, Bool.or_self, SimBody.par,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrj, stAtFn, Bool.or_assoc,
      beq_self_eq_true, Bool.and_true]
    cases hst : stAtFn SL SR j
    · exact hp.2 j (by omega) hst
    · rfl
  | oiWToL j | oiRetLL j _ | oiDoneL j _ =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simRightCell]; split_ifs <;> first | omega | rfl
  | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; rfl

lemma simLeftWall_leftCell_allowed {M : WallLift} (τ : Bool) (w : ℕ) (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) (hwL : wL.isLeftWall = true) (hwL_tau : wL.tau = !τ)
    (c : SimClock) (hc : c.valid τ w) (ha : c.a w = w) :
    simAllowed M (Sum.inl wL) (Sum.inr (simLeftCell τ w SL SR c 0)) = true := by
  have hcase : ∀ x : SimBody M,
      simAllowed M (Sum.inl wL) (Sum.inr x) = simAllowed M (Sum.inl (.rest (!τ))) (Sum.inr x) := by
    intro x
    cases wL <;> simp at hwL hwL_tau <;> subst hwL_tau <;> simp [simAllowed]
  rw [hcase]
  cases c with
  | rest => simp [SimClock.a] at ha; omega
  | p1aOut d =>
    simp only [SimClock.a] at ha; simp only [simLeftCell, show 0 = w - 1 - d by omega, ↓reduceIte]
    cases τ <;> rfl
  | p1aRet d =>
    simp only [SimClock.valid] at hc; simp only [simLeftCell]
    split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1aDone | p1bOut _ | p1bRet _ | p1bDone => cases τ <;> rfl
  | ioGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | ioPickL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | ioToRL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | ioWToR j | ioToRR j _ | ioPair j | ioRetLR j _ | ioWToL j =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | ioRetLL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | ioDoneL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simLeftCell]
    split_ifs <;> try omega
    all_goals first | rfl | (simp only [show 0 = w - 1 - j by omega, decide_true]; rfl)
  | ioEndGo | ioEndW | ioChkR _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; rfl
  | ioEndPick pos | ioEndL pos =>
    rcases hc with ⟨rfl, hpos⟩
    simp only [simLeftCell]
    split_ifs <;> try omega
    all_goals first | rfl | (simp only [show pos = 0 by omega, decide_true]; rfl)
  | oiGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    simp only [simLeftCell, show 0 < j by omega, ↓reduceIte]; rfl
  | oiPickL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiAtL j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simLeftCell]
    split_ifs with h1 h2
    · rfl
    · have hj0 : j = 0 := by omega
      subst hj0; simp [stAtFn, simAllowed]
    · omega
  | oiToRL j pos | oiRetLL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiWToR j | oiToRR j _ | oiPair j | oiRetLR j _ | oiWToL j =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simLeftCell]; split_ifs <;> first | omega | rfl
  | oiDoneL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simLeftCell, Nat.zero_le, ↓reduceIte]; rfl
  | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; rfl

lemma simRightCell_restWall_allowed {M : WallLift} (τ : Bool) (w : ℕ) (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (c : SimClock) (hc : c.valid τ w)
    (hok : c.isPhase2 = true → PairStackOk w SL SR) (hb : c.b w = w) :
    simAllowed M (Sum.inr (simRightCell τ w SL SR c (w - 1))) (Sum.inl (.rest (!τ))) = true := by
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone => simp [SimClock.b] at hb; omega
  | p1bOut d =>
    simp only [SimClock.b] at hb; simp only [simRightCell, show ¬ (w - 1 < d) by omega, ↓reduceIte]
    cases τ <;> rfl
  | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [simRightCell]
    split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1bDone => cases τ <;> rfl
  | ioGo j | ioPickL j _ | ioToRL j _ | ioWToR j =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    have hjw : j < w := by simp only [SimClock.valid] at hc; omega
    subst hτ; simp only [simRightCell, show ¬ (w - 1 < j) by omega, ↓reduceIte]; rfl
  | ioToRR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simRightCell]
    split_ifs <;> first | omega | rfl
  | ioPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    have hpv : (SimBody.hPair false (stAtFn SL SR j) (SL j) (SR j)).pairValid M = true := by
      cases hst : stAtFn SL SR j; simpa [SimBody.pairValid] using hp.2 j hjw hst; rfl
    simp only [simRightCell]
    split_ifs with h1 h2
    · omega
    · simp only [simAllowed, hpv]; rfl
    · rfl
  | ioRetLR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [simRightCell]
    split_ifs <;> try omega
    all_goals first | rfl | (simp only [show w - 1 = j by omega, decide_true]; rfl)
  | ioWToL j | ioRetLL j _ | ioDoneL j _ =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    have hjw : j < w := by simp only [SimClock.valid] at hc; omega
    subst hτ; simp only [simRightCell]
    split_ifs with hle
    · simp only [show w - 1 = j by omega, decide_true]; rfl
    · rfl
  | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW =>
    have hτ : τ = false := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simRightCell, show w - 1 + 1 = w by omega, decide_true]; rfl
  | ioChkR pos =>
    rcases hc with ⟨rfl, hpos⟩
    simp only [simRightCell]
    split_ifs <;> try omega
    all_goals first
      | (simp only [show pos + 1 = w by omega, decide_true]; rfl)
      | (simp only [show w - 1 + 1 = w by omega, decide_true]; rfl)
  | oiGo j | oiPickL j _ | oiAtL j | oiToRL j _ | oiWToR j =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; simp only [simRightCell]; split_ifs <;> rfl
  | oiToRR j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    have hp := hok rfl
    simp only [simRightCell]; split_ifs with h1 h2 h3
    · omega
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [simAllowed, SimBody.pairValid, Bool.not_true, SimBody.par, SimWall.tau,
        simLPar, Bool.not_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        stAtFn, Bool.true_and, show w - 1 - (w - 1) = 0 by omega]
      exact hp.2 0 hjw rfl
    · rfl
    · rfl
  | oiPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    have hpv : (SimBody.hPair true (stAtFn SL SR j) (SL j) (SR j)).pairValid M = true := by
      cases hst : stAtFn SL SR j; simpa [SimBody.pairValid] using hp.2 j hjw hst; rfl
    simp only [simRightCell]; split_ifs with h1 h2
    · omega
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [stAtFn] at hpv
      simp only [simAllowed, stAtFn, hpv]; rfl
    · rfl
  | oiRetLR j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [simRightCell]; split_ifs <;> first | omega | rfl
  | oiWToL j | oiRetLL j _ | oiDoneL j _ =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    have hjw : j < w := by simp only [SimClock.valid] at hc; omega
    subst hτ; simp only [simRightCell, show ¬ (w - 1 < w - 1 - j) by omega, ↓reduceIte]; rfl
  | oiEndGo | oiEndW =>
    have hτ : τ = true := by simp only [SimClock.valid] at hc; tauto
    subst hτ; rfl

/-- **Master Allowed-Bigram Theorem**: every nearest-neighbour bond of `renderSimConfig w K u₀ S ts`
    is allowed whenever `SimValidClocks w K ts` and `StackOk w K S`! -/
theorem renderSimConfig_allowed {M : WallLift} {w K : ℕ} (hw : 1 ≤ w) (u₀ : M.Sym)
    {S : Fin K → Fin w → M.Sym} (hok : StackOk w K S)
    {ts : Fin (K + 1) → SimClock} (hts : SimValidClocks w K ts)
    (i : Fin ((K + 2) * (w + 1) - 1)) (hi : i.val + 1 < (K + 2) * (w + 1) - 1) :
    simAllowed M (renderSimConfig w K u₀ S ts i) (renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩) = true := by
  rcases hts with ⟨hval, hnoov, hLcap, hRcap⟩
  have hpair_ok : ∀ m : Fin (K + 1), (ts m).isPhase2 = true →
      PairStackOk w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) := by
    intro m hp2
    have hm1 : 1 ≤ m.val := by
      by_contra h0
      have hm0 : m = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hm0] at hp2; rw [SimClock.isPhase2_false_of_okAtLeftEnd hLcap] at hp2; cases hp2
    have hm2 : m.val < K := by
      by_contra hge
      have hmK : m = ⟨K, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hmK] at hp2; rw [SimClock.isPhase2_false_of_okAtRightEnd hRcap] at hp2; cases hp2
    exact pairStackOk_of_stackOk u₀ hok hm1 hm2
  let s := i.val / (w + 1)
  let r := i.val % (w + 1)
  have hr_lt : r < w + 1 := Nat.mod_lt _ (by omega)
  have hs_le : s ≤ K + 1 := by
    have h1 : i.val < (w + 1) * (K + 2) :=
      Nat.lt_of_lt_of_eq (lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) (mul_comm _ _)
    have h2 : s < K + 2 := Nat.div_lt_of_lt_mul h1
    omega
  have hi_dm : (w + 1) * s + r = i.val := Nat.div_add_mod i.val (w + 1)
  by_cases hrw : r = w
  · -- Bond `(wall s, seg (s + 1) offset 0)`: here `s < K + 1`!
    have hs_lt : s < K + 1 := by
      by_contra hge
      have hse : s = K + 1 := by omega
      have : i.val = (K + 2) * (w + 1) - 1 := by
        have hmul : (w + 1) * (K + 1) + w = (K + 2) * (w + 1) - 1 := by
          have : (K + 2) * (w + 1) = (w + 1) * (K + 1) + w + 1 := by ring
          omega
        rw [← hi_dm, hse, hrw, hmul]
      have := i.isLt; omega
    have hdiv1 : (i.val + 1) / (w + 1) = s + 1 := by
      have heq : i.val + 1 = (s + 1) * (w + 1) + 0 := by rw [← hi_dm, hrw]; ring
      rw [heq]; exact (sim_div_mod_site w (s + 1) 0 (by omega)).1
    have hmod1 : (i.val + 1) % (w + 1) = 0 := by
      have heq : i.val + 1 = (s + 1) * (w + 1) + 0 := by rw [← hi_dm, hrw]; ring
      rw [heq]; exact (sim_div_mod_site w (s + 1) 0 (by omega)).2
    have hL : renderSimConfig w K u₀ S ts i =
        Sum.inl (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩)) := by
      simp only [renderSimConfig, show i.val / (w + 1) = s from rfl, show i.val % (w + 1) = r from rfl,
        hrw, hs_lt, ↓reduceIte, ↓reduceDIte]
    have hR : renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
        Sum.inr (renderSimBody w K u₀ S ts (s + 1) 0) := by
      simp only [renderSimConfig, hdiv1, hmod1, show 0 ≠ w by omega, ↓reduceIte]
    rw [hL, hR]
    have hfin : (⟨s + 1 - 1, by omega⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ := Fin.ext (Nat.add_sub_cancel s 1)
    have hs_pos1 : 0 < s + 1 := Nat.succ_pos s
    have hs_sub : s + 1 - 1 < K + 1 := by simp [hs_lt]
    unfold renderSimBody
    simp only [hs_pos1, hs_sub, ↓reduceDIte, hfin]
    by_cases hb0 : 0 < (ts ⟨s, hs_lt⟩).b w
    · simp only [hb0, ↓reduceIte, Nat.add_sub_cancel]
      exact simWall_rightCell_allowed (simWallTau s) w hw _ _ _ (hval ⟨s, hs_lt⟩) (hpair_ok ⟨s, hs_lt⟩) hb0
    · have hbeq0 : (ts ⟨s, hs_lt⟩).b w = 0 := by omega
      have hlw := simWallCell_isLeftWall_of_b_zero (τ := simWallTau s) hw (padSlot u₀ S s) (padSlot u₀ S (s + 1)) hbeq0
      have htau_s : (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩)).tau =
          simWallTau s := simWallCell_tau _ _ _ _ _ (hval ⟨s, hs_lt⟩)
      simp only [hb0, ↓reduceIte]
      by_cases hs1 : s + 1 < K + 1
      · simp only [hs1, ↓reduceDIte]
        by_cases ha_w : w - 0 ≤ (ts ⟨s + 1, hs1⟩).a w
        · simp only [ha_w, ↓reduceIte]
          have ha_eq : (ts ⟨s + 1, hs1⟩).a w = w := le_antisymm ((ts ⟨s + 1, hs1⟩).a_le (hval ⟨s + 1, hs1⟩)) (by omega)
          have htau_eq : (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩)).tau =
              !(simWallTau (s + 1)) := by
            rw [htau_s]
            simp only [simWallTau]
            have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
            rcases hmod with h | h <;> simp [h, Nat.add_mod]
          exact simLeftWall_leftCell_allowed (simWallTau (s + 1)) w hw _ _ _ hlw htau_eq _ (hval ⟨s + 1, hs1⟩) ha_eq
        · simp only [ha_w, ↓reduceIte]
          have hpar := simRPar_wallTau s
          cases hwc : simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩) <;>
            rw [hwc] at hlw htau_s <;> simp [SimWall.isLeftWall] at hlw
          all_goals (simp only [SimWall.tau] at htau_s; rw [htau_s, ← hpar]; cases simWallTau s <;> rfl)
      · simp only [hs1, ↓reduceDIte]
        have hpar := simRPar_wallTau s
        cases hwc : simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩) <;>
          rw [hwc] at hlw htau_s <;> simp [SimWall.isLeftWall] at hlw
        all_goals (simp only [SimWall.tau] at htau_s; rw [htau_s, ← hpar]; cases simWallTau s <;> rfl)
  · by_cases hrw1 : r = w - 1
    · -- Bond `(seg s offset (w - 1), wall s)`: here `s < K + 1`!
      have hs_lt : s < K + 1 := by
        by_contra hge
        have hse : s = K + 1 := by omega
        have : i.val + 1 = (K + 2) * (w + 1) - 1 := by
          have hmul : (w + 1) * (K + 1) + (w - 1) + 1 = (K + 2) * (w + 1) - 1 := by
            have : (K + 2) * (w + 1) = (w + 1) * (K + 1) + w + 1 := by ring
            omega
          rw [← hi_dm, hse, hrw1, hmul]
        omega
      have hdiv1 : (i.val + 1) / (w + 1) = s := by
        have heq : i.val + 1 = s * (w + 1) + w := by
          have := mul_comm (w + 1) s; rw [← hi_dm, hrw1]; omega
        rw [heq]; exact (sim_div_mod_site w s w (by omega)).1
      have hmod1 : (i.val + 1) % (w + 1) = w := by
        have heq : i.val + 1 = s * (w + 1) + w := by
          have := mul_comm (w + 1) s; rw [← hi_dm, hrw1]; omega
        rw [heq]; exact (sim_div_mod_site w s w (by omega)).2
      have hL : renderSimConfig w K u₀ S ts i = Sum.inr (renderSimBody w K u₀ S ts s (w - 1)) := by
        simp only [renderSimConfig, show i.val / (w + 1) = s from rfl, show i.val % (w + 1) = r from rfl,
          hrw, ↓reduceIte]; rw [hrw1]
      have hR : renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
          Sum.inl (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩)) := by
        simp only [renderSimConfig, hdiv1, hmod1, hs_lt, ↓reduceIte, ↓reduceDIte]
      rw [hL, hR]
      by_cases ha1 : 1 ≤ (ts ⟨s, hs_lt⟩).a w
      · -- Wall `s` owns `(s, w - 1)` (left neighbor wall `s - 1`, if any, has `b ≤ w - 1`)!
        have hnotb : ∀ (hs0 : 0 < s) (hs1 : s - 1 < K + 1), ¬ (w - 1 < (ts ⟨s - 1, hs1⟩).b w) := by
          intro hs0 hs1
          have hov := hnoov ⟨s - 1, hs1⟩ (by dsimp; omega)
          have hfin : (⟨(⟨s - 1, hs1⟩ : Fin (K + 1)).val + 1, by dsimp; omega⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin] at hov; omega
        have hbody_eq : renderSimBody w K u₀ S ts s (w - 1) =
            simLeftCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩) (w - 1) := by
          unfold renderSimBody
          by_cases hs0 : 0 < s
          · have hs1 : s - 1 < K + 1 := by omega
            simp only [hs0, hs1, hnotb hs0 hs1, hs_lt, show w - (w - 1) ≤ (ts ⟨s, hs_lt⟩).a w by omega,
              ↓reduceDIte, ↓reduceIte]
          · simp only [hs0, hs_lt, show w - (w - 1) ≤ (ts ⟨s, hs_lt⟩).a w by omega, ↓reduceDIte, ↓reduceIte]
        rw [hbody_eq]
        exact simLeftCell_wall_allowed (simWallTau s) w hw _ _ _ (hval ⟨s, hs_lt⟩) (hpair_ok ⟨s, hs_lt⟩) ha1
      · -- Wall `s` has `a = 0`, so `ts s = .rest`!
        have ha0 : (ts ⟨s, hs_lt⟩).a w = 0 := by omega
        have hrest : ts ⟨s, hs_lt⟩ = .rest := simClock_eq_rest_of_a_zero hw ha0
        rw [hrest]; simp only [simWallCell]
        unfold renderSimBody
        by_cases hs0 : 0 < s
        · have hs1 : s - 1 < K + 1 := by omega
          simp only [hs0, hs1, ↓reduceDIte]
          by_cases hrb : w - 1 < (ts ⟨s - 1, hs1⟩).b w
          · simp only [hrb, ↓reduceIte]
            have hbw : (ts ⟨s - 1, hs1⟩).b w = w := le_antisymm ((ts ⟨s - 1, hs1⟩).b_le (hval ⟨s - 1, hs1⟩)) (by omega)
            have htau : simWallTau s = !(simWallTau (s - 1)) := by
              simp only [simWallTau]
              have hmod : (s - 1) % 2 = 0 ∨ (s - 1) % 2 = 1 := by omega
              have hs_eq : s = (s - 1) + 1 := by omega
              rw [hs_eq]; rcases hmod with h | h <;> simp [h, Nat.add_mod]
            rw [htau]
            exact simRightCell_restWall_allowed (simWallTau (s - 1)) w hw _ _ _
              (hval ⟨s - 1, hs1⟩) (by simpa [show s - 1 + 1 = s by omega] using hpair_ok ⟨s - 1, hs1⟩) hbw
          · simp only [hrb, hs_lt, hrest, SimClock.a, show ¬ (w - (w - 1) ≤ 0) by omega, ↓reduceIte, ↓reduceDIte]
            rw [← simLPar_wallTau s]; cases simWallTau s <;> rfl
        · simp only [hs0, hs_lt, hrest, SimClock.a, show ¬ (w - (w - 1) ≤ 0) by omega, ↓reduceIte, ↓reduceDIte]
          rw [← simLPar_wallTau s]; cases simWallTau s <;> rfl
    · -- Interior body-body bond `(seg s offset r, seg s offset (r + 1))` with `r + 1 < w`!
      have hr1_lt : r + 1 < w := by omega
      have hdiv1 : (i.val + 1) / (w + 1) = s := by
        have heq : i.val + 1 = s * (w + 1) + (r + 1) := by
          have := mul_comm (w + 1) s; rw [← hi_dm]; omega
        rw [heq]; exact (sim_div_mod_site w s (r + 1) (by omega)).1
      have hmod1 : (i.val + 1) % (w + 1) = r + 1 := by
        have heq : i.val + 1 = s * (w + 1) + (r + 1) := by
          have := mul_comm (w + 1) s; rw [← hi_dm]; omega
        rw [heq]; exact (sim_div_mod_site w s (r + 1) (by omega)).2
      have hL : renderSimConfig w K u₀ S ts i = Sum.inr (renderSimBody w K u₀ S ts s r) := by
        simp only [renderSimConfig, show i.val / (w + 1) = s from rfl, show i.val % (w + 1) = r from rfl,
          hrw, ↓reduceIte]
      have hR : renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ = Sum.inr (renderSimBody w K u₀ S ts s (r + 1)) := by
        simp only [renderSimConfig, hdiv1, hmod1, show r + 1 ≠ w by omega, ↓reduceIte]
      rw [hL, hR]
      -- Classify ownership of `(s, r)` and `(s, r + 1)`: R (wall `s - 1`), U, or L (wall `s`)!
      let bL : ℕ := if h : 0 < s ∧ s - 1 < K + 1 then (ts ⟨s - 1, h.2⟩).b w else 0
      let aR : ℕ := if h : s < K + 1 then (ts ⟨s, h⟩).a w else 0
      have hba : bL + aR ≤ w := by
        dsimp only [bL, aR]
        by_cases h1 : 0 < s ∧ s - 1 < K + 1 <;> by_cases h2 : s < K + 1
        · simp only [h1, h2, and_self, ↓reduceDIte]
          have hov := hnoov ⟨s - 1, h1.2⟩ (by dsimp; omega)
          have hfin : (⟨(⟨s - 1, h1.2⟩ : Fin (K + 1)).val + 1, by dsimp; omega⟩ : Fin (K + 1)) = ⟨s, h2⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hfin] at hov
        · simp only [h1, h2, and_self, ↓reduceDIte]
          have := (ts ⟨s - 1, h1.2⟩).b_le (hval ⟨s - 1, h1.2⟩); omega
        · simp only [h1, h2, ↓reduceDIte]
          have := (ts ⟨s, h2⟩).a_le (hval ⟨s, h2⟩); omega
        · simp only [h1, h2, ↓reduceDIte]; omega
      -- Helper for `renderSimBody` when `r' < bL`, `bL ≤ r' < w - aR`, or `w - aR ≤ r'`:
      have hr_R : ∀ (r' : ℕ) (h1 : 0 < s ∧ s - 1 < K + 1), r' < (ts ⟨s - 1, h1.2⟩).b w →
          renderSimBody w K u₀ S ts s r' =
            simRightCell (simWallTau (s - 1)) w (padSlot u₀ S (s - 1)) (padSlot u₀ S s) (ts ⟨s - 1, h1.2⟩) r' := by
        intro r' h1 hr'
        simp only [renderSimBody, h1.1, h1.2, hr', ↓reduceDIte, ↓reduceIte]
      have hr_L : ∀ (r' : ℕ) (h2 : s < K + 1), w - r' ≤ (ts ⟨s, h2⟩).a w → r' < w →
          renderSimBody w K u₀ S ts s r' =
            simLeftCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, h2⟩) r' := by
        intro r' h2 hr' hr'w
        unfold renderSimBody
        by_cases hs0 : 0 < s
        · have hs1 : s - 1 < K + 1 := by omega
          have hnb : ¬ (r' < (ts ⟨s - 1, hs1⟩).b w) := by
            have h1 : 0 < s ∧ s - 1 < K + 1 := ⟨hs0, hs1⟩
            simp only [bL, aR, h1, h2, and_self, ↓reduceDIte] at hba; omega
          simp only [hs0, hs1, hnb, h2, hr', ↓reduceDIte, ↓reduceIte]
        · simp only [hs0, h2, hr', ↓reduceDIte, ↓reduceIte]
      have hr_U : ∀ (r' : ℕ), ¬ (r' < bL) → ¬ (w - r' ≤ aR) →
          renderSimBody w K u₀ S ts s r' =
            .uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - r' else r')) := by
        intro r' hnb hna
        unfold renderSimBody
        by_cases hs0 : 0 < s
        · by_cases hs1 : s - 1 < K + 1
          · have h1 : 0 < s ∧ s - 1 < K + 1 := ⟨hs0, hs1⟩
            simp only [bL, h1, and_self, ↓reduceDIte] at hnb
            by_cases h2 : s < K + 1
            · simp only [aR, h2, ↓reduceDIte] at hna
              simp only [hs0, hs1, hnb, h2, hna, ↓reduceDIte, ↓reduceIte]
            · simp only [hs0, hs1, hnb, h2, ↓reduceDIte, ↓reduceIte]
          · simp only [hs0, hs1, ↓reduceDIte]
        · by_cases h2 : s < K + 1
          · simp only [aR, h2, ↓reduceDIte] at hna
            simp only [hs0, h2, hna, ↓reduceDIte, ↓reduceIte]
          · simp only [hs0, h2, ↓reduceDIte]
      by_cases h1 : r + 1 < bL
      · -- Both owned by left wall `s - 1` (`simRightCell`)!
        have hs_pos : 0 < s ∧ s - 1 < K + 1 := by
          by_contra h; simp only [bL, h, ↓reduceDIte] at h1; omega
        have h1' : r + 1 < (ts ⟨s - 1, hs_pos.2⟩).b w := by simpa [bL, hs_pos] using h1
        rw [hr_R r hs_pos (by omega), hr_R (r + 1) hs_pos h1']
        exact simRightCell_adj_allowed (simWallTau (s - 1)) w _ _ _
          (hval ⟨s - 1, hs_pos.2⟩) (by simpa [show s - 1 + 1 = s by omega] using hpair_ok ⟨s - 1, hs_pos.2⟩) r h1'
      · by_cases h0 : r < bL
        · -- `r = bL - 1` (`r < bL`, `r + 1 = bL`), so `ts (s - 1) = p1bOut r` (`hrOut`)!
          have hs_pos : 0 < s ∧ s - 1 < K + 1 := by
            by_contra h; simp only [bL, h, ↓reduceDIte] at h0; omega
          have h0' : r < (ts ⟨s - 1, hs_pos.2⟩).b w := by simpa [bL, hs_pos] using h0
          have h1' : ¬ (r + 1 < (ts ⟨s - 1, hs_pos.2⟩).b w) := by simpa [bL, hs_pos] using h1
          have hb_eq : (ts ⟨s - 1, hs_pos.2⟩).b w = r + 1 := by omega
          have hp1b : ts ⟨s - 1, hs_pos.2⟩ = .p1bOut r := by
            cases hts_m : ts ⟨s - 1, hs_pos.2⟩ <;> rw [hts_m] at hb_eq <;>
              simp [SimClock.b] at hb_eq <;> try omega
            subst hb_eq; rfl
          have hcellL : renderSimBody w K u₀ S ts s r =
              .hrOut (simSegPar s) (if simSegPar s then padSlot u₀ S s (w - 1 - r) else padSlot u₀ S s r) := by
            rw [hr_R r hs_pos h0', hp1b]
            have hpar : simRPar (simWallTau (s - 1)) = simSegPar s := by
              simpa [show s - 1 + 1 = s by omega] using simRPar_wallTau (s - 1)
            simp only [simRightCell, hpar, lt_irrefl, ↓reduceIte]
          rw [hcellL]
          by_cases ha_next : w - (r + 1) ≤ aR
          · -- `(r + 1)` owned by wall `s` (`w - (r + 1) = aR`, `ts s = p1aOut (aR - 1)`, `hlOut`)!
            have hs_lt : s < K + 1 := by
              by_contra h; simp only [aR, h, ↓reduceDIte] at ha_next; omega
            have ha_next' : w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a w := by simpa [aR, hs_lt] using ha_next
            have ha_eq : (ts ⟨s, hs_lt⟩).a w = w - (r + 1) := by
              simp only [bL, aR, hs_pos, hs_lt, and_self, ↓reduceDIte] at hba; omega
            have hp1a : ts ⟨s, hs_lt⟩ = .p1aOut (w - (r + 1) - 1) := by
              cases hts_s : ts ⟨s, hs_lt⟩ <;> rw [hts_s] at ha_eq <;>
                simp [SimClock.a] at ha_eq <;> try omega
              congr 1; omega
            have hcellR : renderSimBody w K u₀ S ts s (r + 1) =
                .hlOut (simSegPar s) (if simSegPar s then padSlot u₀ S s (w - 1 - (r + 1)) else padSlot u₀ S s (r + 1)) := by
              rw [hr_L (r + 1) hs_lt ha_next' hr1_lt, hp1a]
              simp only [simLeftCell, simLPar_wallTau, show w - 1 - (w - (r + 1) - 1) = r + 1 by omega, ↓reduceIte]
            rw [hcellR]
            cases simSegPar s <;> rfl
          · -- `(r + 1)` is `uCell` -> `(hrOut, uCell)` is allowed!
            rw [hr_U (r + 1) h1 ha_next]
            cases simSegPar s <;> rfl
        · -- `¬ (r < bL)` and `¬ (r + 1 < bL)`: neither is owned by `s - 1`!
          by_cases ha_cur : w - r ≤ aR
          · -- Both owned by wall `s` (`simLeftCell`)!
            have hs_lt : s < K + 1 := by
              by_contra h; simp only [aR, h, ↓reduceDIte] at ha_cur; omega
            have ha_cur' : w - r ≤ (ts ⟨s, hs_lt⟩).a w := by simpa [aR, hs_lt] using ha_cur
            rw [hr_L r hs_lt ha_cur' (by omega), hr_L (r + 1) hs_lt (by omega) hr1_lt]
            exact simLeftCell_adj_allowed (simWallTau s) w _ _ _ (hval ⟨s, hs_lt⟩) r hr1_lt ha_cur'
          · by_cases ha_next : w - (r + 1) ≤ aR
            · -- `r` is `uCell`, `r + 1` is `hlOut`!
              have hs_lt : s < K + 1 := by
                by_contra h; simp only [aR, h, ↓reduceDIte] at ha_next; omega
              have ha_next' : w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a w := by simpa [aR, hs_lt] using ha_next
              have ha_cur' : ¬ (w - r ≤ (ts ⟨s, hs_lt⟩).a w) := by simpa [aR, hs_lt] using ha_cur
              have ha_eq : (ts ⟨s, hs_lt⟩).a w = w - (r + 1) := by omega
              have hp1a : ts ⟨s, hs_lt⟩ = .p1aOut (w - (r + 1) - 1) := by
                cases hts_s : ts ⟨s, hs_lt⟩ <;> rw [hts_s] at ha_eq <;>
                  simp [SimClock.a] at ha_eq <;> try omega
                congr 1; omega
              rw [hr_U r h0 ha_cur, hr_L (r + 1) hs_lt ha_next' hr1_lt, hp1a]
              simp only [simLeftCell, simLPar_wallTau, show w - 1 - (w - (r + 1) - 1) = r + 1 by omega, ↓reduceIte]
              cases simSegPar s <;> rfl
            · -- Both are `uCell`!
              rw [hr_U r h0 ha_cur, hr_U (r + 1) h1 ha_next]
              cases simSegPar s <;> rfl

/-! #### Part 3D: 1-Step Symmetric Bridge Covariance (`renderSimConfig_bridge_step`) -/

private lemma simLeftCell_ne_hPair {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym)
    (c : SimClock) (r : ℕ) (p st : Bool) (a b : M.Sym) :
    simLeftCell τ w SL SR c r ≠ .hPair p st a b := by
  cases c <;> simp only [simLeftCell] <;> (try split_ifs) <;> intro h <;> cases h

private lemma simRightCell_eq_hPair {M : WallLift} {τ : Bool} {w : ℕ} {SL SR : ℕ → M.Sym}
    {c : SimClock} (hc : c.valid τ w) {r : ℕ} (_hr : r < w) {p st : Bool} {a b : M.Sym}
    (heq : simRightCell τ w SL SR c r = .hPair p st a b) :
    ∃ j : ℕ, j < w ∧
      ((c = .ioPair j ∧ τ = false ∧ r = j ∧ p = false) ∨
       (c = .oiPair j ∧ τ = true ∧ r = w - 1 - j ∧ p = true)) ∧
      st = stAtFn SL SR j ∧ a = SL j ∧ b = SR j := by
  cases c with
  | ioPair j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simRightCell] at heq
    split_ifs at heq with h1 h2
    cases heq; exact ⟨j, hjw, Or.inl ⟨rfl, rfl, h2, rfl⟩, rfl, rfl, rfl⟩
  | oiPair j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [simRightCell] at heq
    split_ifs at heq with h1 h2
    cases heq; exact ⟨j, hjw, Or.inr ⟨rfl, rfl, h2, rfl⟩, rfl, rfl, rfl⟩
  | _ =>
    simp only [simRightCell] at heq
    first | cases heq | split_ifs at heq

private lemma stAtFn_congr_isLeft {M : WallLift} {SL SR SL' SR' : ℕ → M.Sym}
    (hL : ∀ j, (SL' j).isLeft = (SL j).isLeft)
    (hR : ∀ j, (SR' j).isLeft = (SR j).isLeft) :
    ∀ k : ℕ, stAtFn SL' SR' k = stAtFn SL SR k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [stAtFn, ih, hL, hR]

/-- **Master Bridge Covariance Theorem**: applying any `simBridge` transition (in either direction)
    to `renderSimConfig w K u₀ S ts` leaves `ts` unchanged and updates `S` at the unique active
    slot `(m - 1, j)` / `(m, j)` via `M.rew`, preserving `ψ S`! -/
theorem renderSimConfig_bridge_step {M : WallLift} {w K : ℕ} (hw : 1 ≤ w) (u₀ : M.Sym)
    {ψ : (Fin K → Fin w → M.Sym) → ℂ} (hψ : IsStackGroundState M w K ψ)
    {S : Fin K → Fin w → M.Sym} {ts : Fin (K + 1) → SimClock} (hts : SimValidClocks w K ts)
    (i : Fin ((K + 2) * (w + 1) - 1)) (hi : i.val + 1 < (K + 2) * (w + 1) - 1)
    (p q : SimSym M)
    (hbr : simBridge M (renderSimConfig w K u₀ S ts i)
             (renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩) p q = true) :
    ∃ S' : Fin K → Fin w → M.Sym,
      ψ S' = ψ S ∧
      renderSimConfig w K u₀ S' ts =
        fun k => if k = i then p else if k = ⟨i.val + 1, hi⟩ then q else renderSimConfig w K u₀ S ts k := by
  rcases hts with ⟨hval, hnoov, hLcap, hRcap⟩
  -- Locate the site `idxH` (`i` or `i + 1`) holding `Sum.inr (.hPair pH false a b)` and the
  -- new pair `(a', b')` with `M.rew a b a' b' ∨ M.rew a' b' a b`!
  let i1 : Fin ((K + 2) * (w + 1) - 1) := ⟨i.val + 1, hi⟩
  have hne_i : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  have hcases :
      ∃ (idxH : Fin ((K + 2) * (w + 1) - 1)) (pH : Bool) (a b a' b' : M.Sym),
        (idxH = i ∨ idxH = i1) ∧
        renderSimConfig w K u₀ S ts idxH = Sum.inr (.hPair pH false a b) ∧
        (M.rew a b a' b' = true ∨ M.rew a' b' a b = true) ∧
        (fun k => if k = i then p else if k = i1 then q else renderSimConfig w K u₀ S ts k) =
          (fun k => if k = idxH then Sum.inr (.hPair pH false a' b') else renderSimConfig w K u₀ S ts k) := by
    generalize hz0 : renderSimConfig w K u₀ S ts i = z0 at hbr
    generalize hz1 : renderSimConfig w K u₀ S ts i1 = z1 at hbr
    unfold simBridge at hbr
    split at hbr
    · -- IO_bridge0: `(wWaitR false, hPair false false a b) → (wWaitR false, hPair false false a' b')`
      rename_i a b a' b'
      simp only [Bool.or_eq_true] at hbr
      refine ⟨i1, false, a, b, a', b', Or.inr rfl, hz1, hbr, ?_⟩
      funext k; by_cases h1 : k = i
      · subst h1; simp [hne_i, hz0]
      · simp only [h1, ↓reduceIte]
    · -- IO_bridge: `(srRE u su, hPair false false a b) → (srRE u' su', hPair false false a' b')`
      rename_i u su a b u' su' a' b'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbr
      rcases hbr with ⟨⟨rfl, rfl⟩, hrew⟩
      refine ⟨i1, false, a, b, a', b', Or.inr rfl, hz1, hrew, ?_⟩
      funext k; by_cases h1 : k = i
      · subst h1; simp [hne_i, hz0]
      · simp only [h1, ↓reduceIte]
    · -- OI_bridge0: `(hPair true false a b, rest false) → (hPair true false a' b', rest false)`
      rename_i a b a' b'
      simp only [Bool.or_eq_true] at hbr
      refine ⟨i, true, a, b, a', b', Or.inl rfl, hz0, hbr, ?_⟩
      funext k; by_cases h1 : k = i
      · simp only [h1, ↓reduceIte]
      · by_cases h2 : k = i1
        · subst h2; simp [hne_i.symm, hz1]
        · simp only [h1, h2, ↓reduceIte]
    · -- OI_bridge: `(hPair true false a b, srLO v sv) → (hPair true false a' b', srLO v' sv')`
      rename_i a b v sv a' b' v' sv'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbr
      rcases hbr with ⟨⟨rfl, rfl⟩, hrew⟩
      refine ⟨i, true, a, b, a', b', Or.inl rfl, hz0, hrew, ?_⟩
      funext k; by_cases h1 : k = i
      · simp only [h1, ↓reduceIte]
      · by_cases h2 : k = i1
        · subst h2; simp [hne_i.symm, hz1]
        · simp only [h1, h2, ↓reduceIte]
    · exact Bool.noConfusion hbr
  rcases hcases with ⟨idxH, pH, a, b, a', b', _, hH_eq, hrew_or, htarget_eq⟩
  rw [htarget_eq]
  -- Extract wall `m` and slot `j` owning `idxH`!
  let sH := idxH.val / (w + 1)
  let rH := idxH.val % (w + 1)
  have hrH_lt : rH < w + 1 := Nat.mod_lt _ (by omega)
  have hrH_ne : rH ≠ w := by
    intro heq
    simp only [renderSimConfig, show idxH.val / (w + 1) = sH from rfl,
      show idxH.val % (w + 1) = rH from rfl, heq, ↓reduceIte] at hH_eq
    split_ifs at hH_eq
  have hrH_w : rH < w := by omega
  have hbodyH : renderSimBody w K u₀ S ts sH rH = .hPair pH false a b := by
    simp only [renderSimConfig, show idxH.val / (w + 1) = sH from rfl,
      show idxH.val % (w + 1) = rH from rfl, hrH_ne, ↓reduceIte] at hH_eq
    exact Sum.inr.inj hH_eq
  -- `hPair` can ONLY come from `simRightCell` of wall `m := sH - 1` (`0 < sH`, `m < K + 1`)!
  have hsH_pos : 0 < sH ∧ sH - 1 < K + 1 := by
    by_contra hno
    unfold renderSimBody at hbodyH
    by_cases h1 : 0 < sH
    · have h2 : ¬ (sH - 1 < K + 1) := fun hc => hno ⟨h1, hc⟩
      simp [h1, h2] at hbodyH
    · simp only [h1, ↓reduceDIte] at hbodyH
      split_ifs at hbodyH
      exact simLeftCell_ne_hPair _ _ _ _ _ _ _ _ _ _ hbodyH
  let m : Fin (K + 1) := ⟨sH - 1, hsH_pos.2⟩
  have hrb_H : rH < (ts m).b w := by
    by_contra hnb
    have hnb' : ¬ (rH < (ts ⟨sH - 1, hsH_pos.2⟩).b w) := hnb
    simp only [renderSimBody, hsH_pos.1, hsH_pos.2, ↓reduceDIte, hnb', ↓reduceIte] at hbodyH
    split_ifs at hbodyH
    exact simLeftCell_ne_hPair _ _ _ _ _ _ _ _ _ _ hbodyH
  have hrightH : simRightCell (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) (ts m) rH =
      .hPair pH false a b := by
    have hrb' : rH < (ts ⟨sH - 1, hsH_pos.2⟩).b w := hrb_H
    simp only [renderSimBody, hsH_pos.1, hsH_pos.2, ↓reduceDIte, hrb', ↓reduceIte] at hbodyH
    have hsH_eq : sH - 1 + 1 = sH := by omega
    simpa [m, hsH_eq] using hbodyH
  obtain ⟨j, hjw, hpair_case, hst_false, ha_eq, hb_eq⟩ :=
    simRightCell_eq_hPair (hval m) hrH_w hrightH
  -- Since `ts m` is `ioPair j` or `oiPair j`, `1 ≤ m.val < K`, `(ts m).a = w`, `(ts m).b = w`!
  have hm_a_w : (ts m).a w = w := by rcases hpair_case with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> simp [h]
  have hm_b_w : (ts m).b w = w := by rcases hpair_case with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> simp [h]
  have hm1 : 1 ≤ m.val := by
    by_contra h0
    have hm0 : m = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hm0] at hpair_case
    rcases hpair_case with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> rw [h] at hLcap <;> exact hLcap
  have hm2 : m.val < K := by
    by_contra hge
    have hmK : m = ⟨K, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hmK] at hpair_case
    rcases hpair_case with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> rw [h] at hRcap <;> exact hRcap
  have hprev_b0 : (ts ⟨m.val - 1, by omega⟩).b w = 0 := by
    have hov := hnoov ⟨m.val - 1, by omega⟩ (by dsimp; omega)
    have hfin : (⟨(⟨m.val - 1, by omega⟩ : Fin (K + 1)).val + 1, by dsimp; omega⟩ : Fin (K + 1)) = m :=
      Fin.ext (by dsimp; omega)
    rw [hfin, hm_a_w] at hov; omega
  have hnext_a0 : (ts ⟨m.val + 1, by omega⟩).a w = 0 := by
    have hov := hnoov m (by omega)
    rw [hm_b_w] at hov; omega
  have hnext_rest : ts ⟨m.val + 1, by omega⟩ = .rest := simClock_eq_rest_of_a_zero hw hnext_a0
  -- Construct `S'` updated at bond `(m - 1, m)` slot `j`!
  let mL : Fin K := ⟨m.val - 1, by omega⟩
  have hmL_hi : mL.val + 1 < K := by dsimp [mL]; omega
  let mR : Fin K := ⟨mL.val + 1, hmL_hi⟩
  have hmR_eq : mR = ⟨m.val, hm2⟩ := Fin.ext (by dsimp [mR, mL]; omega)
  let jF : Fin w := ⟨j, hjw⟩
  let S' : Fin K → Fin w → M.Sym := fun k t =>
    if k = mL ∧ t = jF then a'
    else if k = mR ∧ t = jF then b'
    else S k t
  have ha_S : a = S mL jF := by
    rw [ha_eq]; simp [padSlot, hm1, show m.val < K + 1 by omega, hjw, mL, jF]
  have hb_S : b = S mR jF := by
    rw [hb_eq, hmR_eq]
    have h1 : 1 ≤ m.val + 1 ∧ m.val + 1 < K + 1 := by omega
    simp [padSlot, h1, hjw, jF]
  -- `stAt (S mL) (S mR) j = false` so `ψ S' = ψ S`!
  have hpre : ∀ j' : Fin w, j'.val < jF.val → (S mL j').isLeft = false ∧ (S mR j').isLeft = false := by
    have hst' : stAt (S mL) (S mR) j = false := by
      have hSL : padSlot u₀ S m.val = fun t => if ht : t < w then S mL ⟨t, ht⟩ else u₀ := by
        funext t; simp [padSlot, hm1, show m.val < K + 1 by omega, mL]
      have hSR : padSlot u₀ S (m.val + 1) = fun t => if ht : t < w then S mR ⟨t, ht⟩ else u₀ := by
        funext t
        have h1 : 1 ≤ m.val + 1 ∧ m.val + 1 < K + 1 := by omega
        simp [padSlot, h1, hmR_eq]
      rw [hSL, hSR, stAtFn_eq_stAt u₀ (S mL) (S mR) j (by omega)] at hst_false
      exact hst_false.symm
    exact (stAt_eq_false_iff (S mL) (S mR) j).mp hst'
  have hψ_eq : ψ S' = ψ S := by
    rcases hrew_or with hfw | hbw
    · rw [ha_S, hb_S] at hfw
      exact (hψ.2.2.2 S mL hmL_hi jF hpre a' b' hfw).symm
    · rw [ha_S, hb_S] at hbw
      exact (hψ.rew_symm S mL hmL_hi jF hpre a' b' hbw).symm
  -- Wall-mask preservation of `M.rew` implies `stAtFn` is IDENTICAL on `S'` and `S` everywhere!
  have hpres_ab : a'.isLeft = a.isLeft ∧ b'.isLeft = b.isLeft := by
    rcases hrew_or with hfw | hbw
    · have hp := M.hWallPres _ _ _ _ hfw; exact ⟨hp.1.symm, hp.2.symm⟩
    · exact M.hWallPres _ _ _ _ hbw
  have hpad_isLeft : ∀ s t, (padSlot u₀ S' s t).isLeft = (padSlot u₀ S s t).isLeft := by
    intro s t
    simp only [padSlot]
    split_ifs with h1 h2
    · simp only [S']
      split_ifs with c1 c2
      · rw [c1.1, c1.2, ← ha_S]; exact hpres_ab.1
      · rw [c2.1, c2.2, ← hb_S]; exact hpres_ab.2
      · rfl
    · rfl
    · rfl
  have hst_eq : ∀ s k, stAtFn (padSlot u₀ S' s) (padSlot u₀ S' (s + 1)) k =
      stAtFn (padSlot u₀ S s) (padSlot u₀ S (s + 1)) k := fun s k =>
    stAtFn_congr_isLeft (hpad_isLeft s) (hpad_isLeft (s + 1)) k
  have hpad_other : ∀ s t, ¬ (s = m.val ∧ t = j) → ¬ (s = m.val + 1 ∧ t = j) →
      padSlot u₀ S' s t = padSlot u₀ S s t := by
    intro s t hne1 hne2
    simp only [padSlot]
    split_ifs with h1 h2
    · simp only [S']
      split_ifs with c1 c2
      · exfalso; apply hne1; constructor
        · have := congr_arg Fin.val c1.1; dsimp [mL] at this; omega
        · have := congr_arg Fin.val c1.2; dsimp [jF] at this; omega
      · exfalso; apply hne2; constructor
        · have := congr_arg Fin.val c2.1; dsimp [mR, mL] at this; omega
        · have := congr_arg Fin.val c2.2; dsimp [jF] at this; omega
      · rfl
    · rfl
    · rfl
  have hpad_L_j : padSlot u₀ S' m.val j = a' := by
    simp only [padSlot, hm1, show m.val < K + 1 by omega, and_self, hjw, ↓reduceDIte, S',
      show (⟨m.val - 1, by omega⟩ : Fin K) = mL from rfl, show (⟨j, hjw⟩ : Fin w) = jF from rfl, ↓reduceIte]
  have hpad_R_j : padSlot u₀ S' (m.val + 1) j = b' := by
    have h1 : 1 ≤ m.val + 1 ∧ m.val + 1 < K + 1 := by omega
    have hne : mR ≠ mL := by intro e; have := congr_arg Fin.val e; dsimp [mR, mL] at this; omega
    simp only [padSlot, h1, and_self, hjw, ↓reduceDIte, S', show m.val + 1 - 1 = m.val by omega,
      ← hmR_eq, show (⟨j, hjw⟩ : Fin w) = jF from rfl, hne, false_and, and_self, ↓reduceIte]
  -- Now check `renderSimConfig w K u₀ S' ts k` site-by-site!
  refine ⟨S', hψ_eq, ?_⟩
  funext k
  let sk := k.val / (w + 1)
  let rk := k.val % (w + 1)
  have hrk_lt : rk < w + 1 := Nat.mod_lt _ (by omega)
  by_cases hkH : k = idxH
  · rw [hkH]
    have hsH_m : sH = m.val + 1 := by dsimp [m]; omega
    have hrb' : rH < (ts ⟨sH - 1, hsH_pos.2⟩).b w := hrb_H
    simp only [↓reduceIte, renderSimConfig, show idxH.val / (w + 1) = sH from rfl,
      show idxH.val % (w + 1) = rH from rfl, hrH_ne, renderSimBody,
      hsH_pos.1, hsH_pos.2, ↓reduceDIte, hrb']
    congr 1
    change simRightCell (simWallTau m.val) w (padSlot u₀ S' m.val) (padSlot u₀ S' sH) (ts m) rH = _
    rw [hsH_m]
    rcases hpair_case with ⟨hio, htau, hrj, rfl⟩ | ⟨hoi, htau, hrj, rfl⟩
    · rw [hio]; simp only [simRightCell, hrj, lt_irrefl, ↓reduceIte, hst_eq, ← hst_false, hpad_L_j, hpad_R_j]
    · rw [hoi]; simp only [simRightCell, hrj, lt_irrefl, ↓reduceIte, hst_eq, ← hst_false, hpad_L_j, hpad_R_j]
  · simp only [hkH, ↓reduceIte]
    -- `k ≠ idxH`: check walls, segment `m`, segment `m + 1`, and all other segments!
    by_cases hrkw : rk = w
    · simp only [renderSimConfig, show k.val / (w + 1) = sk from rfl,
        show k.val % (w + 1) = rk from rfl, hrkw, ↓reduceIte]
      split_ifs with hsk
      · congr 1
        -- `simWallCell` at wall `sk`: ONLY `wToR` / `wToL` uses `SL j`, which NEVER happens at `m`
        -- (since `ts m` is `ioPair` / `oiPair`), nor at `m + 1` (since `ts (m+1) = .rest`)!
        by_cases hsk_m : sk = m.val
        · have hfin : (⟨sk, hsk⟩ : Fin (K + 1)) = m := Fin.ext hsk_m
          rw [hfin]
          rcases hpair_case with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> simp [h, simWallCell]
        · by_cases hsk_m1 : sk = m.val + 1
          · have hfin : (⟨sk, hsk⟩ : Fin (K + 1)) = ⟨m.val + 1, by omega⟩ := Fin.ext hsk_m1
            rw [hfin, hnext_rest]; rfl
          · -- Wall `sk` has `sk ≠ m` and `sk ≠ m + 1`: `padSlot u₀ S' sk = padSlot u₀ S sk` AND `stAtFn` equal!
            have hSL_eq : padSlot u₀ S' sk = padSlot u₀ S sk := by
              funext t; exact hpad_other sk t (fun h => hsk_m h.1) (fun h => hsk_m1 h.1)
            have hst_sk : ∀ k0, stAtFn (padSlot u₀ S sk) (padSlot u₀ S' (sk + 1)) k0 =
                stAtFn (padSlot u₀ S sk) (padSlot u₀ S (sk + 1)) k0 := fun k0 =>
              stAtFn_congr_isLeft (fun _ => rfl) (hpad_isLeft (sk + 1)) k0
            rw [hSL_eq]
            cases ts ⟨sk, hsk⟩ <;> simp only [simWallCell, hst_sk]
      · rfl
    · have hrk_w : rk < w := by omega
      simp only [renderSimConfig, show k.val / (w + 1) = sk from rfl,
        show k.val % (w + 1) = rk from rfl, hrkw, ↓reduceIte]
      congr 1
      by_cases hsk_m : sk = m.val
      · -- Segment `m`: completely owned by wall `m` (`simLeftCell`, where slot `j` is `slWait`!)
        have hs0 : 0 < sk := by omega
        have hs1 : sk - 1 < K + 1 := by omega
        have hsk_lt : sk < K + 1 := by omega
        have hfin_prev : (⟨sk - 1, hs1⟩ : Fin (K + 1)) = ⟨m.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hfin_m : (⟨sk, hsk_lt⟩ : Fin (K + 1)) = m := Fin.ext hsk_m
        simp only [renderSimBody, hs0, hs1, hfin_prev, hprev_b0, Nat.not_lt_zero,
          hsk_lt, hfin_m, hm_a_w, show w - rk ≤ w by omega, ↓reduceDIte, ↓reduceIte]
        rw [hsk_m]
        rcases hpair_case with ⟨hio, _, _, _⟩ | ⟨hoi, _, _, _⟩
        · rw [hio]; simp only [simLeftCell]
          split_ifs with c1 c2
          · congr 1; exact hpad_other m.val (w - 1 - rk) (by omega) (by omega)
          · rfl
          · congr 1; exact hpad_other m.val (w - 1 - rk) (by omega) (by omega)
        · rw [hoi]; simp only [simLeftCell]
          split_ifs with c1 c2
          · congr 1; exact hpad_other m.val rk (by omega) (by omega)
          · rfl
          · congr 1; exact hpad_other m.val rk (by omega) (by omega)
      · by_cases hsk_m1 : sk = m.val + 1
        · -- Segment `m + 1`: completely owned by wall `m` (`simRightCell`), and `rk ≠ rH` since `k ≠ idxH`!
          have hs0 : 0 < sk := by omega
          have hs1 : sk - 1 < K + 1 := by omega
          have hfin_m : (⟨sk - 1, hs1⟩ : Fin (K + 1)) = m := Fin.ext (by dsimp; omega)
          have hrk_ne_H : rk ≠ rH := by
            intro heq
            apply hkH; apply Fin.ext
            have h1 := Nat.div_add_mod k.val (w + 1)
            have h2 := Nat.div_add_mod idxH.val (w + 1)
            have hsH_eq : sH = m.val + 1 := by dsimp [m]; omega
            change (w + 1) * sk + rk = k.val at h1
            change (w + 1) * sH + rH = idxH.val at h2
            rw [hsk_m1, ← hsH_eq, heq] at h1
            omega
          unfold renderSimBody
          simp only [hs0, hs1, ↓reduceDIte, hfin_m, hm_b_w, hrk_w, ↓reduceIte]
          rw [show sk - 1 = m.val by omega, hsk_m1]
          rcases hpair_case with ⟨hio, _, hrj, _⟩ | ⟨hoi, _, hrj, _⟩
          · rw [hio]; simp only [simRightCell]
            split_ifs with c1 c2
            · rw [hst_eq]; congr 1; exact hpad_other (m.val + 1) rk (by omega) (by omega)
            · omega
            · congr 1; exact hpad_other (m.val + 1) rk (by omega) (by omega)
          · rw [hoi]; simp only [simRightCell]
            split_ifs with c1 c2
            · congr 1; exact hpad_other (m.val + 1) (w - 1 - rk) (by omega) (by omega)
            · omega
            · rw [hst_eq]; congr 1; exact hpad_other (m.val + 1) (w - 1 - rk) (by omega) (by omega)
        · -- Any other segment `sk ∉ {m, m + 1}`: `padSlot u₀ S' sk = padSlot u₀ S sk` AND wall `sk - 1` (if `= m + 1`, is `.rest`!) doesn't touch `m` or `m + 1`!
          have hpad_sk : padSlot u₀ S' sk = padSlot u₀ S sk := by
            funext t; exact hpad_other sk t (fun h => hsk_m h.1) (fun h => hsk_m1 h.1)
          have hright_eq : ∀ (hs0 : 0 < sk) (hs1 : sk - 1 < K + 1), rk < (ts ⟨sk - 1, hs1⟩).b w →
              simRightCell (simWallTau (sk - 1)) w (padSlot u₀ S' (sk - 1)) (padSlot u₀ S' sk) (ts ⟨sk - 1, hs1⟩) rk =
              simRightCell (simWallTau (sk - 1)) w (padSlot u₀ S (sk - 1)) (padSlot u₀ S sk) (ts ⟨sk - 1, hs1⟩) rk := by
            intro hs0 hs1 hrb
            have hne_m : sk - 1 ≠ m.val := by omega
            have hne_m1 : sk - 1 ≠ m.val + 1 := by
              intro heq
              have hfin : (⟨sk - 1, hs1⟩ : Fin (K + 1)) = ⟨m.val + 1, by omega⟩ := Fin.ext heq
              rw [hfin, hnext_rest] at hrb; simp at hrb
            have hpad_prev : padSlot u₀ S' (sk - 1) = padSlot u₀ S (sk - 1) := by
              funext t; exact hpad_other (sk - 1) t (fun h => hne_m h.1) (fun h => hne_m1 h.1)
            rw [hpad_prev, hpad_sk]
          have hleft_eq : ∀ (hsk : sk < K + 1), w - rk ≤ (ts ⟨sk, hsk⟩).a w →
              simLeftCell (simWallTau sk) w (padSlot u₀ S' sk) (padSlot u₀ S' (sk + 1)) (ts ⟨sk, hsk⟩) rk =
              simLeftCell (simWallTau sk) w (padSlot u₀ S sk) (padSlot u₀ S (sk + 1)) (ts ⟨sk, hsk⟩) rk := by
            intro hsk hla
            rw [hpad_sk]
            have hst_sk : ∀ k0, stAtFn (padSlot u₀ S sk) (padSlot u₀ S' (sk + 1)) k0 =
                stAtFn (padSlot u₀ S sk) (padSlot u₀ S (sk + 1)) k0 := fun k0 =>
              stAtFn_congr_isLeft (fun _ => rfl) (hpad_isLeft (sk + 1)) k0
            cases ts ⟨sk, hsk⟩ <;> simp only [simLeftCell, hst_sk]
          unfold renderSimBody
          by_cases hc1 : 0 < sk
          · simp only [hc1, ↓reduceDIte]
            by_cases hc2 : sk - 1 < K + 1
            · simp only [hc2, ↓reduceDIte]
              by_cases hc3 : rk < (ts ⟨sk - 1, hc2⟩).b w
              · simp only [hc3, ↓reduceIte]; exact hright_eq hc1 hc2 hc3
              · simp only [hc3, ↓reduceIte]
                by_cases hc4 : sk < K + 1
                · simp only [hc4, ↓reduceDIte]
                  by_cases hc5 : w - rk ≤ (ts ⟨sk, hc4⟩).a w
                  · simp only [hc5, ↓reduceIte]; exact hleft_eq hc4 hc5
                  · simp only [hc5, ↓reduceIte, hpad_sk]
                · simp only [hc4, ↓reduceDIte, hpad_sk]
            · simp only [hc2, ↓reduceDIte, hpad_sk]
          · simp only [hc1, ↓reduceDIte]
            by_cases hc4 : sk < K + 1
            · simp only [hc4, ↓reduceDIte]
              by_cases hc5 : w - rk ≤ (ts ⟨sk, hc4⟩).a w
              · simp only [hc5, ↓reduceIte]; exact hleft_eq hc4 hc5
              · simp only [hc5, ↓reduceIte, hpad_sk]
            · simp only [hc4, ↓reduceDIte, hpad_sk]


/-! #### Part 3E: Exact Inverse `simDetBwd`, Framed Window Steps & Deterministic Bond Dispatch -/

/-- Sector-factored exact backward inverse `(Wall, Body) → (Wall, Body)`. -/
def simDetBwdWB (M : WallLift) : SimWall M → SimBody M → Option (SimWall M × SimBody M)
  | w, .hlRet pL u =>
    if w.isLeftWall && pL == simRPar w.tau then some (w, .hlOut pL u) else none
  | .wR τ, .hrOut pR u =>
    if pR == simRPar τ then some (.wRGo τ, .uCell pR u) else none
  | .wGo0 τ, .lrL pR u =>
    if pR == simRPar τ then some (.wR τ, .hrRet pR u) else none
  | .wWaitR false, .hPair false false a b =>
    if M.allowed a b then some (.wToR false false a, .lrL false b) else none
  | .wWaitR false, .hToRRE st u false o a =>
    some (.wToR false st a, .srLE u false o)
  | .wToL false stn a, .srLE b false true =>
    if M.allowed a b && (stn == (a.isLeft || b.isLeft)) then some (.wWaitR false, .hPair false false a b) else none
  | .wToL false st a, .srLE u false false =>
    some (.wWaitR false, .hRetLRE st u false a)
  | w, .hEndLO u true =>
    if w.isLeftWall && w.tau == true then some (w, .hPickLO true u true) else none
  | .wEndWaitL, .hChkRE u false o =>
    some (.wEndR false, .srLE u false o)
  | w, .hAtLE false u =>
    if w.isLeftWall && w.tau == false then some (w, .hPickL0E u) else none
  | .wWaitR true, .hToRRO st u a =>
    some (.wToR true st a, .lrL true u)
  | .wToL true true a, .srLO b st =>
    if (st || M.allowed a b) && (st || a.isLeft || b.isLeft) then some (.wWaitR true, .hPair true st a b) else none
  | .wToL true st a, .lrL true u =>
    some (.wWaitR true, .hRetLRO st u a)
  | _, _ => none

/-- Sector-factored exact backward inverse `(Body, Wall) → (Body, Wall)`. -/
def simDetBwdBW (M : WallLift) : SimBody M → SimWall M → Option (SimBody M × SimWall M)
  | .hlOut pL u, .wL τ =>
    if pL == simLPar τ then some (.uCell pL u, .rest τ) else none
  | .llR pL u, .wRGo τ =>
    if pL == simLPar τ then some (.hlRet pL u, .wL τ) else none
  | .hrRet pR u, .rest τo =>
    if pR == simLPar τo then some (.hrOut pR u, .rest τo) else none
  | .slWait true, .wToR false false a =>
    some (.llR true a, .wGo0 false)
  | .hPickLO st u o, .wWaitL false =>
    some (.slRO u o, .wGo false st)
  | .slRO u false, .wToR false st a =>
    some (.hToRLO st u a, .wWaitL false)
  | .slRO a true, .wGo false st =>
    some (.slWait true, .wToL false st a)
  | .hRetLLO st u a, .wWaitL false =>
    some (.slRO u false, .wToL false st a)
  | .slRO u false, .wGo false st =>
    some (.hDoneLO st u, .wWaitL false)
  | .slRO u o, .wEndR false =>
    some (.hEndLO u o, .wWaitL false)
  | .hPickL0E u, .wWaitL true =>
    some (.llR false u, .wGo0 true)
  | .hPickLE st u, .wWaitL true =>
    some (.llR false u, .wGo true st)
  | .slWait false, .wToR true st u =>
    some (.hAtLE st u, .wWaitL true)
  | .llR false u, .wToR true st a =>
    some (.hToRLE st u a, .wWaitL true)
  | .hPair true false a u, .rest false =>
    if M.allowed a u then some (.hToRRO false u a, .rest false) else none
  | .slRE a, .wGo true true =>
    some (.slWait false, .wToL true true a)
  | .hRetLLE st u a, .wWaitL true =>
    some (.llR false u, .wToL true st a)
  | .llR false u, .wGo true st =>
    some (.hDoneLE st u, .wWaitL true)
  | .slRE u, .wEndR true =>
    some (.slRE u, .wGo true true)
  | _, _ => none

/-- Sector-factored exact backward inverse `(Body, Body) → (Body, Body)`. -/
def simDetBwdBB (M : WallLift) : SimBody M → SimBody M → Option (SimBody M × SimBody M)
  | .hlOut pL v, .llL pL' u =>
    if pL == pL' then some (.uCell pL v, .hlOut pL u) else none
  | .llR pL u, .hlRet pL' v =>
    if pL == pL' then some (.hlRet pL u, .llL pL v) else none
  | .lrR pR u, .hrOut pR' v =>
    if pR == pR' then some (.hrOut pR u, .uCell pR v) else none
  | .hrRet pR v, .lrL pR' u =>
    if pR == pR' then some (.lrR pR v, .hrRet pR u) else none
  | .hPickLO st v ov, .slLO u =>
    some (.slRO v ov, .hPickLO st u false)
  | .slWait true, .hToRLO st u v =>
    some (.llR true v, .hPickLO st u true)
  | .slRO u false, .hToRLO st v a =>
    some (.hToRLO st u a, .slLO v)
  | .srRE u su, .hToRRE st v sv ov a =>
    some (.hToRRE st u su false a, .srLE v sv ov)
  | .srRE u su, .hPair false st a b =>
    if st || M.allowed a b then some (.hToRRE st u su true a, .lrL false b) else none
  | .hRetLRE stn u su a, .srLE b st true =>
    if (st || M.allowed a b) && (stn == (st || a.isLeft || b.isLeft)) then
      some (.srRE u su, .hPair false st a b)
    else none
  | .hRetLRE st v sv a, .srLE u su false =>
    some (.srRE v sv, .hRetLRE st u su a)
  | .hRetLLO st v a, .slLO u =>
    some (.slRO v false, .hRetLLO st u a)
  | .slRO a true, .hDoneLO st u =>
    some (.slWait true, .hRetLLO st u a)
  | .slRO u false, .hDoneLO st v =>
    some (.hDoneLO st u, .slLO v)
  | .slRO u o, .hEndLO v false =>
    some (.hEndLO u o, .slLO v)
  | .srRE u su, .hChkRE v sv ov =>
    some (.hChkRE u su false, .srLE v sv ov)
  | .hPickL0E v, .llL false u =>
    some (.llR false v, .hPickL0E u)
  | .hPickLE st v, .llL false u =>
    some (.llR false v, .hPickLE st u)
  | .slRE v, .hAtLE st u =>
    some (.slRE v, .hPickLE st u)
  | .slWait false, .hToRLE st v u =>
    some (.hAtLE st u, .llL false v)
  | .llR false u, .hToRLE st v a =>
    some (.hToRLE st u a, .llL false v)
  | .lrR true u, .hToRRO st v a =>
    some (.hToRRO st u a, .lrL true v)
  | .hPair true st a u, .srLO v sv =>
    if st || M.allowed a u then some (.hToRRO st u a, .srLO v sv) else none
  | .hRetLRO stn u a, .srLO b st =>
    if (st || M.allowed a b) && (stn == (st || a.isLeft || b.isLeft)) then
      some (.lrR true u, .hPair true st a b)
    else none
  | .hRetLRO st v a, .lrL true u =>
    some (.lrR true v, .hRetLRO st u a)
  | .hRetLLE st v a, .llL false u =>
    some (.llR false v, .hRetLLE st u a)
  | .slRE a, .hDoneLE st u =>
    some (.slWait false, .hRetLLE st u a)
  | .llR false u, .hDoneLE st v =>
    some (.hDoneLE st u, .llL false v)
  | _, _ => none

/-- Exact single-valued backward inverse of `simDetFwd M` (verified `0` RHS overlaps!). -/
def simDetBwd (M : WallLift) : SimSym M × SimSym M → Option (SimSym M × SimSym M)
  | (Sum.inl _, Sum.inl _) => none
  | (Sum.inl w, Sum.inr b) => (simDetBwdWB M w b).map fun p => (Sum.inl p.1, Sum.inr p.2)
  | (Sum.inr b, Sum.inl w) => (simDetBwdBW M b w).map fun p => (Sum.inr p.1, Sum.inl p.2)
  | (Sum.inr b1, Sum.inr b2) => (simDetBwdBB M b1 b2).map fun p => (Sum.inr p.1, Sum.inr p.2)

private lemma simDetBwdWB_simDetFwdWB (M : WallLift) {w w' : SimWall M} {b b' : SimBody M}
    (h : simDetFwdWB M w b = some (w', b')) : simDetBwdWB M w' b' = some (w, b) := by
  unfold simDetFwdWB at h
  split at h <;> try split_ifs at h
  all_goals cases h
  all_goals simp_all [simDetBwdWB]

private lemma simDetBwdBW_simDetFwdBW (M : WallLift) {b b' : SimBody M} {w w' : SimWall M}
    (h : simDetFwdBW M b w = some (b', w')) : simDetBwdBW M b' w' = some (b, w) := by
  unfold simDetFwdBW at h
  split at h <;> try split_ifs at h
  all_goals cases h
  all_goals simp_all [simDetBwdBW]

private lemma simDetBwdBB_simDetFwdBB (M : WallLift) {b1 b2 b1' b2' : SimBody M}
    (h : simDetFwdBB M b1 b2 = some (b1', b2')) : simDetBwdBB M b1' b2' = some (b1, b2) := by
  unfold simDetFwdBB at h
  split at h <;> try split_ifs at h
  all_goals cases h
  all_goals simp_all [simDetBwdBB]

private lemma simDetFwdWB_simDetBwdWB (M : WallLift) {w w' : SimWall M} {b b' : SimBody M}
    (h : simDetBwdWB M w' b' = some (w, b)) : simDetFwdWB M w b = some (w', b') := by
  unfold simDetBwdWB at h
  split at h <;> try split_ifs at h
  all_goals cases h
  all_goals simp_all [simDetFwdWB]

private lemma simDetFwdBW_simDetBwdBW (M : WallLift) {b b' : SimBody M} {w w' : SimWall M}
    (h : simDetBwdBW M b' w' = some (b, w)) : simDetFwdBW M b w = some (b', w') := by
  unfold simDetBwdBW at h
  split at h <;> try split_ifs at h
  all_goals cases h
  all_goals simp_all [simDetFwdBW]

private lemma simDetFwdBB_simDetBwdBB (M : WallLift) {b1 b2 b1' b2' : SimBody M}
    (h : simDetBwdBB M b1' b2' = some (b1, b2)) : simDetFwdBB M b1 b2 = some (b1', b2') := by
  unfold simDetBwdBB at h
  split at h <;> try split_ifs at h
  all_goals cases h
  all_goals simp_all [simDetFwdBB]

lemma simDetBwd_simDetFwd (M : WallLift) {p r : SimSym M × SimSym M}
    (h : simDetFwd M p = some r) : simDetBwd M r = some p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp only [simDetFwd, Option.map_eq_some_iff] at h
  · cases h
  · rcases h with ⟨⟨w', b'⟩, hf, rfl⟩; simp [simDetBwd, simDetBwdWB_simDetFwdWB M hf]
  · rcases h with ⟨⟨b', w'⟩, hf, rfl⟩; simp [simDetBwd, simDetBwdBW_simDetFwdBW M hf]
  · rcases h with ⟨⟨b1', b2'⟩, hf, rfl⟩; simp [simDetBwd, simDetBwdBB_simDetFwdBB M hf]

lemma simDetFwd_simDetBwd (M : WallLift) {r p : SimSym M × SimSym M}
    (h : simDetBwd M r = some p) : simDetFwd M p = some r := by
  rcases r with ⟨a, b⟩
  cases a <;> cases b <;> simp only [simDetBwd, Option.map_eq_some_iff] at h
  · cases h
  · rcases h with ⟨⟨w, b⟩, hb, rfl⟩; simp [simDetFwd, simDetFwdWB_simDetBwdWB M hb]
  · rcases h with ⟨⟨b, w⟩, hb, rfl⟩; simp [simDetFwd, simDetFwdBW_simDetBwdBW M hb]
  · rcases h with ⟨⟨b1, b2⟩, hb, rfl⟩; simp [simDetFwd, simDetFwdBB_simDetBwdBB M hb]

lemma simDetFwd_iff_simDetBwd (M : WallLift) (p r : SimSym M × SimSym M) :
    simDetFwd M p = some r ↔ simDetBwd M r = some p :=
  ⟨simDetBwd_simDetFwd M, simDetFwd_simDetBwd M⟩

lemma simDetFwd_injective (M : WallLift) {p₁ p₂ r : SimSym M × SimSym M}
    (h1 : simDetFwd M p₁ = some r) (h2 : simDetFwd M p₂ = some r) : p₁ = p₂ := by
  have hb1 := simDetBwd_simDetFwd M h1
  have hb2 := simDetBwd_simDetFwd M h2
  rw [hb1] at hb2
  exact Option.some.inj hb2

/-- Unique active forward bond index in the framed `[0 .. 2 * w + 2]` single-wall window
    (site `0` = outer left wall, `1 .. w` = left seg, `w + 1` = wall, `w + 2 .. 2 * w + 1` = right seg,
    `2 * w + 2` = outer right wall). -/
@[simp] def SimClock.fwdBond (w : ℕ) : SimClock → ℕ
  | .rest => w
  | .p1aOut d => w - 1 - d
  | .p1aRet d => 1 + d
  | .p1aDone => w + 1
  | .p1bOut d => w + 2 + d
  | .p1bRet d => 2 * w - d
  | .p1bDone => w
  -- IO
  | .ioGo _ => w
  | .ioPickL j pos => w - j + pos
  | .ioToRL j pos => w - j + pos + 1
  | .ioWToR _ => w + 1
  | .ioToRR _ pos => w + 2 + pos
  | .ioPair j => w + 1 + j
  | .ioRetLR _ pos => w + 1 + pos
  | .ioWToL _ => w
  | .ioRetLL j pos => w - j + pos
  | .ioDoneL j pos => w - j + pos + 1
  | .ioEndGo => w
  | .ioEndPick pos => pos
  | .ioEndL pos => pos + 1
  | .ioEndW => w + 1
  | .ioChkR pos => w + 2 + pos
  -- OI
  | .oiGo _ => w
  | .oiPickL j pos => j + pos
  | .oiAtL j => j + 1
  | .oiToRL j pos => j + 2 + pos
  | .oiWToR _ => w + 1
  | .oiToRR _ pos => w + 2 + pos
  | .oiPair j => 2 * w - j
  | .oiRetLR _ pos => w + 1 + pos
  | .oiWToL _ => w
  | .oiRetLL j pos => j + 1 + pos
  | .oiDoneL j pos => j + 2 + pos
  | .oiEndGo => w
  | .oiEndW => 0

/-- Exact deterministic predecessor clock (inverse of `SimClock.nextStep`). -/
def SimClock.prevStep (w : ℕ) : SimClock → Option SimClock
  | .rest => none
  | .p1aOut d => if d = 0 then some .rest else some (.p1aOut (d - 1))
  | .p1aRet d => if d = 0 then some (.p1aOut (w - 1)) else some (.p1aRet (d - 1))
  | .p1aDone => some (.p1aRet (w - 1))
  | .p1bOut d => if d = 0 then some .p1aDone else some (.p1bOut (d - 1))
  | .p1bRet d => if d = 0 then some (.p1bOut (w - 1)) else some (.p1bRet (d - 1))
  | .p1bDone => some (.p1bRet (w - 1))
  -- IO
  | .ioGo j => if j = 1 then some (.ioWToL 0) else some (.ioDoneL (j - 1) (j - 2))
  | .ioPickL j pos => if pos + 1 = j then some (.ioGo j) else some (.ioPickL j (pos + 1))
  | .ioToRL j pos => if pos = 0 then some (.ioPickL j 0) else some (.ioToRL j (pos - 1))
  | .ioWToR j => if j = 0 then some .p1bDone else some (.ioToRL j (j - 1))
  | .ioToRR j pos => if pos = 0 then some (.ioWToR j) else some (.ioToRR j (pos - 1))
  | .ioPair j => if j = 0 then some (.ioWToR 0) else some (.ioToRR j (j - 1))
  | .ioRetLR j pos => if pos + 1 = j then some (.ioPair j) else some (.ioRetLR j (pos + 1))
  | .ioWToL j => if j = 0 then some (.ioPair 0) else some (.ioRetLR j 0)
  | .ioRetLL j pos => if pos + 1 = j then some (.ioWToL j) else some (.ioRetLL j (pos + 1))
  | .ioDoneL j pos => if pos = 0 then some (.ioRetLL j 0) else some (.ioDoneL j (pos - 1))
  | .ioEndGo => if w = 1 then some (.ioWToL 0) else some (.ioDoneL (w - 1) (w - 2))
  | .ioEndPick pos => if pos + 1 = w then some .ioEndGo else some (.ioEndPick (pos + 1))
  | .ioEndL pos => if pos = 0 then some (.ioEndPick 0) else some (.ioEndL (pos - 1))
  | .ioEndW => some (.ioEndL (w - 1))
  | .ioChkR pos => if pos = 0 then some .ioEndW else some (.ioChkR (pos - 1))
  -- OI
  | .oiGo j => some (.oiDoneL (j - 1) (w - 1 - j))
  | .oiPickL j pos =>
    if pos + 1 = w - j then (if j = 0 then some .p1bDone else some (.oiGo j))
    else some (.oiPickL j (pos + 1))
  | .oiAtL j => some (.oiPickL j 0)
  | .oiToRL j pos => if pos = 0 then some (.oiAtL j) else some (.oiToRL j (pos - 1))
  | .oiWToR j => if j + 1 = w then some (.oiAtL j) else some (.oiToRL j (w - 2 - j))
  | .oiToRR j pos => if pos = 0 then some (.oiWToR j) else some (.oiToRR j (pos - 1))
  | .oiPair j => some (.oiToRR j (w - 1 - j))
  | .oiRetLR j pos => if pos + 1 = w - 1 - j then some (.oiPair j) else some (.oiRetLR j (pos + 1))
  | .oiWToL j => if j + 1 = w then some (.oiPair j) else some (.oiRetLR j 0)
  | .oiRetLL j pos => if pos + 1 = w - 1 - j then some (.oiWToL j) else some (.oiRetLL j (pos + 1))
  | .oiDoneL j pos => if pos = 0 then some (.oiRetLL j 0) else some (.oiDoneL j (pos - 1))
  | .oiEndGo => some (.oiWToL (w - 1))
  | .oiEndW => some .oiEndGo

lemma simClock_nextStep_valid {τ : Bool} {w : ℕ} (hw : 1 ≤ w) {c c' : SimClock}
    (hc : c.valid τ w) (hn : c.nextStep τ w = some c') : c'.valid τ w := by
  cases c with
  | rest => simp [SimClock.nextStep] at hn; subst hn; simpa [SimClock.valid]
  | p1aOut d | p1aRet d | p1bOut d | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep] at hn
    split_ifs at hn <;> cases hn <;> simp [SimClock.valid] <;> omega
  | p1aDone => simp [SimClock.nextStep] at hn; subst hn; simpa [SimClock.valid]
  | p1bDone =>
    simp only [SimClock.nextStep] at hn
    cases hτ : τ <;> simp [hτ] at hn <;> subst hn <;> simp [SimClock.valid] <;> omega
  | _ =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep] at hn
    (try split_ifs at hn) <;> cases hn <;> simp_all [SimClock.valid] <;> omega

lemma simClock_prevStep_valid {τ : Bool} {w : ℕ} (hw : 1 ≤ w) {c c' : SimClock}
    (hc : c.valid τ w) (hp : c.prevStep w = some c') :
    c'.valid τ w ∧ c'.nextStep τ w = some c := by
  cases c with
  | rest => simp [SimClock.prevStep] at hp
  | p1aOut d | p1aRet d | p1bOut d | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep] at hp
    split_ifs at hp <;> cases hp <;> simp only [SimClock.valid, SimClock.nextStep] <;>
      refine ⟨by first | trivial | omega, ?_⟩
    all_goals first | (congr 2; omega) | (split_ifs <;> first | omega | (congr 2; omega))
  | p1aDone | p1bDone =>
    simp only [SimClock.prevStep] at hp; cases hp
    simp [SimClock.valid, SimClock.nextStep, show w - 1 < w by omega, show ¬ (w - 1 + 1 < w) by omega]
  | _ =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep] at hp
    (try split_ifs at hp) <;> cases hp <;> simp only [SimClock.valid, SimClock.nextStep] <;>
      refine ⟨?_, ?_⟩
    all_goals first
      | omega
      | (simp_all; done)
      | ((try simp_all); first | omega | (split_ifs <;> first | omega | (congr 2; omega)))

/-- Framed single-wall window of length `2 * w + 3` (`x ∈ [0, 2 * w + 2]`):
    `0` = outer left wall `wL`, `1 .. w` = left segment, `w + 1` = wall,
    `w + 2 .. 2 * w + 1` = right segment, `2 * w + 2` = outer right wall `.rest (!τ)`. -/
def simFramedWindow {M : WallLift} (τ : Bool) (w : ℕ) (SL SR : ℕ → M.Sym)
    (wL : SimWall M) (c : SimClock) (x : ℕ) : SimSym M :=
  if x = 0 then Sum.inl wL
  else if x ≤ w then
    let r := x - 1
    if w - r ≤ c.a w then Sum.inr (simLeftCell τ w SL SR c r)
    else Sum.inr (.uCell (simLPar τ) (if simLPar τ then SL (w - 1 - r) else SL r))
  else if x = w + 1 then Sum.inl (simWallCell τ w SL SR c)
  else if x ≤ 2 * w + 1 then
    let r := x - (w + 2)
    if r < c.b w then Sum.inr (simRightCell τ w SL SR c r)
    else Sum.inr (.uCell (simRPar τ) (if simRPar τ then SR (w - 1 - r) else SR r))
  else Sum.inl (.rest (!τ))

private lemma simFramedWindow_eq_at {M : WallLift} {τ : Bool} {w : ℕ} {SL SR : ℕ → M.Sym}
    {wL : SimWall M} {c c' : SimClock} {x : ℕ}
    (hL : 1 ≤ x → x ≤ w →
      (if w - (x - 1) ≤ c'.a w then simLeftCell τ w SL SR c' (x - 1)
       else .uCell (simLPar τ) (if simLPar τ then SL (w - 1 - (x - 1)) else SL (x - 1))) =
      (if w - (x - 1) ≤ c.a w then simLeftCell τ w SL SR c (x - 1)
       else .uCell (simLPar τ) (if simLPar τ then SL (w - 1 - (x - 1)) else SL (x - 1))))
    (hW : x = w + 1 → simWallCell τ w SL SR c' = simWallCell τ w SL SR c)
    (hR : w + 2 ≤ x → x ≤ 2 * w + 1 →
      (if x - (w + 2) < c'.b w then simRightCell τ w SL SR c' (x - (w + 2))
       else .uCell (simRPar τ) (if simRPar τ then SR (w - 1 - (x - (w + 2))) else SR (x - (w + 2)))) =
      (if x - (w + 2) < c.b w then simRightCell τ w SL SR c (x - (w + 2))
       else .uCell (simRPar τ) (if simRPar τ then SR (w - 1 - (x - (w + 2))) else SR (x - (w + 2))))) :
    simFramedWindow τ w SL SR wL c' x = simFramedWindow τ w SL SR wL c x := by
  unfold simFramedWindow
  by_cases h0 : x = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : x ≤ w
    · simp only [h0, h1, ↓reduceIte]
      rw [← apply_ite Sum.inr, ← apply_ite Sum.inr]
      exact congr_arg Sum.inr (hL (by omega) h1)
    · by_cases h2 : x = w + 1
      · subst h2
        simp only [show w + 1 ≠ 0 by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte]
        exact congr_arg Sum.inl (hW rfl)
      · by_cases h3 : x ≤ 2 * w + 1
        · simp only [h0, h1, h2, h3, ↓reduceIte]
          rw [← apply_ite Sum.inr, ← apply_ite Sum.inr]
          exact congr_arg Sum.inr (hR (by omega) h3)
        · simp only [h0, h1, h2, h3, ↓reduceIte]

private lemma simFramedWindow_eq_at_p2 {M : WallLift} {τ : Bool} {w : ℕ} {SL SR : ℕ → M.Sym}
    {wL : SimWall M} {c c' : SimClock} {x : ℕ}
    (ha : c.a w = w) (ha' : c'.a w = w) (hb : c.b w = w) (hb' : c'.b w = w)
    (hL : 1 ≤ x → x ≤ w → simLeftCell τ w SL SR c' (x - 1) = simLeftCell τ w SL SR c (x - 1))
    (hW : x = w + 1 → simWallCell τ w SL SR c' = simWallCell τ w SL SR c)
    (hR : w + 2 ≤ x → x ≤ 2 * w + 1 →
      simRightCell τ w SL SR c' (x - (w + 2)) = simRightCell τ w SL SR c (x - (w + 2))) :
    simFramedWindow τ w SL SR wL c' x = simFramedWindow τ w SL SR wL c x := by
  refine simFramedWindow_eq_at (fun hx1 hx2 => ?_) hW (fun hx1 hx2 => ?_)
  · simp only [ha, ha', show w - (x - 1) ≤ w by omega, ↓reduceIte]; exact hL hx1 hx2
  · simp only [hb, hb', show x - (w + 2) < w by omega, ↓reduceIte]; exact hR hx1 hx2

/-- **Master Single-Wall Transition Theorem** (reused by BOTH the Lower Bound AND the Upper Bound!):
    For any valid clock `c` with `c.nextStep τ w = some c'`, `simDetFwd M` transforms the unique
    active bond `b = c.fwdBond w` of `simFramedWindow c` into `simFramedWindow c'`, leaving EVERY
    other site `x ∉ {b, b + 1}` strictly unchanged! -/
private def SimClock.group : SimClock → Fin 3
  | .rest | .p1aOut _ | .p1aRet _ | .p1aDone | .p1bOut _ | .p1bRet _ | .p1bDone => 0
  | .ioGo _ | .ioPickL _ _ | .ioToRL _ _ | .ioWToR _ | .ioToRR _ _ | .ioPair _ | .ioRetLR _ _
  | .ioWToL _ | .ioRetLL _ _ | .ioDoneL _ _ | .ioEndGo | .ioEndPick _ | .ioEndL _ | .ioEndW | .ioChkR _ => 1
  | _ => 2

private lemma simFramedWindow_nextStep_p1 {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) (hwL : wL.isLeftWall = true) (hwL_tau : wL.tau = !τ)
    {c c' : SimClock} (hc : c.valid τ w) (hn : c.nextStep τ w = some c')
    (_hok : c.isPhase2 = true → PairStackOk w SL SR) (hgrp : c.group = 0) :
    c.fwdBond w < 2 * w + 2 ∧
    simDetFwd M (simFramedWindow τ w SL SR wL c (c.fwdBond w),
                 simFramedWindow τ w SL SR wL c (c.fwdBond w + 1)) =
      some (simFramedWindow τ w SL SR wL c' (c.fwdBond w),
            simFramedWindow τ w SL SR wL c' (c.fwdBond w + 1)) ∧
    (∀ x : ℕ, x ≠ c.fwdBond w → x ≠ c.fwdBond w + 1 →
      simFramedWindow τ w SL SR wL c' x = simFramedWindow τ w SL SR wL c x) := by
  have hwL_rpar : simRPar wL.tau = simLPar τ := by rw [hwL_tau]; simp
  cases c with
  | rest =>
    simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn
    refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
    · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
        show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
        SimClock.a, show ¬ (w - (w - 1) ≤ 0) by omega, show w - (w - 1) ≤ 0 + 1 by omega,
        simLeftCell, simWallCell, Nat.sub_zero,
        simDetFwd, simDetFwdBW, Option.map, beq_self_eq_true]
    · simp only [SimClock.fwdBond] at hx1 hx2
      refine simFramedWindow_eq_at (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
      simp only [SimClock.a, show ¬ (w - (x - 1) ≤ 0) by omega, show ¬ (w - (x - 1) ≤ 0 + 1) by omega, ↓reduceIte]
  | p1aOut d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep] at hn
    by_cases hd : d + 1 < w
    · simp only [hd, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow, show w - 1 - d ≠ 0 by omega,
          show w - 1 - d ≤ w by omega, show w - 1 - d + 1 ≠ 0 by omega,
          show w - 1 - d + 1 ≤ w by omega, ↓reduceIte, SimClock.a,
          show w - 1 - d - 1 = w - 1 - (d + 1) by omega,
          show w - 1 - d + 1 - 1 = w - 1 - d by omega,
          show ¬ (w - (w - 1 - (d + 1)) ≤ d + 1) by omega,
          show w - (w - 1 - (d + 1)) ≤ d + 1 + 1 by omega,
          show w - (w - 1 - d) ≤ d + 1 by omega,
          show w - (w - 1 - d) ≤ d + 1 + 1 by omega,
          simLeftCell, show ¬ (w - 1 - d = w - 1 - (d + 1)) by omega,
          simDetFwd, simDetFwdBB, Option.map, beq_self_eq_true]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at (fun hxL1 hxL2 => ?_) (fun _ => rfl) (fun _ _ => rfl)
        by_cases hA : w - (x - 1) ≤ d + 1
        · simp only [SimClock.a, hA, show w - (x - 1) ≤ d + 1 + 1 by omega, ↓reduceIte, simLeftCell,
            show ¬ (x - 1 = w - 1 - (d + 1)) by omega, show ¬ (x - 1 = w - 1 - d) by omega]
        · simp only [SimClock.a, hA, show ¬ (w - (x - 1) ≤ d + 1 + 1) by omega, ↓reduceIte]
    · simp only [hd, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hde : d = w - 1 := by omega
      subst hde
      refine ⟨by simp, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, show w - 1 - (w - 1) = 0 by omega,
          simFramedWindow, ↓reduceIte, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ w by omega,
          SimClock.a, show 0 + 1 - 1 = 0 by omega, show w - 0 ≤ w - 1 + 1 by omega,
          show w - 0 ≤ w by omega, simLeftCell, show ¬ (0 < 0) by omega,
          simDetFwd, simDetFwdWB, Option.map, hwL, hwL_rpar, beq_self_eq_true, Bool.and_self]
      · simp only [SimClock.fwdBond, show w - 1 - (w - 1) = 0 by omega] at hx1 hx2
        refine simFramedWindow_eq_at (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        simp only [SimClock.a, show w - (x - 1) ≤ w - 1 + 1 by omega, show w - (x - 1) ≤ w by omega,
          ↓reduceIte, simLeftCell, show w - 1 - (w - 1) = 0 by omega,
          show ¬ (x - 1 < 0) by omega, show ¬ (x - 1 = 0) by omega]
  | p1aRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep] at hn
    by_cases hd : d + 1 < w
    · simp only [hd, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow, show 1 + d ≠ 0 by omega,
          show 1 + d ≤ w by omega, show 1 + d + 1 ≠ 0 by omega, show 1 + d + 1 ≤ w by omega,
          ↓reduceIte, SimClock.a, show 1 + d - 1 = d by omega, show 1 + d + 1 - 1 = d + 1 by omega,
          show w - d ≤ w by omega, show w - (d + 1) ≤ w by omega, simLeftCell,
          show ¬ (d < d) by omega, show d < d + 1 by omega, show ¬ (d + 1 < d) by omega,
          show ¬ (d + 1 = d) by omega, show ¬ (d + 1 < d + 1) by omega,
          simDetFwd, simDetFwdBB, Option.map, beq_self_eq_true]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        simp only [SimClock.a, show w - (x - 1) ≤ w by omega, ↓reduceIte, simLeftCell]
        generalize (if simLPar τ = true then SL (w - 1 - (x - 1)) else SL (x - 1)) = u
        split_ifs <;> first | rfl | omega
    · simp only [hd, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hde : d = w - 1 := by omega
      subst hde
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, show 1 + (w - 1) = w by omega, simFramedWindow,
          show w ≠ 0 by omega, le_refl, show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
          ↓reduceIte, SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
          show ¬ (w - 1 < w - 1) by omega, simDetFwd, simDetFwdBW, Option.map, beq_self_eq_true]
      · simp only [SimClock.fwdBond, show 1 + (w - 1) = w by omega] at hx1 hx2
        refine simFramedWindow_eq_at (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
        simp only [SimClock.a, show w - (x - 1) ≤ w by omega, ↓reduceIte, simLeftCell,
          show x - 1 < w - 1 by omega]
  | p1aDone =>
    simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn
    refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
    · simp only [SimClock.fwdBond, simFramedWindow, show ¬ (w + 1 = 0) by omega,
        show ¬ (w + 1 ≤ w) by omega, show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
        show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
        SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega,
        show ¬ (0 < 0) by omega, show 0 < 0 + 1 by omega,
        simWallCell, simRightCell, simDetFwd, simDetFwdWB, Option.map, beq_self_eq_true]
    · simp only [SimClock.fwdBond] at hx1 hx2
      refine simFramedWindow_eq_at (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
      simp only [SimClock.b, show ¬ (x - (w + 2) < 0) by omega, show ¬ (x - (w + 2) < 0 + 1) by omega, ↓reduceIte]
  | p1bOut d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep] at hn
    by_cases hd : d + 1 < w
    · simp only [hd, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 2 + d = 0) by omega, show ¬ (w + 2 + d ≤ w) by omega,
          show ¬ (w + 2 + d = w + 1) by omega, show w + 2 + d ≤ 2 * w + 1 by omega,
          show ¬ (w + 2 + d + 1 = 0) by omega, show ¬ (w + 2 + d + 1 ≤ w) by omega,
          show ¬ (w + 2 + d + 1 = w + 1) by omega, show w + 2 + d + 1 ≤ 2 * w + 1 by omega,
          ↓reduceIte, SimClock.b,
          show w + 2 + d - (w + 2) = d by omega, show w + 2 + d + 1 - (w + 2) = d + 1 by omega,
          show d < d + 1 by omega, show d < d + 1 + 1 by omega,
          show ¬ (d + 1 < d + 1) by omega, show d + 1 < d + 1 + 1 by omega,
          simRightCell, show ¬ (d < d) by omega, simDetFwd, simDetFwdBB, Option.map, beq_self_eq_true]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at (fun _ _ => rfl) (fun _ => rfl) (fun hxR1 hxR2 => ?_)
        by_cases hB : x - (w + 2) < d + 1
        · simp only [SimClock.b, hB, show x - (w + 2) < d + 1 + 1 by omega, ↓reduceIte, simRightCell,
            show x - (w + 2) < d by omega]
        · simp only [SimClock.b, hB, show ¬ (x - (w + 2) < d + 1 + 1) by omega, ↓reduceIte]
    · simp only [hd, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hde : d = w - 1 := by omega
      subst hde
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, show w + 2 + (w - 1) = 2 * w + 1 by omega, simFramedWindow,
          show ¬ (2 * w + 1 = 0) by omega, show ¬ (2 * w + 1 ≤ w) by omega,
          show ¬ (2 * w + 1 = w + 1) by omega, le_refl,
          show ¬ (2 * w + 1 + 1 = 0) by omega, show ¬ (2 * w + 1 + 1 ≤ w) by omega,
          show ¬ (2 * w + 1 + 1 = w + 1) by omega, show ¬ (2 * w + 1 + 1 ≤ 2 * w + 1) by omega,
          ↓reduceIte, SimClock.b, show 2 * w + 1 - (w + 2) = w - 1 by omega,
          show w - 1 < w - 1 + 1 by omega, show w - 1 < w by omega,
          simRightCell, show ¬ (w - 1 < w - 1) by omega, Nat.sub_zero,
          simDetFwd, simDetFwdBW, Option.map, simRPar, simLPar, Bool.not_not, beq_self_eq_true]
      · simp only [SimClock.fwdBond, show w + 2 + (w - 1) = 2 * w + 1 by omega] at hx1 hx2
        refine simFramedWindow_eq_at (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        simp only [SimClock.b, show x - (w + 2) < w - 1 + 1 by omega, show x - (w + 2) < w by omega,
          ↓reduceIte, simRightCell, Nat.sub_zero, show x - (w + 2) < w - 1 by omega]
  | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep] at hn
    by_cases hd : d + 1 < w
    · simp only [hd, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (2 * w - d = 0) by omega, show ¬ (2 * w - d ≤ w) by omega,
          show ¬ (2 * w - d = w + 1) by omega, show 2 * w - d ≤ 2 * w + 1 by omega,
          show ¬ (2 * w - d + 1 = 0) by omega, show ¬ (2 * w - d + 1 ≤ w) by omega,
          show ¬ (2 * w - d + 1 = w + 1) by omega, show 2 * w - d + 1 ≤ 2 * w + 1 by omega,
          ↓reduceIte, SimClock.b,
          show 2 * w - d - (w + 2) = w - 1 - (d + 1) by omega,
          show 2 * w - d + 1 - (w + 2) = w - 1 - d by omega,
          show w - 1 - (d + 1) < w by omega, show w - 1 - d < w by omega,
          simRightCell, show w - 1 - (d + 1) < w - 1 - d by omega,
          show ¬ (w - 1 - (d + 1) < w - 1 - (d + 1)) by omega,
          show ¬ (w - 1 - d < w - 1 - d) by omega, show ¬ (w - 1 - d < w - 1 - (d + 1)) by omega,
          show ¬ (w - 1 - d = w - 1 - (d + 1)) by omega,
          simDetFwd, simDetFwdBB, Option.map, beq_self_eq_true]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        simp only [SimClock.b, show x - (w + 2) < w by omega, ↓reduceIte, simRightCell]
        generalize (if simRPar τ = true then SR (w - 1 - (x - (w + 2))) else SR (x - (w + 2))) = u
        split_ifs <;> first | rfl | omega
    · simp only [hd, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hde : d = w - 1 := by omega
      subst hde
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, show 2 * w - (w - 1) = w + 1 by omega, simFramedWindow,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega,
          ↓reduceIte, SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega,
          show 0 < w by omega, simWallCell, simRightCell,
          show w - 1 - (w - 1) = 0 by omega, show ¬ (0 < 0) by omega,
          simDetFwd, simDetFwdWB, Option.map, beq_self_eq_true]
      · simp only [SimClock.fwdBond, show 2 * w - (w - 1) = w + 1 by omega] at hx1 hx2
        refine simFramedWindow_eq_at (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
        simp only [SimClock.b, show x - (w + 2) < w by omega, ↓reduceIte, simRightCell,
          show w - 1 - (w - 1) = 0 by omega, show ¬ (x - (w + 2) < 0) by omega,
          show ¬ (x - (w + 2) = 0) by omega]
  | p1bDone =>
    simp only [SimClock.nextStep] at hn
    cases hτ : τ
    · simp only [hτ, Bool.not_false, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
          SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
          Nat.sub_zero, show ¬ (w - 1 < w - 1) by omega,
          show w - 1 - (w - 1) = 0 by omega, simLPar, Bool.not_false, stAtFn,
          simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simLeftCell, simLPar, Bool.not_false, ↓reduceIte, Nat.sub_zero, show x - 1 < w - 1 by omega]
        · simp only [simRightCell, simRPar, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero]
    · simp only [hτ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
          SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
          show ¬ (w - 1 < 0) by omega, Nat.zero_add, show ¬ (w - 1 < w - 1) by omega,
          simLPar, Bool.not_true, Bool.false_eq_true, simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simLeftCell, simLPar, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Nat.not_lt_zero, Nat.zero_add, show x - 1 < w - 1 by omega]
        · simp only [simRightCell, simRPar, ↓reduceIte, Nat.sub_zero, show x - (w + 2) < w by omega]
  | _ => simp [SimClock.group] at hgrp

private lemma simFramedWindow_nextStep_io {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) (hwL : wL.isLeftWall = true) (hwL_tau : wL.tau = !τ)
    {c c' : SimClock} (hc : c.valid τ w) (hn : c.nextStep τ w = some c')
    (hok : c.isPhase2 = true → PairStackOk w SL SR) (hgrp : c.group = 1) :
    c.fwdBond w < 2 * w + 2 ∧
    simDetFwd M (simFramedWindow τ w SL SR wL c (c.fwdBond w),
                 simFramedWindow τ w SL SR wL c (c.fwdBond w + 1)) =
      some (simFramedWindow τ w SL SR wL c' (c.fwdBond w),
            simFramedWindow τ w SL SR wL c' (c.fwdBond w + 1)) ∧
    (∀ x : ℕ, x ≠ c.fwdBond w → x ≠ c.fwdBond w + 1 →
      simFramedWindow τ w SL SR wL c' x = simFramedWindow τ w SL SR wL c x) := by
  cases c with
  -- === IO Phase 2 ===
  | ioGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn
    refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
    · dsimp only [SimClock.fwdBond]
      simp only [simFramedWindow, show w ≠ 0 by omega, le_refl,
        show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
        SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
        show w - j + (j - 1) = w - 1 by omega, show ¬ (w - 1 < w - j) by omega, show ¬ (w - 1 < w - 1) by omega,
        simDetFwd, simDetFwdBW, Option.map]
      exact congrArg Option.some (Prod.ext
        (congrArg Sum.inr (congrArg (SimBody.hPickLO _ _) (by simp only [decide_eq_decide]; omega))) rfl)
    · simp only [SimClock.fwdBond] at hx1 hx2
      refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
      · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | ioPickL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp0 : 0 < pos
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show w - j + pos ≠ 0 by omega, show w - j + pos ≤ w by omega,
          show w - j + pos + 1 ≠ 0 by omega, show w - j + pos + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (w - j + (pos - 1)) ≤ w by omega, show w - (w - j + pos) ≤ w by omega,
          simLeftCell,
          show w - j + pos - 1 = w - j + (pos - 1) by omega,
          show ¬ (w - j + (pos - 1) < w - j) by omega, show w - j + (pos - 1) < w - j + pos by omega,
          show ¬ (w - j + (pos - 1) < w - j + (pos - 1)) by omega,
          show w - j + pos + 1 - 1 = w - j + pos by omega,
          show ¬ (w - j + pos < w - j) by omega, show ¬ (w - j + pos < w - j + pos) by omega,
          show ¬ (w - j + pos < w - j + (pos - 1)) by omega, show ¬ (w - j + pos = w - j + (pos - 1)) by omega,
          show pos ≠ 0 by omega, decide_false,
          show decide (w - j + (pos - 1) = w - j) = decide (pos - 1 = 0) by (simp only [decide_eq_decide]; omega),
          simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpz : pos = 0 := by omega
      subst hpz
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, Nat.add_zero, simFramedWindow,
          show w - j ≠ 0 by omega, show w - j ≤ w by omega,
          show w - j + 1 ≠ 0 by omega, show w - j + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (w - 1 - j) ≤ w by omega, show w - (w - j) ≤ w by omega,
          simLeftCell,
          show w - j - 1 = w - 1 - j by omega, show w - 1 - j < w - j by omega, show ¬ (w - 1 - j < w - 1 - j) by omega,
          show w - j + 1 - 1 = w - j by omega,
          show ¬ (w - j < w - j) by omega, show ¬ (w - j < w - 1 - j) by omega,
          show ¬ (w - j = w - 1 - j) by omega,
          show w - 1 - (w - 1 - j) = j by omega, decide_true, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond, Nat.add_zero] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | ioToRL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp1 : pos + 1 < j
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show w - j + pos + 1 ≠ 0 by omega, show w - j + pos + 1 ≤ w by omega,
          show w - j + pos + 1 + 1 ≠ 0 by omega, show w - j + pos + 1 + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (w - j + pos) ≤ w by omega, show w - (w - j + (pos + 1)) ≤ w by omega,
          simLeftCell,
          show w - j + pos + 1 - 1 = w - j + pos by omega, show w - j + pos + 1 + 1 - 1 = w - j + (pos + 1) by omega,
          show ¬ (w - j + pos < w - 1 - j) by omega, show ¬ (w - j + pos = w - 1 - j) by omega,
          show ¬ (w - j + pos < w - j + pos) by omega, show w - j + pos < w - j + (pos + 1) by omega,
          show ¬ (w - j + (pos + 1) < w - 1 - j) by omega, show ¬ (w - j + (pos + 1) = w - 1 - j) by omega,
          show ¬ (w - j + (pos + 1) < w - j + pos) by omega, show ¬ (w - j + (pos + 1) = w - j + pos) by omega,
          show ¬ (w - j + (pos + 1) < w - j + (pos + 1)) by omega,
          simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpe : pos = j - 1 := by omega
      subst hpe
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, show w - j + (j - 1) = w - 1 by omega, show w - 1 + 1 = w by omega,
          simFramedWindow, show w ≠ 0 by omega, le_refl, show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
          ↓reduceIte, SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
          show ¬ (w - 1 < w - 1 - j) by omega, show ¬ (w - 1 = w - 1 - j) by omega,
          show ¬ (w - 1 < w - 1) by omega, simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond, show w - j + (j - 1) + 1 = w by omega] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | ioWToR j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [SimClock.nextStep] at hn
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega, show 0 < w by omega,
          simWallCell, simRightCell, show ¬ (0 < 0) by omega, stAtFn, simDetFwd, simDetFwdWB, Option.map, hp.2 0 hjw rfl]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
    · simp only [hj0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega, show 0 < w by omega,
          simWallCell, simRightCell, show 0 < j by omega, show ¬ (0 < 0) by omega, stAtFn, simDetFwd, simDetFwdWB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | ioToRR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    have hp := hok rfl
    simp only [SimClock.nextStep] at hn
    by_cases hp1 : pos + 1 < j
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 2 + pos = 0) by omega, show ¬ (w + 2 + pos ≤ w) by omega,
          show ¬ (w + 2 + pos = w + 1) by omega, show w + 2 + pos ≤ 2 * w + 1 by omega,
          show ¬ (w + 2 + pos + 1 = 0) by omega, show ¬ (w + 2 + pos + 1 ≤ w) by omega,
          show ¬ (w + 2 + pos + 1 = w + 1) by omega, show w + 2 + pos + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 2 + pos - (w + 2) = pos by omega,
          show w + 2 + pos + 1 - (w + 2) = pos + 1 by omega,
          show pos < w by omega, show pos + 1 < w by omega,
          simRightCell, show ¬ (pos < pos) by omega, show pos < pos + 1 by omega,
          show ¬ (pos + 1 < pos) by omega, show ¬ (pos + 1 = pos) by omega,
          show pos + 1 < j by omega, show ¬ (pos + 1 < pos + 1) by omega,
          show pos + 1 ≠ j by omega, decide_false, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpe : pos + 1 = j := by omega
      have hst_al : (stAtFn SL SR j || M.allowed (SL j) (SR j)) = true := by
        cases hst : stAtFn SL SR j; exact hp.2 j hjw hst; rfl
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 2 + pos = 0) by omega, show ¬ (w + 2 + pos ≤ w) by omega,
          show ¬ (w + 2 + pos = w + 1) by omega, show w + 2 + pos ≤ 2 * w + 1 by omega,
          show ¬ (w + 2 + pos + 1 = 0) by omega, show ¬ (w + 2 + pos + 1 ≤ w) by omega,
          show ¬ (w + 2 + pos + 1 = w + 1) by omega, show w + 2 + pos + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 2 + pos - (w + 2) = pos by omega,
          show w + 2 + pos + 1 - (w + 2) = j by omega,
          show pos < w by omega, hjw,
          simRightCell, show ¬ (pos < pos) by omega, show pos < j by omega,
          show ¬ (j < pos) by omega, show ¬ (j = pos) by omega, show ¬ (j < j) by omega,
          hpe, decide_true, simDetFwd, simDetFwdBB, Option.map, hst_al]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | ioPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [SimClock.nextStep] at hn
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, Nat.add_zero, simFramedWindow,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega, show 0 < w by omega,
          simWallCell, simRightCell, show ¬ (0 < 0) by omega, Nat.zero_le,
          stAtFn, Bool.false_or, simDetFwd, simDetFwdWB, Option.map, hp.2 0 hjw rfl]; rfl
      · simp only [SimClock.fwdBond, Nat.add_zero] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
    · simp only [hj0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hst_al : (stAtFn SL SR j || M.allowed (SL j) (SR j)) = true := by
        cases hst : stAtFn SL SR j; exact hp.2 j hjw hst; rfl
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 1 + j = 0) by omega, show ¬ (w + 1 + j ≤ w) by omega,
          show ¬ (w + 1 + j = w + 1) by omega, show w + 1 + j ≤ 2 * w + 1 by omega,
          show ¬ (w + 1 + j + 1 = 0) by omega, show ¬ (w + 1 + j + 1 ≤ w) by omega,
          show ¬ (w + 1 + j + 1 = w + 1) by omega, show w + 1 + j + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 1 + j - (w + 2) = j - 1 by omega,
          show w + 1 + j + 1 - (w + 2) = j by omega,
          show j - 1 < w by omega, hjw,
          simRightCell, show j - 1 < j by omega, show ¬ (j - 1 < j - 1) by omega,
          show ¬ (j < j) by omega, show ¬ (j < j - 1) by omega, show ¬ (j = j - 1) by omega,
          le_refl, decide_true, simDetFwd, simDetFwdBB, Option.map, hst_al, stAtFn]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | ioRetLR j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp0 : 0 < pos
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 1 + pos = 0) by omega, show ¬ (w + 1 + pos ≤ w) by omega,
          show ¬ (w + 1 + pos = w + 1) by omega, show w + 1 + pos ≤ 2 * w + 1 by omega,
          show ¬ (w + 1 + pos + 1 = 0) by omega, show ¬ (w + 1 + pos + 1 ≤ w) by omega,
          show ¬ (w + 1 + pos + 1 = w + 1) by omega, show w + 1 + pos + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 1 + pos - (w + 2) = pos - 1 by omega,
          show w + 1 + pos + 1 - (w + 2) = pos by omega,
          show pos - 1 < w by omega, show pos < w by omega,
          simRightCell, show pos - 1 < pos by omega, show ¬ (pos - 1 < pos - 1) by omega,
          show ¬ (pos < pos) by omega, show ¬ (pos < pos - 1) by omega, show ¬ (pos = pos - 1) by omega,
          show pos ≤ j by omega, show pos ≠ j by omega, decide_false, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpz : pos = 0 := by omega
      subst hpz
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, Nat.add_zero, simFramedWindow,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega, show 0 < w by omega,
          simWallCell, simRightCell, show ¬ (0 < 0) by omega, Nat.zero_le,
          show 0 ≠ j by omega, decide_false, stAtFn, simDetFwd, simDetFwdWB, Option.map]
      · simp only [SimClock.fwdBond, Nat.add_zero] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | ioWToL j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [SimClock.nextStep] at hn
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hw1 : w = 1
      · subst hw1; simp only [↓reduceIte, Option.some.injEq] at hn; subst hn
        refine ⟨by simp, ?_, fun x hx1 hx2 => ?_⟩
        · simp only [SimClock.fwdBond, simFramedWindow, show (1 : ℕ) ≠ 0 by omega, le_refl,
            show ¬ (1 + 1 = 0) by omega, show ¬ (1 + 1 ≤ 1) by omega, ↓reduceIte,
            SimClock.a, simLeftCell, simWallCell,
            show ¬ (0 < 0) by omega, hp.1, simDetFwd, simDetFwdBW, Option.map]; rfl
        · simp only [SimClock.fwdBond] at hx1 hx2
          refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => ?_)
          · simp only [simRightCell]; split_ifs <;> first | rfl | omega
      · simp only [hw1, ↓reduceIte, Option.some.injEq] at hn; subst hn
        refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
        · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
            show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
            SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
            Nat.sub_zero, show ¬ (w - 1 < w - 1) by omega, show w - 1 - (w - 1) = 0 by omega, decide_true, simDetFwd, simDetFwdBW, Option.map]
        · simp only [SimClock.fwdBond] at hx1 hx2
          refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => ?_)
          · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
          · simp only [simRightCell]; split_ifs <;> first | rfl | omega
    · simp only [hj0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
          SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
          show ¬ (w - 1 < w - 1 - j) by omega, show ¬ (w - 1 = w - 1 - j) by omega,
          show w - j + (j - 1) = w - 1 by omega, show ¬ (w - 1 < w - 1) by omega, simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | ioRetLL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp0 : 0 < pos
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show w - j + pos ≠ 0 by omega, show w - j + pos ≤ w by omega,
          show w - j + pos + 1 ≠ 0 by omega, show w - j + pos + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (w - j + (pos - 1)) ≤ w by omega, show w - (w - j + pos) ≤ w by omega,
          simLeftCell,
          show w - j + pos - 1 = w - j + (pos - 1) by omega, show w - j + pos + 1 - 1 = w - j + pos by omega,
          show ¬ (w - j + (pos - 1) < w - 1 - j) by omega, show ¬ (w - j + (pos - 1) = w - 1 - j) by omega,
          show w - j + (pos - 1) < w - j + pos by omega, show ¬ (w - j + (pos - 1) < w - j + (pos - 1)) by omega,
          show ¬ (w - j + pos < w - 1 - j) by omega, show ¬ (w - j + pos = w - 1 - j) by omega,
          show ¬ (w - j + pos < w - j + pos) by omega,
          show ¬ (w - j + pos < w - j + (pos - 1)) by omega, show ¬ (w - j + pos = w - j + (pos - 1)) by omega,
          simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpz : pos = 0 := by omega
      subst hpz
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, Nat.add_zero, simFramedWindow,
          show w - j ≠ 0 by omega, show w - j ≤ w by omega,
          show w - j + 1 ≠ 0 by omega, show w - j + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (w - 1 - j) ≤ w by omega, show w - (w - j) ≤ w by omega,
          simLeftCell,
          show w - j - 1 = w - 1 - j by omega, show w - j + 1 - 1 = w - j by omega,
          show ¬ (w - 1 - j < w - 1 - j) by omega, show w - 1 - j < w - j by omega,
          show ¬ (w - j < w - 1 - j) by omega, show ¬ (w - j = w - 1 - j) by omega,
          show ¬ (w - j < w - j) by omega,
          show w - 1 - (w - 1 - j) = j by omega, decide_true, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond, Nat.add_zero] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | ioDoneL j pos =>
    rcases hc with ⟨rfl, hj1, hjw, hpos⟩
    have hp := hok rfl
    simp only [SimClock.nextStep] at hn
    by_cases hp1 : pos + 1 < j
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show w - j + pos + 1 ≠ 0 by omega, show w - j + pos + 1 ≤ w by omega,
          show w - j + pos + 1 + 1 ≠ 0 by omega, show w - j + pos + 1 + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (w - j + pos) ≤ w by omega, show w - (w - j + (pos + 1)) ≤ w by omega,
          simLeftCell,
          show w - j + pos + 1 - 1 = w - j + pos by omega, show w - j + pos + 1 + 1 - 1 = w - j + (pos + 1) by omega,
          show ¬ (w - j + pos < w - 1 - j) by omega, show ¬ (w - j + pos < w - j + pos) by omega,
          show w - j + pos < w - j + (pos + 1) by omega, show ¬ (w - j + pos = w - 1 - j) by omega,
          show ¬ (w - j + (pos + 1) < w - 1 - j) by omega, show ¬ (w - j + (pos + 1) < w - j + pos) by omega,
          show ¬ (w - j + (pos + 1) = w - j + pos) by omega, show ¬ (w - j + (pos + 1) < w - j + (pos + 1)) by omega, decide_false, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · have hpe : pos = j - 1 := by omega
      subst hpe
      by_cases hjw1 : j + 1 < w
      · simp only [hp1, hjw1, ↓reduceIte, Option.some.injEq] at hn; subst hn
        refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
        · simp only [SimClock.fwdBond, show w - j + (j - 1) = w - 1 by omega, show w - 1 + 1 = w by omega,
            simFramedWindow, show w ≠ 0 by omega, le_refl, show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
            ↓reduceIte, SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
            show ¬ (w - 1 < w - 1 - j) by omega, show ¬ (w - 1 < w - 1) by omega, show ¬ (w - 1 < w - (j + 1)) by omega,
            show w - 1 ≠ w - (j + 1) by omega, decide_false, simDetFwd, simDetFwdBW, Option.map]
        · simp only [SimClock.fwdBond, show w - j + (j - 1) + 1 = w by omega] at hx1 hx2
          refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => ?_)
          · simp only [simLeftCell]; split_ifs <;> first | rfl | omega | (congr 1; simp only [decide_eq_decide]; omega)
          · simp only [simRightCell]; split_ifs <;> first | rfl | omega
      · simp only [hp1, hjw1, ↓reduceIte, Option.some.injEq] at hn; subst hn
        have hjw_eq : j + 1 = w := by omega
        refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
        · simp only [SimClock.fwdBond, show w - j + (j - 1) = w - 1 by omega, show w - 1 + 1 = w by omega,
            simFramedWindow, show w ≠ 0 by omega, le_refl, show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
            ↓reduceIte, SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
            show ¬ (w - 1 < w - 1 - j) by omega, show ¬ (w - 1 < w - 1) by omega, show w - 1 ≠ 0 by omega, decide_false,
            hjw_eq, hp.1, simDetFwd, simDetFwdBW, Option.map]
        · simp only [SimClock.fwdBond, show w - j + (j - 1) + 1 = w by omega] at hx1 hx2
          refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => ?_)
          · simp only [simLeftCell]; split_ifs <;> first | omega | (congr 1; simp only [decide_eq_decide]; omega)
          · simp only [simRightCell]; split_ifs <;> first | omega | (congr 1; simp only [decide_eq_decide]; omega)
  | ioEndGo =>
    rcases hc with rfl
    simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn
    refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
    · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
        show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
        SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
        show ¬ (w - 1 < w - 1) by omega, simDetFwd, simDetFwdBW, Option.map]; rfl
    · simp only [SimClock.fwdBond] at hx1 hx2
      refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
      · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | ioEndPick pos =>
    rcases hc with ⟨rfl, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp0 : 0 < pos
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show pos ≠ 0 by omega, show pos ≤ w by omega, show pos + 1 ≠ 0 by omega, show pos + 1 ≤ w by omega,
          ↓reduceIte, SimClock.a, show w - (pos - 1) ≤ w by omega, show w - pos ≤ w by omega,
          simLeftCell, show pos - 1 < pos by omega, show ¬ (pos - 1 < pos - 1) by omega,
          show pos + 1 - 1 = pos by omega,
          show ¬ (pos < pos) by omega, show ¬ (pos < pos - 1) by omega, show ¬ (pos = pos - 1) by omega,
          decide_false, simDetFwd, simDetFwdBB, Option.map]; rfl
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpz : pos = 0 := by omega
      subst hpz
      refine ⟨by simp, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow, ↓reduceIte, show ¬ (0 + 1 = 0) by omega,
          show 0 + 1 ≤ w by omega, SimClock.a, show w - 0 ≤ w by omega,
          simLeftCell, show 0 + 1 - 1 = 0 by omega, show ¬ (0 < 0) by omega, decide_true,
          simDetFwd, simDetFwdWB, Option.map, hwL, hwL_tau, Bool.not_false, beq_self_eq_true, Bool.and_self]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | ioEndL pos =>
    rcases hc with ⟨rfl, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp1 : pos + 1 < w
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show pos + 1 ≤ w by omega,
          show pos + 1 + 1 ≠ 0 by omega, show pos + 1 + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - pos ≤ w by omega, show w - (pos + 1) ≤ w by omega,
          simLeftCell, show pos + 1 - 1 = pos by omega, show pos + 1 + 1 - 1 = pos + 1 by omega,
          show ¬ (pos < pos) by omega, show pos < pos + 1 by omega,
          show ¬ (pos + 1 < pos) by omega, show ¬ (pos + 1 = pos) by omega, show ¬ (pos + 1 < pos + 1) by omega,
          show pos + 1 ≠ 0 by omega, decide_false, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpe : pos = w - 1 := by omega
      subst hpe
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, show w - 1 + 1 = w by omega, simFramedWindow,
          show w ≠ 0 by omega, le_refl, show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
          SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
          show ¬ (w - 1 < w - 1) by omega, simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond, show w - 1 + 1 = w by omega] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | ioEndW =>
    rcases hc with rfl
    simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn
    refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
    · simp only [SimClock.fwdBond, simFramedWindow,
        show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
        show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
        show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
        SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega, show 0 < w by omega,
        simWallCell, simRightCell, show ¬ (0 < 0) by omega, stAtFn, simDetFwd, simDetFwdWB, Option.map]
    · simp only [SimClock.fwdBond] at hx1 hx2
      refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
      · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | ioChkR pos =>
    rcases hc with ⟨rfl, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp1 : pos + 1 < w
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 2 + pos = 0) by omega, show ¬ (w + 2 + pos ≤ w) by omega,
          show ¬ (w + 2 + pos = w + 1) by omega, show w + 2 + pos ≤ 2 * w + 1 by omega,
          show ¬ (w + 2 + pos + 1 = 0) by omega, show ¬ (w + 2 + pos + 1 ≤ w) by omega,
          show ¬ (w + 2 + pos + 1 = w + 1) by omega, show w + 2 + pos + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 2 + pos - (w + 2) = pos by omega,
          show w + 2 + pos + 1 - (w + 2) = pos + 1 by omega,
          show pos < w by omega, hp1, simRightCell, show ¬ (pos < pos) by omega, show pos < pos + 1 by omega,
          show ¬ (pos + 1 < pos) by omega, show ¬ (pos + 1 = pos) by omega, show ¬ (pos + 1 < pos + 1) by omega,
          show pos + 1 ≠ w by omega, decide_false, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
    · simp [hp1] at hn
  | _ => simp [SimClock.group] at hgrp

private lemma simFramedWindow_nextStep_oi {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) (hwL : wL.isLeftWall = true) (hwL_tau : wL.tau = !τ)
    {c c' : SimClock} (hc : c.valid τ w) (hn : c.nextStep τ w = some c')
    (hok : c.isPhase2 = true → PairStackOk w SL SR) (hgrp : c.group = 2) :
    c.fwdBond w < 2 * w + 2 ∧
    simDetFwd M (simFramedWindow τ w SL SR wL c (c.fwdBond w),
                 simFramedWindow τ w SL SR wL c (c.fwdBond w + 1)) =
      some (simFramedWindow τ w SL SR wL c' (c.fwdBond w),
            simFramedWindow τ w SL SR wL c' (c.fwdBond w + 1)) ∧
    (∀ x : ℕ, x ≠ c.fwdBond w → x ≠ c.fwdBond w + 1 →
      simFramedWindow τ w SL SR wL c' x = simFramedWindow τ w SL SR wL c x) := by
  cases c with
  -- === OI Phase 2 ===
  | oiGo j =>
    rcases hc with ⟨rfl, hj1, hjw⟩
    simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn
    refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
    · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
        show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
        SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
        show j + (w - 1 - j) = w - 1 by omega, show ¬ (w - 1 < j) by omega, show ¬ (w - 1 < w - 1) by omega, show j ≠ 0 by omega, simDetFwd, simDetFwdBW, Option.map]
    · simp only [SimClock.fwdBond] at hx1 hx2
      refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
      · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | oiPickL j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp0 : 0 < pos
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show j + pos ≠ 0 by omega, show j + pos ≤ w by omega,
          show j + pos + 1 ≠ 0 by omega, show j + pos + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (j + (pos - 1)) ≤ w by omega, show w - (j + pos) ≤ w by omega,
          simLeftCell, show j + pos - 1 = j + (pos - 1) by omega, show j + pos + 1 - 1 = j + pos by omega,
          show ¬ (j + (pos - 1) < j) by omega, show j + (pos - 1) < j + pos by omega,
          show ¬ (j + (pos - 1) < j + (pos - 1)) by omega,
          show ¬ (j + pos < j) by omega, show ¬ (j + pos < j + pos) by omega,
          show ¬ (j + pos < j + (pos - 1)) by omega, show ¬ (j + pos = j + (pos - 1)) by omega]
        by_cases hj0 : j = 0 <;> simp [hj0, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpz : pos = 0 := by omega
      subst hpz
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨by simp, ?_, fun x hx1 hx2 => ?_⟩
        · simp only [SimClock.fwdBond, Nat.add_zero, simFramedWindow, ↓reduceIte,
            show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ w by omega, SimClock.a,
            show w - 0 ≤ w by omega, simLeftCell, show 0 + 1 - 1 = 0 by omega,
            show ¬ (0 < 0) by omega, stAtFn, simDetFwd, simDetFwdWB, Option.map, hwL, hwL_tau, Bool.not_true,
            beq_self_eq_true, Bool.and_self]
        · simp only [SimClock.fwdBond, Nat.add_zero] at hx1 hx2
          refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
          · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
      · refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
        · simp only [SimClock.fwdBond, Nat.add_zero, simFramedWindow,
            show j ≠ 0 by omega, show j ≤ w by omega, show j + 1 ≠ 0 by omega, show j + 1 ≤ w by omega,
            ↓reduceIte, SimClock.a, show w - (j - 1) ≤ w by omega, show w - j ≤ w by omega,
            simLeftCell, show j - 1 < j by omega, show j + 1 - 1 = j by omega, show ¬ (j < j) by omega,
            simDetFwd, simDetFwdBB, Option.map]
        · simp only [SimClock.fwdBond, Nat.add_zero] at hx1 hx2
          refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
          · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | oiAtL j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [SimClock.nextStep] at hn
    by_cases hj1 : j + 1 < w
    · simp only [hj1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show j + 1 ≠ 0 by omega, show j + 1 ≤ w by omega,
          show j + 1 + 1 ≠ 0 by omega, show j + 1 + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - j ≤ w by omega, show w - (j + 1) ≤ w by omega,
          simLeftCell, show j + 1 - 1 = j by omega, show j + 1 + 1 - 1 = j + 1 by omega,
          show ¬ (j < j) by omega, show ¬ (j + 1 < j) by omega, show ¬ (j + 1 = j) by omega,
          Nat.add_zero, show ¬ (j + 1 < j + 1) by omega, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hj1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hjw_eq : j + 1 = w := by omega
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, hjw_eq, simFramedWindow, show w ≠ 0 by omega, le_refl,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
          SimClock.a, show w - 1 = j by omega, show w - j ≤ w by omega, simLeftCell, simWallCell,
          show ¬ (j < j) by omega, simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond, hjw_eq] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | oiToRL j pos =>
    rcases hc with ⟨rfl, hj1, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp1 : pos + 1 < w - 1 - j
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show j + 2 + pos ≠ 0 by omega, show j + 2 + pos ≤ w by omega,
          show j + 2 + pos + 1 ≠ 0 by omega, show j + 2 + pos + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (j + 1 + pos) ≤ w by omega, show w - (j + 1 + (pos + 1)) ≤ w by omega,
          simLeftCell,
          show j + 2 + pos - 1 = j + 1 + pos by omega, show j + 2 + pos + 1 - 1 = j + 1 + (pos + 1) by omega,
          show ¬ (j + 1 + pos < j) by omega, show ¬ (j + 1 + pos = j) by omega,
          show ¬ (j + 1 + pos < j + 1 + pos) by omega, show j + 1 + pos < j + 1 + (pos + 1) by omega,
          show ¬ (j + 1 + (pos + 1) < j) by omega, show ¬ (j + 1 + (pos + 1) = j) by omega,
          show ¬ (j + 1 + (pos + 1) < j + 1 + pos) by omega, show ¬ (j + 1 + (pos + 1) = j + 1 + pos) by omega,
          show ¬ (j + 1 + (pos + 1) < j + 1 + (pos + 1)) by omega, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpe : j + 2 + pos = w := by omega
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, hpe, simFramedWindow, show w ≠ 0 by omega, le_refl,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
          SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
          show ¬ (w - 1 < j) by omega, show ¬ (w - 1 = j) by omega,
          show j + 1 + pos = w - 1 by omega, show ¬ (w - 1 < w - 1) by omega, simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond, hpe] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | oiWToR j =>
    rcases hc with ⟨rfl, hjw⟩
    simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn
    refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
    · simp only [SimClock.fwdBond, simFramedWindow,
        show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
        show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
        show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
        SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega, show 0 < w by omega,
        simWallCell, simRightCell, show 0 < w - j by omega, show ¬ (0 < 0) by omega, simDetFwd, simDetFwdWB, Option.map]
    · simp only [SimClock.fwdBond] at hx1 hx2
      refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
      · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | oiToRR j pos =>
    rcases hc with ⟨rfl, hjw, hpos⟩
    have hp := hok rfl
    simp only [SimClock.nextStep] at hn
    by_cases hp1 : pos + 1 < w - j
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 2 + pos = 0) by omega, show ¬ (w + 2 + pos ≤ w) by omega,
          show ¬ (w + 2 + pos = w + 1) by omega, show w + 2 + pos ≤ 2 * w + 1 by omega,
          show ¬ (w + 2 + pos + 1 = 0) by omega, show ¬ (w + 2 + pos + 1 ≤ w) by omega,
          show ¬ (w + 2 + pos + 1 = w + 1) by omega, show w + 2 + pos + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 2 + pos - (w + 2) = pos by omega,
          show w + 2 + pos + 1 - (w + 2) = pos + 1 by omega,
          show pos < w by omega, show pos + 1 < w by omega,
          simRightCell, show ¬ (pos < pos) by omega, show pos < pos + 1 by omega,
          show ¬ (pos + 1 < pos) by omega, show ¬ (pos + 1 = pos) by omega, hp1,
          show ¬ (pos + 1 < pos + 1) by omega, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpe : pos = w - 1 - j := by omega
      subst hpe
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
        · simp only [SimClock.fwdBond, Nat.sub_zero, show w + 2 + (w - 1) = 2 * w + 1 by omega, simFramedWindow,
            show ¬ (2 * w + 1 = 0) by omega, show ¬ (2 * w + 1 ≤ w) by omega,
            show ¬ (2 * w + 1 = w + 1) by omega, le_refl,
            show ¬ (2 * w + 1 + 1 = 0) by omega, show ¬ (2 * w + 1 + 1 ≤ w) by omega,
            show ¬ (2 * w + 1 + 1 = w + 1) by omega, show ¬ (2 * w + 1 + 1 ≤ 2 * w + 1) by omega, ↓reduceIte,
            SimClock.b, show 2 * w + 1 - (w + 2) = w - 1 by omega, show w - 1 < w by omega,
            simRightCell, show ¬ (w - 1 < w - 1) by omega,
            show w - 1 - (w - 1) = 0 by omega, stAtFn, Bool.not_true, simDetFwd, simDetFwdBW, Option.map, hp.2 0 hjw rfl]
        · simp only [SimClock.fwdBond, show w + 2 + (w - 1 - 0) = 2 * w + 1 by omega] at hx1 hx2
          refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
          · simp only [simRightCell]; split_ifs <;> first | rfl | omega
      · have hst_al : (stAtFn SL SR j || M.allowed (SL j) (SR j)) = true := by
          cases hst : stAtFn SL SR j; exact hp.2 j hjw hst; rfl
        refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
        · simp only [SimClock.fwdBond, simFramedWindow,
            show ¬ (w + 2 + (w - 1 - j) = 0) by omega, show ¬ (w + 2 + (w - 1 - j) ≤ w) by omega,
            show ¬ (w + 2 + (w - 1 - j) = w + 1) by omega, show w + 2 + (w - 1 - j) ≤ 2 * w + 1 by omega,
            show ¬ (w + 2 + (w - 1 - j) + 1 = 0) by omega, show ¬ (w + 2 + (w - 1 - j) + 1 ≤ w) by omega,
            show ¬ (w + 2 + (w - 1 - j) + 1 = w + 1) by omega, show w + 2 + (w - 1 - j) + 1 ≤ 2 * w + 1 by omega,
            ↓reduceIte, SimClock.b,
            show w + 2 + (w - 1 - j) - (w + 2) = w - 1 - j by omega,
            show w + 2 + (w - 1 - j) + 1 - (w + 2) = w - j by omega,
            show w - 1 - j < w by omega, show w - j < w by omega,
            simRightCell, show ¬ (w - 1 - j < w - 1 - j) by omega,
            show ¬ (w - j < w - 1 - j) by omega, show ¬ (w - j = w - 1 - j) by omega,
            show ¬ (w - j < w - j) by omega, show w - 1 - (w - 1 - j) = j by omega,
            simDetFwd, simDetFwdBB, Option.map, hst_al]
        · simp only [SimClock.fwdBond] at hx1 hx2
          refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
          · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | oiPair j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    have hst_al : (stAtFn SL SR j || M.allowed (SL j) (SR j)) = true := by
      cases hst : stAtFn SL SR j; exact hp.2 j hjw hst; rfl
    simp only [SimClock.nextStep] at hn
    by_cases hj1 : j + 1 < w
    · simp only [hj1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (2 * w - j = 0) by omega, show ¬ (2 * w - j ≤ w) by omega,
          show ¬ (2 * w - j = w + 1) by omega, show 2 * w - j ≤ 2 * w + 1 by omega,
          show ¬ (2 * w - j + 1 = 0) by omega, show ¬ (2 * w - j + 1 ≤ w) by omega,
          show ¬ (2 * w - j + 1 = w + 1) by omega, show 2 * w - j + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show 2 * w - j - (w + 2) = w - 2 - j by omega,
          show 2 * w - j + 1 - (w + 2) = w - 1 - j by omega,
          show w - 2 - j < w by omega, show w - 1 - j < w by omega,
          simRightCell, show w - 2 - j < w - 1 - j by omega, show ¬ (w - 2 - j < w - 2 - j) by omega,
          show ¬ (w - 1 - j < w - 1 - j) by omega, show ¬ (w - 1 - j < w - 2 - j) by omega,
          show ¬ (w - 1 - j = w - 2 - j) by omega, show w - 1 - (w - 1 - j) = j by omega,
          simDetFwd, simDetFwdBB, Option.map, hst_al, stAtFn]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
    · simp only [hj1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hjw_eq : j + 1 = w := by omega
      have hst_w : (stAtFn SL SR j || (SL j).isLeft || (SR j).isLeft) = true := by
        simpa [stAtFn, ← hjw_eq] using hp.1
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, show 2 * w - j = w + 1 by omega, simFramedWindow,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega, show 0 < w by omega,
          simWallCell, simRightCell, show w - 1 - j = 0 by omega, show ¬ (0 < 0) by omega,
          show w - 1 - 0 = j by omega, hjw_eq, hp.1, simDetFwd, simDetFwdWB, Option.map, hst_al, hst_w, Bool.and_self]
      · simp only [SimClock.fwdBond, show 2 * w - j = w + 1 by omega] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | oiRetLR j pos =>
    rcases hc with ⟨rfl, hj1, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp0 : 0 < pos
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show ¬ (w + 1 + pos = 0) by omega, show ¬ (w + 1 + pos ≤ w) by omega,
          show ¬ (w + 1 + pos = w + 1) by omega, show w + 1 + pos ≤ 2 * w + 1 by omega,
          show ¬ (w + 1 + pos + 1 = 0) by omega, show ¬ (w + 1 + pos + 1 ≤ w) by omega,
          show ¬ (w + 1 + pos + 1 = w + 1) by omega, show w + 1 + pos + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 1 + pos - (w + 2) = pos - 1 by omega,
          show w + 1 + pos + 1 - (w + 2) = pos by omega,
          show pos - 1 < w by omega, show pos < w by omega,
          simRightCell, show pos - 1 < pos by omega, show ¬ (pos - 1 < pos - 1) by omega,
          show ¬ (pos < pos) by omega, show ¬ (pos < pos - 1) by omega, show ¬ (pos = pos - 1) by omega,
          show pos < w - 1 - j by omega, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpz : pos = 0 := by omega
      subst hpz
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, Nat.add_zero, simFramedWindow,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = 0) by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
          show ¬ (w + 1 + 1 = w + 1) by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega, ↓reduceIte,
          SimClock.b, show w + 1 + 1 - (w + 2) = 0 by omega, show 0 < w by omega,
          simWallCell, simRightCell, show ¬ (0 < 0) by omega, show 0 < w - 1 - j by omega, simDetFwd, simDetFwdWB, Option.map]
      · simp only [SimClock.fwdBond, Nat.add_zero] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | oiWToL j =>
    rcases hc with ⟨rfl, hjw⟩
    have hp := hok rfl
    simp only [SimClock.nextStep] at hn
    by_cases hj1 : j + 1 < w
    · simp only [hj1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
          SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
          show ¬ (w - 1 < j) by omega, show ¬ (w - 1 = j) by omega,
          show j + 1 + (w - 2 - j) = w - 1 by omega, show ¬ (w - 1 < w - 1) by omega, simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hj1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hjw_eq : j + 1 = w := by omega
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
          SimClock.a, show w - 1 = j by omega, show w - j ≤ w by omega, simLeftCell, simWallCell,
          show ¬ (j < j) by omega, hjw_eq, hp.1, simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
        · simp only [simRightCell]; split_ifs <;> first | omega | rfl
  | oiRetLL j pos =>
    rcases hc with ⟨rfl, hj1, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp0 : 0 < pos
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show j + 1 + pos ≠ 0 by omega, show j + 1 + pos ≤ w by omega,
          show j + 1 + pos + 1 ≠ 0 by omega, show j + 1 + pos + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (j + 1 + (pos - 1)) ≤ w by omega, show w - (j + 1 + pos) ≤ w by omega,
          simLeftCell, show j + 1 + pos - 1 = j + 1 + (pos - 1) by omega,
          show j + 1 + pos + 1 - 1 = j + 1 + pos by omega,
          show ¬ (j + 1 + (pos - 1) < j) by omega, show ¬ (j + 1 + (pos - 1) = j) by omega,
          show j + 1 + (pos - 1) < j + 1 + pos by omega, show ¬ (j + 1 + (pos - 1) < j + 1 + (pos - 1)) by omega,
          show ¬ (j + 1 + pos < j) by omega, show ¬ (j + 1 + pos = j) by omega,
          show ¬ (j + 1 + pos < j + 1 + pos) by omega, show ¬ (j + 1 + pos < j + 1 + (pos - 1)) by omega,
          show ¬ (j + 1 + pos = j + 1 + (pos - 1)) by omega, simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpz : pos = 0 := by omega
      subst hpz
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, Nat.add_zero, simFramedWindow,
          show j + 1 ≠ 0 by omega, show j + 1 ≤ w by omega,
          show j + 1 + 1 ≠ 0 by omega, show j + 1 + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - j ≤ w by omega, show w - (j + 1) ≤ w by omega,
          simLeftCell, show j + 1 - 1 = j by omega, show j + 1 + 1 - 1 = j + 1 by omega,
          show ¬ (j < j) by omega, le_refl, show ¬ (j + 1 < j) by omega, show ¬ (j + 1 = j) by omega,
          show ¬ (j + 1 ≤ j) by omega, Nat.add_zero, show ¬ (j + 1 < j + 1) by omega,
          simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond, Nat.add_zero] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
  | oiDoneL j pos =>
    rcases hc with ⟨rfl, hj1, hpos⟩
    simp only [SimClock.nextStep] at hn
    by_cases hp1 : pos + 1 < w - 1 - j
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, simFramedWindow,
          show j + 2 + pos ≠ 0 by omega, show j + 2 + pos ≤ w by omega,
          show j + 2 + pos + 1 ≠ 0 by omega, show j + 2 + pos + 1 ≤ w by omega, ↓reduceIte,
          SimClock.a, show w - (j + 1 + pos) ≤ w by omega, show w - (j + 1 + (pos + 1)) ≤ w by omega,
          simLeftCell, show j + 2 + pos - 1 = j + 1 + pos by omega,
          show j + 2 + pos + 1 - 1 = j + 1 + (pos + 1) by omega,
          show ¬ (j + 1 + pos ≤ j) by omega, show ¬ (j + 1 + pos < j + 1 + pos) by omega,
          show j + 1 + pos < j + 1 + (pos + 1) by omega,
          show ¬ (j + 1 + (pos + 1) ≤ j) by omega, show ¬ (j + 1 + (pos + 1) < j + 1 + pos) by omega,
          show ¬ (j + 1 + (pos + 1) = j + 1 + pos) by omega, show ¬ (j + 1 + (pos + 1) < j + 1 + (pos + 1)) by omega,
          simDetFwd, simDetFwdBB, Option.map]
      · simp only [SimClock.fwdBond] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ _ => rfl)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
    · simp only [hp1, ↓reduceIte, Option.some.injEq] at hn; subst hn
      have hpe : j + 2 + pos = w := by omega
      refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [SimClock.fwdBond, hpe, simFramedWindow, show w ≠ 0 by omega, le_refl,
          show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
          SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell,
          show j + 1 + pos = w - 1 by omega, show ¬ (w - 1 ≤ j) by omega, show ¬ (w - 1 < w - 1) by omega, show ¬ (w - 1 < j + 1) by omega, simDetFwd, simDetFwdBW, Option.map]
      · simp only [SimClock.fwdBond, hpe] at hx1 hx2
        refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => ?_) (fun _ => by omega) (fun _ _ => ?_)
        · simp only [simLeftCell]; split_ifs <;> first | rfl | omega
        · simp only [simRightCell]; split_ifs <;> first | rfl | omega
  | oiEndGo =>
    rcases hc with rfl
    simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn
    refine ⟨by simp; omega, ?_, fun x hx1 hx2 => ?_⟩
    · simp only [SimClock.fwdBond, simFramedWindow, show w ≠ 0 by omega, le_refl,
        show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte,
        SimClock.a, show w - (w - 1) ≤ w by omega, simLeftCell, simWallCell, simDetFwd, simDetFwdBW, Option.map]
    · simp only [SimClock.fwdBond] at hx1 hx2
      refine simFramedWindow_eq_at_p2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => by omega) (fun _ _ => rfl)
  | oiEndW => simp [SimClock.nextStep] at hn
  | _ => simp [SimClock.group] at hgrp

theorem simFramedWindow_nextStep_spec {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) (hwL : wL.isLeftWall = true) (hwL_tau : wL.tau = !τ)
    {c c' : SimClock} (hc : c.valid τ w) (hn : c.nextStep τ w = some c')
    (hok : c.isPhase2 = true → PairStackOk w SL SR) :
    c.fwdBond w < 2 * w + 2 ∧
    simDetFwd M (simFramedWindow τ w SL SR wL c (c.fwdBond w),
                 simFramedWindow τ w SL SR wL c (c.fwdBond w + 1)) =
      some (simFramedWindow τ w SL SR wL c' (c.fwdBond w),
            simFramedWindow τ w SL SR wL c' (c.fwdBond w + 1)) ∧
    (∀ x : ℕ, x ≠ c.fwdBond w → x ≠ c.fwdBond w + 1 →
      simFramedWindow τ w SL SR wL c' x = simFramedWindow τ w SL SR wL c x) := by
  match hg : c.group with
  | ⟨0, _⟩ => exact simFramedWindow_nextStep_p1 hw SL SR wL hwL hwL_tau hc hn hok hg
  | ⟨1, _⟩ => exact simFramedWindow_nextStep_io hw SL SR wL hwL hwL_tau hc hn hok hg
  | ⟨2, _⟩ => exact simFramedWindow_nextStep_oi hw SL SR wL hwL hwL_tau hc hn hok hg

private lemma simDetFwdWB_leftWall_eq_none {M : WallLift} {wL : SimWall M} {b : SimBody M}
    (hwL : wL.isLeftWall = true)
    (h0 : ∀ p u, b ≠ .uCell p u) (h1 : ∀ p u, b ≠ .hlOut p u)
    (h2 : ∀ u, b ≠ .hPickLO true u true) (h3 : ∀ u, b ≠ .hPickL0E u) :
    simDetFwdWB M wL b = none := by
  cases wL with
  | rest τ | wL τ | wRGo τ =>
    cases b with
    | uCell p u => exact absurd rfl (h0 p u)
    | hlOut p u => exact absurd rfl (h1 p u)
    | hPickLO st u o => cases st <;> cases o <;> first | rfl | exact absurd rfl (h2 u)
    | hPickL0E u => exact absurd rfl (h3 u)
    | lrL p _ => cases p <;> rfl
    | hPair p st _ _ => cases p <;> cases st <;> rfl
    | srLE _ su _ => cases su <;> rfl
    | hRetLRE _ _ su _ => cases su <;> rfl
    | _ => rfl
  | _ => simp [SimWall.isLeftWall] at hwL

private lemma simDetFwdBW_rest_eq_none {M : WallLift} {τ : Bool} {b : SimBody M}
    (h0 : ∀ p u, b ≠ .uCell p u) (h1 : ∀ p u, b ≠ .hrOut p u)
    (h2 : τ = true → ∀ u a, b ≠ .hToRRO false u a) :
    simDetFwdBW M b (.rest (!τ)) = none := by
  cases τ
  · cases b with
    | uCell p u => exact absurd rfl (h0 p u)
    | hrOut p u => exact absurd rfl (h1 p u)
    | slWait p => cases p <;> rfl
    | llR p _ => cases p <;> rfl
    | hToRRO st _ _ => cases st <;> rfl
    | _ => rfl
  · cases b with
    | uCell p u => exact absurd rfl (h0 p u)
    | hrOut p u => exact absurd rfl (h1 p u)
    | slWait p => cases p <;> rfl
    | llR p _ => cases p <;> rfl
    | hToRRO st u a => cases st; exact absurd rfl (h2 rfl u a); rfl
    | _ => rfl

private lemma simDetBwdWB_leftWall_eq_none {M : WallLift} {wL : SimWall M} {b : SimBody M}
    (hwL : wL.isLeftWall = true)
    (h1 : ∀ p u, b ≠ .hlRet p u) (h2 : ∀ u, b ≠ .hEndLO u true) (h3 : ∀ u, b ≠ .hAtLE false u) :
    simDetBwdWB M wL b = none := by
  cases wL with
  | rest τ | wL τ | wRGo τ =>
    cases b with
    | hlRet p u => exact absurd rfl (h1 p u)
    | hEndLO u o => cases o; rfl; exact absurd rfl (h2 u)
    | hAtLE st u => cases st; exact absurd rfl (h3 u); rfl
    | hPair p st _ _ => cases p <;> cases st <;> rfl
    | srLE _ su o => cases su <;> cases o <;> rfl
    | hChkRE _ su _ => cases su <;> rfl
    | hToRRE _ _ su _ _ => cases su <;> rfl
    | _ => rfl
  | _ => simp [SimWall.isLeftWall] at hwL

private lemma simDetBwdBW_rest_eq_none {M : WallLift} {τ : Bool} {b : SimBody M}
    (h1 : ∀ p u, b ≠ .hrRet p u) (h2 : τ = true → ∀ a u, b ≠ .hPair true false a u) :
    simDetBwdBW M b (.rest (!τ)) = none := by
  cases τ
  · cases b with
    | hrRet p u => exact absurd rfl (h1 p u)
    | slWait p => cases p <;> rfl
    | hPair p st _ _ => cases p <;> cases st <;> rfl
    | slRO _ o => cases o <;> rfl
    | _ => rfl
  · cases b with
    | hrRet p u => exact absurd rfl (h1 p u)
    | slWait p => cases p <;> rfl
    | slRO _ o => cases o <;> rfl
    | hPair p st a u =>
      cases p
      · rfl
      · cases st; exact absurd rfl (h2 rfl a u); rfl
    | _ => rfl

private lemma simFramedWindow_detFwd_none_0 {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) (hwL : wL.isLeftWall = true)
    {c : SimClock} (hc : c.valid τ w) (ha : c.a w = w)
    (hne : c.nextStep τ w = none ∨ (0 : ℕ) ≠ c.fwdBond w) :
    simDetFwd M (simFramedWindow τ w SL SR wL c 0,
                 simFramedWindow τ w SL SR wL c 1) = none := by
  simp only [simFramedWindow, ↓reduceIte, show ¬ ((1 : ℕ) = 0) by omega, show (1 : ℕ) ≤ w by omega,
    ha, show w - (1 - 1) ≤ w by omega, show (1 : ℕ) - 1 = 0 by omega,
    simDetFwd, Option.map_eq_none_iff]
  refine simDetFwdWB_leftWall_eq_none hwL ?_ ?_ ?_ ?_
  · intro p u h; cases c <;> simp [SimClock.a, simLeftCell] at ha h
    all_goals first | omega | split_ifs at h
  · intro p u h; cases c with
    | p1aOut d =>
      simp only [SimClock.a] at ha; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
      have hne' : (0 : ℕ) ≠ w - 1 - d := by rcases hne with h1 | h1; (split_ifs at h1); exact h1
      omega
    | _ => simp [simLeftCell, ite_eq_iff] at h
  · intro u h; cases c with
    | ioPickL j pos =>
      rcases hc with ⟨rfl, hj1, hjw, hpos⟩; simp only [simLeftCell, show 0 < w - j by omega, ↓reduceIte] at h; cases h
    | ioEndPick pos =>
      rcases hc with ⟨rfl, hpos⟩; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
      have hne' : (0 : ℕ) ≠ pos := by rcases hne with h1 | h1; (split_ifs at h1); exact h1
      simp only [simLeftCell, show 0 < pos by omega, ↓reduceIte] at h; cases h
    | _ => simp [simLeftCell, ite_eq_iff] at h
  · intro u h; cases c with
    | oiPickL j pos =>
      rcases hc with ⟨rfl, hjw, hpos⟩; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
      have hne' : (0 : ℕ) ≠ j + pos := by rcases hne with h1 | h1; (split_ifs at h1); exact h1
      by_cases hj : 0 < j <;> simp [simLeftCell, hj, show 0 < j + pos by omega] at h
    | _ => simp [simLeftCell, ite_eq_iff] at h

private lemma simFramedWindow_detFwd_none_L {M : WallLift} {τ : Bool} {w : ℕ} (_hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w)
    (x : ℕ) (h0 : x ≠ 0) (h1 : x < w)
    (hne : c.nextStep τ w = none ∨ x ≠ c.fwdBond w) :
    simDetFwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  set r := x - 1 with hr_def
  have hr1 : x + 1 - 1 = r + 1 := by omega
  simp only [simFramedWindow, h0, show x ≤ w by omega, show ¬ (x + 1 = 0) by omega,
    show x + 1 ≤ w by omega, ↓reduceIte, ← hr_def, hr1]
  cases c with
  | rest => simp [SimClock.a, show ¬ (w - r ≤ 0) by omega, show ¬ (w - (r + 1) ≤ 0) by omega, simDetFwd, simDetFwdBB]
  | p1aOut d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
    have hne' : x ≠ w - 1 - d := by rcases hne with h | h; (split_ifs at h); exact h
    simp only [SimClock.a, simLeftCell]
    by_cases ha1 : w - (r + 1) ≤ d + 1
    · have ha0 : w - r ≤ d + 1 := by omega
      simp only [ha0, ha1, ↓reduceIte, simDetFwd, Option.map_eq_none_iff]
      split_ifs <;> rfl
    · have ha0 : ¬ (w - r ≤ d + 1) := by omega
      simp only [ha0, ha1, ↓reduceIte, simDetFwd, Option.map_eq_none_iff]; rfl
  | p1aRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
    have hne' : x ≠ 1 + d := by rcases hne with h | h; (split_ifs at h); exact h
    simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simDetFwd, Option.map_eq_none_iff]
    cases τ <;> split_ifs <;> first | omega | rfl
  | p1aDone | p1bOut _ | p1bRet _ | p1bDone =>
    cases τ <;> simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simDetFwd, Option.map_eq_none_iff] <;> rfl
  | ioChkR _ =>
    simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simDetFwd, Option.map_eq_none_iff]; rfl
  | oiEndW =>
    simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simDetFwd, Option.map_eq_none_iff]; rfl
  | _ =>
    rcases hne with hne_none | hne'
    · simp [SimClock.nextStep, ite_eq_iff] at hne_none
    · cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
      simp only [SimClock.fwdBond] at hne'
      simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
        simLeftCell, simDetFwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first | omega | rfl

private lemma simFramedWindow_detFwd_none_W {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w)
    (hne : c.nextStep τ w = none ∨ w ≠ c.fwdBond w) :
    simDetFwd M (simFramedWindow τ w SL SR wL c w,
                 simFramedWindow τ w SL SR wL c (w + 1)) = none := by
  simp only [simFramedWindow, show w ≠ 0 by omega, le_refl,
    show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte]
  cases c with
  | rest => simp only [SimClock.nextStep, SimClock.fwdBond, reduceCtorEq, false_or] at hne; omega
  | p1aOut d =>
    cases τ <;> simp only [SimClock.a, show w - (w - 1) ≤ d + 1 by omega, ↓reduceIte,
      simLeftCell, simWallCell, simDetFwd, Option.map_eq_none_iff] <;> split_ifs <;> rfl
  | p1aRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
    have hne' : w ≠ 1 + d := by rcases hne with h | h; (split_ifs at h); exact h
    cases τ <;> simp only [SimClock.a, show w - (w - 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simWallCell, show ¬ (w - 1 < d) by omega, show ¬ (w - 1 = d) by omega,
      simDetFwd, Option.map_eq_none_iff] <;> rfl
  | p1aDone | p1bOut _ | p1bRet _ =>
    cases τ <;> simp only [SimClock.a, show w - (w - 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simWallCell, simDetFwd, Option.map_eq_none_iff] <;> rfl
  | p1bDone =>
    simp only [SimClock.nextStep, SimClock.fwdBond] at hne
    rcases hne with h | h; (split_ifs at h); omega
  | ioChkR _ =>
    simp only [SimClock.a, show w - (w - 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simWallCell, simDetFwd, Option.map_eq_none_iff]; rfl
  | oiEndW =>
    rcases hc with rfl
    simp only [SimClock.a, show w - (w - 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simWallCell, simDetFwd, Option.map_eq_none_iff]; rfl
  | _ =>
    rcases hne with hne_none | hne'
    · simp [SimClock.nextStep, ite_eq_iff] at hne_none
    · cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
      simp only [SimClock.fwdBond] at hne'
      simp only [SimClock.a, show w - (w - 1) ≤ w by omega, ↓reduceIte,
        simLeftCell, simWallCell, simDetFwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first | omega | rfl

private lemma simFramedWindow_detFwd_none_WR {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w)
    (hne : c.nextStep τ w = none ∨ w + 1 ≠ c.fwdBond w) :
    simDetFwd M (simFramedWindow τ w SL SR wL c (w + 1),
                 simFramedWindow τ w SL SR wL c (w + 2)) = none := by
  simp only [simFramedWindow, show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
    show ¬ (w + 2 = 0) by omega, show ¬ (w + 2 ≤ w) by omega,
    show ¬ (w + 2 = w + 1) by omega, show w + 2 ≤ 2 * w + 1 by omega,
    show w + 2 - (w + 2) = 0 by omega, ↓reduceIte]
  cases c with
  | rest | p1aOut _ | p1aRet _ =>
    cases τ <;> simp only [SimClock.b, Nat.not_lt_zero, ↓reduceIte, simWallCell, simDetFwd, Option.map_eq_none_iff] <;> rfl
  | p1aDone => simp only [SimClock.nextStep, SimClock.fwdBond, reduceCtorEq, false_or] at hne; omega
  | p1bOut d =>
    cases τ <;> simp only [SimClock.b, show 0 < d + 1 by omega, ↓reduceIte,
      simWallCell, simRightCell, simDetFwd, Option.map_eq_none_iff] <;> split_ifs <;> rfl
  | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
    have hne' : w + 1 ≠ 2 * w - d := by rcases hne with h | h; (split_ifs at h); exact h
    cases τ <;> simp only [SimClock.b, show 0 < w by omega, ↓reduceIte, simWallCell, simRightCell,
      show 0 < w - 1 - d by omega, simDetFwd, Option.map_eq_none_iff] <;> rfl
  | p1bDone =>
    cases τ <;> simp only [SimClock.b, show 0 < w by omega, ↓reduceIte, simWallCell, simRightCell,
      simDetFwd, Option.map_eq_none_iff] <;> rfl
  | ioChkR _ =>
    simp only [SimClock.b, show 0 < w by omega, ↓reduceIte, simWallCell, simRightCell,
      simDetFwd, Option.map_eq_none_iff]
    split_ifs <;> rfl
  | oiEndW =>
    rcases hc with rfl
    simp only [SimClock.b, show 0 < w by omega, ↓reduceIte, simWallCell, simRightCell,
      simDetFwd, Option.map_eq_none_iff]; rfl
  | _ =>
    rcases hne with hne_none | hne'
    · simp [SimClock.nextStep, ite_eq_iff] at hne_none
    · cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
      simp only [SimClock.fwdBond] at hne'
      simp only [SimClock.b, show 0 < w by omega, ↓reduceIte,
        simWallCell, simRightCell, simDetFwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first | omega | rfl

private lemma simFramedWindow_detFwd_none_R {M : WallLift} {τ : Bool} {w : ℕ} (_hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w)
    (x : ℕ) (hx_lo : w + 2 ≤ x) (hx_hi : x < 2 * w + 1)
    (hne : c.nextStep τ w = none ∨ x ≠ c.fwdBond w) :
    simDetFwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  set r := x - (w + 2) with hr_def
  have hr1 : x + 1 - (w + 2) = r + 1 := by omega
  have hr_lt : r + 1 < w := by omega
  simp only [simFramedWindow, show x ≠ 0 by omega, show ¬ (x ≤ w) by omega,
    show x ≠ w + 1 by omega, show x ≤ 2 * w + 1 by omega,
    show ¬ (x + 1 = 0) by omega, show ¬ (x + 1 ≤ w) by omega,
    show ¬ (x + 1 = w + 1) by omega, show x + 1 ≤ 2 * w + 1 by omega, ↓reduceIte, ← hr_def, hr1]
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone =>
    simp only [SimClock.b, Nat.not_lt_zero, ↓reduceIte, simDetFwd, Option.map_eq_none_iff]; rfl
  | p1bOut d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
    have hne' : x ≠ w + 2 + d := by rcases hne with h | h; (split_ifs at h); exact h
    simp only [SimClock.b, simRightCell]
    by_cases hb0 : r < d + 1
    · have hb1 : r + 1 < d + 1 := by omega
      cases τ <;> simp only [hb0, hb1, ↓reduceIte, simDetFwd, Option.map_eq_none_iff] <;> split_ifs <;> rfl
    · have hb1 : ¬ (r + 1 < d + 1) := by omega
      simp only [hb0, hb1, ↓reduceIte, simDetFwd, Option.map_eq_none_iff]; rfl
  | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
    have hne' : x ≠ 2 * w - d := by rcases hne with h | h; (split_ifs at h); exact h
    simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
      simRightCell, simDetFwd, Option.map_eq_none_iff]
    cases τ <;> split_ifs <;> first | omega | rfl
  | p1bDone =>
    cases τ <;> simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
      simRightCell, simDetFwd, Option.map_eq_none_iff] <;> rfl
  | ioChkR pos =>
    rcases hc with ⟨rfl, hpos⟩; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
    have hchk : ¬ (pos + 1 < w) ∨ x ≠ w + 2 + pos := by
      rcases hne with h | h
      · left; intro hlt; simp [hlt] at h
      · right; exact h
    simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
      simRightCell, simDetFwd, Option.map_eq_none_iff]
    split_ifs <;> first | omega | rfl
  | oiEndW =>
    simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
      simRightCell, simDetFwd, Option.map_eq_none_iff]; rfl
  | _ =>
    rcases hne with hne_none | hne'
    · simp [SimClock.nextStep, ite_eq_iff] at hne_none
    · cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
      simp only [SimClock.fwdBond] at hne'
      simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
        simRightCell, simDetFwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first | omega | rfl

private lemma simFramedWindow_detFwd_none_end {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w) (hb : c.b w = w)
    (hne : c.nextStep τ w = none ∨ 2 * w + 1 ≠ c.fwdBond w) :
    simDetFwd M (simFramedWindow τ w SL SR wL c (2 * w + 1),
                 simFramedWindow τ w SL SR wL c (2 * w + 2)) = none := by
  simp only [simFramedWindow, show 2 * w + 1 ≠ 0 by omega, show ¬ (2 * w + 1 ≤ w) by omega,
    show 2 * w + 1 ≠ w + 1 by omega, le_refl,
    show ¬ (2 * w + 2 = 0) by omega, show ¬ (2 * w + 2 ≤ w) by omega,
    show ¬ (2 * w + 2 = w + 1) by omega, show ¬ (2 * w + 2 ≤ 2 * w + 1) by omega,
    show 2 * w + 1 - (w + 2) = w - 1 by omega, hb, show w - 1 < w by omega, ↓reduceIte,
    simDetFwd, Option.map_eq_none_iff]
  refine simDetFwdBW_rest_eq_none ?_ ?_ ?_
  · intro p u h; cases c <;> simp [SimClock.b, simRightCell] at hb h
    all_goals first | omega | split_ifs at h
  · intro p u h; cases c with
    | p1bOut d =>
      simp only [SimClock.b] at hb; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
      have hne' : 2 * w + 1 ≠ w + 2 + d := by rcases hne with h1 | h1; (split_ifs at h1); exact h1
      omega
    | _ => simp [simRightCell, ite_eq_iff] at h
  · intro hτ u a h; subst hτ; cases c with
    | oiToRR j pos =>
      rcases hc with ⟨_, hjw, hpos⟩; simp only [SimClock.nextStep, SimClock.fwdBond] at hne
      have hne' : 2 * w + 1 ≠ w + 2 + pos := by rcases hne with h1 | h1; (split_ifs at h1); exact h1
      simp [simRightCell, show ¬ (w - 1 < pos) by omega, show w - 1 ≠ pos by omega, ite_eq_iff] at h
    | _ => simp [simRightCell, ite_eq_iff] at h

/-- No `simDetFwd` rule fires on `simFramedWindow` at any interior bond other than `c.fwdBond w`
    (assuming boundary bonds `x = 0` / `x = 2 * w + 1` are owned by wall `c`). -/
lemma simFramedWindow_detFwd_none_of_ne {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) (hwL : wL.isLeftWall = true) (_hwL_tau : wL.tau = !τ)
    {c : SimClock} (hc : c.valid τ w)
    (x : ℕ) (hx_lt : x < 2 * w + 2)
    (hx0 : x = 0 → c.a w = w) (hxend : x = 2 * w + 1 → c.b w = w)
    (hne : c.nextStep τ w = none ∨ x ≠ c.fwdBond w) :
    simDetFwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  by_cases h0 : x = 0
  · subst x; exact simFramedWindow_detFwd_none_0 hw SL SR wL hwL hc (hx0 rfl) hne
  · by_cases h1 : x < w
    · exact simFramedWindow_detFwd_none_L hw SL SR wL hc x h0 h1 hne
    · by_cases h2 : x = w
      · subst x; exact simFramedWindow_detFwd_none_W hw SL SR wL hc hne
      · by_cases h3 : x = w + 1
        · subst x; exact simFramedWindow_detFwd_none_WR hw SL SR wL hc hne
        · by_cases h4 : x < 2 * w + 1
          · exact simFramedWindow_detFwd_none_R hw SL SR wL hc x (by omega) h4 hne
          · have hxe : x = 2 * w + 1 := by omega
            subst hxe; exact simFramedWindow_detFwd_none_end hw SL SR wL hc (hxend rfl) hne

-- Small symbolic-Bool `simDetBwd* = none` helpers (avoids `whnf` unfolding `decide` / `stAtFn`)
private lemma simDetBwdBB_slRO_slRO {M : WallLift} (u v : M.Sym) (o1 o2 : Bool) :
    simDetBwdBB M (.slRO u o1) (.slRO v o2) = none := by cases o1 <;> cases o2 <;> rfl
private lemma simDetBwdBB_slRO_hPickLO {M : WallLift} (u v : M.Sym) (o1 st o2 : Bool) :
    simDetBwdBB M (.slRO u o1) (.hPickLO st v o2) = none := by cases o1 <;> cases st <;> cases o2 <;> rfl
private lemma simDetBwdBW_slRO_wEndWaitL {M : WallLift} (u : M.Sym) (o : Bool) :
    simDetBwdBW M (.slRO u o) .wEndWaitL = none := by cases o <;> rfl
private lemma simDetBwdWB_wGo_srLE {M : WallLift} (u : M.Sym) (st su o : Bool) :
    simDetBwdWB M (.wGo false st) (.srLE u su o) = none := by cases su <;> cases o <;> rfl
private lemma simDetBwdWB_wWaitL_srLE {M : WallLift} (u : M.Sym) (su o : Bool) :
    simDetBwdWB M (.wWaitL false) (.srLE u su o) = none := by cases su <;> cases o <;> rfl
private lemma simDetBwdWB_wToR_srLE {M : WallLift} (a u : M.Sym) (st su o : Bool) :
    simDetBwdWB M (.wToR false st a) (.srLE u su o) = none := by cases su <;> cases o <;> rfl
private lemma simDetBwdWB_wEndR_srLE {M : WallLift} (u : M.Sym) (su o : Bool) :
    simDetBwdWB M (.wEndR false) (.srLE u su o) = none := by cases su <;> cases o <;> rfl

private lemma simFramedWindow_detBwd_none_0 {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) (hwL : wL.isLeftWall = true)
    {c : SimClock} (ha : c.a w = w)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → (0 : ℕ) ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c 0,
                 simFramedWindow τ w SL SR wL c 1) = none := by
  simp only [simFramedWindow, ↓reduceIte, show ¬ ((1 : ℕ) = 0) by omega, show (1 : ℕ) ≤ w by omega,
    ha, show w - (1 - 1) ≤ w by omega, show (1 : ℕ) - 1 = 0 by omega,
    simDetBwd, Option.map_eq_none_iff]
  refine simDetBwdWB_leftWall_eq_none hwL ?_ ?_ ?_
  · intro p u h; cases c with
    | p1aRet d =>
      by_cases hd0 : d = 0
      · subst hd0
        have hp := hne (.p1aOut (w - 1)) (by simp [SimClock.prevStep])
        simp only [SimClock.fwdBond] at hp; omega
      · simp [simLeftCell, show 0 < d by omega] at h
    | _ => simp [simLeftCell, ite_eq_iff] at h
  · intro u h; cases c with
    | ioEndL pos =>
      by_cases hp0 : pos = 0
      · subst hp0
        have hp := hne (.ioEndPick 0) (by simp [SimClock.prevStep])
        simp only [SimClock.fwdBond] at hp; omega
      · simp [simLeftCell, show 0 < pos by omega] at h
    | _ => simp [simLeftCell, ite_eq_iff] at h
  · intro u h; cases c with
    | oiAtL j =>
      by_cases hj0 : j = 0
      · subst hj0
        have hp := hne (.oiPickL 0 0) (by simp [SimClock.prevStep])
        simp only [SimClock.fwdBond] at hp; omega
      · simp [simLeftCell, show 0 < j by omega] at h
    | _ => simp [simLeftCell, ite_eq_iff] at h

private lemma simFramedWindow_detBwd_none_L_p1 {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w) (hgrp : c.group = 0)
    (x : ℕ) (h0 : x ≠ 0) (h1 : x < w)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → x ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  set r := x - 1 with hr_def
  have hr1 : x + 1 - 1 = r + 1 := by omega
  simp only [simFramedWindow, h0, show x ≤ w by omega, show ¬ (x + 1 = 0) by omega,
    show x + 1 ≤ w by omega, ↓reduceIte, ← hr_def, hr1]
  generalize hpc : c.prevStep w = pc at hne
  cases c with
  | rest => simp [SimClock.a, show ¬ (w - r ≤ 0) by omega, show ¬ (w - (r + 1) ≤ 0) by omega, simDetBwd, simDetBwdBB]
  | p1aOut d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep] at hpc
    by_cases hd0 : d = 0
    · subst hd0
      by_cases ha0 : w - r ≤ 0 + 1 <;> by_cases ha1 : w - (r + 1) ≤ 0 + 1
      all_goals
        simp only [SimClock.a, ha0, ha1, ↓reduceIte, simLeftCell, simDetBwd, Option.map_eq_none_iff]
        split_ifs <;> first | omega | (cases τ <;> rfl)
    · simp only [hd0, ↓reduceIte] at hpc; subst hpc
      have hne' : x ≠ w - 1 - (d - 1) := by simpa [SimClock.fwdBond] using hne _ rfl
      by_cases ha0 : w - r ≤ d + 1 <;> by_cases ha1 : w - (r + 1) ≤ d + 1
      all_goals
        simp only [SimClock.a, ha0, ha1, ↓reduceIte, simLeftCell, simDetBwd, Option.map_eq_none_iff]
        split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1aRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep] at hpc
    by_cases hd0 : d = 0
    · subst hd0
      simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
        simLeftCell, simDetBwd, Option.map_eq_none_iff]
      cases τ <;> split_ifs <;> first | omega | rfl
    · simp only [hd0, ↓reduceIte] at hpc; subst hpc
      have hne' : x ≠ 1 + (d - 1) := by simpa [SimClock.fwdBond] using hne _ rfl
      simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
        simLeftCell, simDetBwd, Option.map_eq_none_iff]
      cases τ <;> split_ifs <;> first | omega | rfl
  | p1aDone | p1bOut _ | p1bRet _ | p1bDone =>
    cases τ <;> simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simDetBwd, Option.map_eq_none_iff] <;> rfl
  | _ => simp [SimClock.group] at hgrp

private lemma simFramedWindow_detBwd_none_L_io {M : WallLift} {τ : Bool} {w : ℕ} (_hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w) (hgrp : c.group = 1)
    (x : ℕ) (h0 : x ≠ 0) (h1 : x < w)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → x ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  set r := x - 1 with hr_def
  have hr1 : x + 1 - 1 = r + 1 := by omega
  simp only [simFramedWindow, h0, show x ≤ w by omega, show ¬ (x + 1 = 0) by omega,
    show x + 1 ≤ w by omega, ↓reduceIte, ← hr_def, hr1]
  generalize hpc : c.prevStep w = pc at hne
  cases c with
  | ioGo _ | ioPickL _ _ | ioToRL _ _ | ioWToR _ | ioToRR _ _ | ioPair _
  | ioRetLR _ _ | ioWToL _ | ioRetLL _ _ | ioDoneL _ _
  | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW | ioChkR _ =>
    cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
    simp only [SimClock.prevStep] at hpc
    (try split_ifs at hpc) <;> subst hpc
    all_goals
      have hne_p := hne _ rfl
      simp only [SimClock.fwdBond] at hne_p
      simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
        simLeftCell, simDetBwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first
        | omega
        | rfl
        | exact simDetBwdBB_slRO_slRO _ _ _ _
        | exact simDetBwdBB_slRO_hPickLO _ _ _ _ _
  | _ => simp [SimClock.group] at hgrp

private lemma simFramedWindow_detBwd_none_L_oi {M : WallLift} {τ : Bool} {w : ℕ} (_hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w) (hgrp : c.group = 2)
    (x : ℕ) (h0 : x ≠ 0) (h1 : x < w)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → x ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  set r := x - 1 with hr_def
  have hr1 : x + 1 - 1 = r + 1 := by omega
  simp only [simFramedWindow, h0, show x ≤ w by omega, show ¬ (x + 1 = 0) by omega,
    show x + 1 ≤ w by omega, ↓reduceIte, ← hr_def, hr1]
  generalize hpc : c.prevStep w = pc at hne
  cases c with
  | oiGo _ | oiPickL _ _ | oiAtL _ | oiToRL _ _ | oiWToR _ | oiToRR _ _
  | oiPair _ | oiRetLR _ _ | oiWToL _ | oiRetLL _ _ | oiDoneL _ _
  | oiEndGo | oiEndW =>
    cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
    simp only [SimClock.prevStep] at hpc
    (try split_ifs at hpc) <;> subst hpc
    all_goals
      have hne_p := hne _ rfl
      simp only [SimClock.fwdBond] at hne_p
      simp only [SimClock.a, show w - r ≤ w by omega, show w - (r + 1) ≤ w by omega, ↓reduceIte,
        simLeftCell, simDetBwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first | omega | rfl
  | _ => simp [SimClock.group] at hgrp

private lemma simFramedWindow_detBwd_none_W {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → w ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c w,
                 simFramedWindow τ w SL SR wL c (w + 1)) = none := by
  simp only [simFramedWindow, show w ≠ 0 by omega, le_refl,
    show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte]
  generalize hpc : c.prevStep w = pc at hne
  cases c with
  | rest => cases τ <;> simp [SimClock.a, show ¬ (w - (w - 1) ≤ 0) by omega, simWallCell, simDetBwd, simDetBwdBW]
  | p1aOut d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep] at hpc
    have hd_ne : d ≠ 0 := by
      intro hd0; simp only [hd0, ↓reduceIte] at hpc; subst hpc
      have hp := hne _ rfl; simp [SimClock.fwdBond] at hp
    cases τ <;> simp only [SimClock.a, show w - (w - 1) ≤ d + 1 by omega, ↓reduceIte,
      simLeftCell, simWallCell, show ¬ (w - 1 = w - 1 - d) by omega,
      simDetBwd, Option.map_eq_none_iff] <;> rfl
  | p1aRet _ =>
    cases τ <;> simp only [SimClock.a, show w - (w - 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simWallCell, simDetBwd, Option.map_eq_none_iff] <;> split_ifs <;> rfl
  | p1aDone =>
    simp only [SimClock.prevStep] at hpc; subst hpc
    have hp := hne _ rfl; simp only [SimClock.fwdBond] at hp; omega
  | p1bOut _ | p1bRet _ | p1bDone =>
    cases τ <;> simp only [SimClock.a, show w - (w - 1) ≤ w by omega, ↓reduceIte,
      simLeftCell, simWallCell, simDetBwd, Option.map_eq_none_iff] <;> rfl
  | _ =>
    cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
    simp only [SimClock.prevStep] at hpc
    (try split_ifs at hpc) <;> subst hpc
    all_goals
      have hne_p := hne _ rfl
      simp only [SimClock.fwdBond] at hne_p
      simp only [SimClock.a, show w - (w - 1) ≤ w by omega, ↓reduceIte,
        simLeftCell, simWallCell, simDetBwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first
        | omega
        | rfl
        | exact simDetBwdBW_slRO_wEndWaitL _ _

private lemma simFramedWindow_detBwd_none_WR {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → w + 1 ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c (w + 1),
                 simFramedWindow τ w SL SR wL c (w + 2)) = none := by
  simp only [simFramedWindow, show ¬ (w + 1 = 0) by omega, show ¬ (w + 1 ≤ w) by omega,
    show ¬ (w + 2 = 0) by omega, show ¬ (w + 2 ≤ w) by omega,
    show ¬ (w + 2 = w + 1) by omega, show w + 2 ≤ 2 * w + 1 by omega,
    show w + 2 - (w + 2) = 0 by omega, ↓reduceIte]
  generalize hpc : c.prevStep w = pc at hne
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone =>
    cases τ <;> simp only [SimClock.b, Nat.not_lt_zero, ↓reduceIte, simWallCell, simDetBwd, Option.map_eq_none_iff] <;> rfl
  | p1bOut d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep] at hpc
    have hd_ne : d ≠ 0 := by
      intro hd0; simp only [hd0, ↓reduceIte] at hpc; subst hpc
      have hp := hne _ rfl; simp [SimClock.fwdBond] at hp
    cases τ <;> simp only [SimClock.b, show 0 < d + 1 by omega, ↓reduceIte,
      simWallCell, simRightCell, show 0 < d by omega, simDetBwd, Option.map_eq_none_iff] <;> rfl
  | p1bRet _ =>
    cases τ <;> simp only [SimClock.b, show 0 < w by omega, ↓reduceIte,
      simWallCell, simRightCell, simDetBwd, Option.map_eq_none_iff] <;> split_ifs <;> rfl
  | p1bDone =>
    simp only [SimClock.prevStep] at hpc; subst hpc
    have hp := hne _ rfl; simp only [SimClock.fwdBond] at hp; omega
  | _ =>
    cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
    simp only [SimClock.prevStep] at hpc
    (try split_ifs at hpc) <;> subst hpc
    all_goals
      have hne_p := hne _ rfl
      simp only [SimClock.fwdBond] at hne_p
      simp only [SimClock.b, show 0 < w by omega, ↓reduceIte,
        simWallCell, simRightCell, simDetBwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first
        | omega
        | rfl
        | exact simDetBwdWB_wGo_srLE _ _ _ _
        | exact simDetBwdWB_wWaitL_srLE _ _ _
        | exact simDetBwdWB_wToR_srLE _ _ _ _ _
        | exact simDetBwdWB_wEndR_srLE _ _ _

private lemma simFramedWindow_detBwd_none_R_p1 {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w) (hgrp : c.group = 0)
    (x : ℕ) (hx_lo : w + 2 ≤ x) (hx_hi : x < 2 * w + 1)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → x ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  set r := x - (w + 2) with hr_def
  have hr1 : x + 1 - (w + 2) = r + 1 := by omega
  have hr_lt : r + 1 < w := by omega
  simp only [simFramedWindow, show x ≠ 0 by omega, show ¬ (x ≤ w) by omega,
    show x ≠ w + 1 by omega, show x ≤ 2 * w + 1 by omega,
    show ¬ (x + 1 = 0) by omega, show ¬ (x + 1 ≤ w) by omega,
    show ¬ (x + 1 = w + 1) by omega, show x + 1 ≤ 2 * w + 1 by omega, ↓reduceIte, ← hr_def, hr1]
  generalize hpc : c.prevStep w = pc at hne
  cases c with
  | rest | p1aOut _ | p1aRet _ | p1aDone =>
    cases τ <;> simp only [SimClock.b, Nat.not_lt_zero, ↓reduceIte, simDetBwd, Option.map_eq_none_iff] <;> rfl
  | p1bOut d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep] at hpc
    by_cases hd0 : d = 0
    · subst hd0
      by_cases hb0 : r < 0 + 1 <;> by_cases hb1 : r + 1 < 0 + 1
      all_goals
        simp only [SimClock.b, hb0, hb1, ↓reduceIte, simRightCell, simDetBwd, Option.map_eq_none_iff]
        split_ifs <;> first | omega | (cases τ <;> rfl)
    · simp only [hd0, ↓reduceIte] at hpc; subst hpc
      have hne' : x ≠ w + 2 + (d - 1) := by simpa [SimClock.fwdBond] using hne _ rfl
      by_cases hb0 : r < d + 1 <;> by_cases hb1 : r + 1 < d + 1
      all_goals
        simp only [SimClock.b, hb0, hb1, ↓reduceIte, simRightCell, simDetBwd, Option.map_eq_none_iff]
        split_ifs <;> first | omega | (cases τ <;> rfl)
  | p1bRet d =>
    simp only [SimClock.valid] at hc; simp only [SimClock.prevStep] at hpc
    by_cases hd0 : d = 0
    · subst hd0
      simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
        simRightCell, simDetBwd, Option.map_eq_none_iff]
      cases τ <;> split_ifs <;> first | omega | rfl
    · simp only [hd0, ↓reduceIte] at hpc; subst hpc
      have hne' : x ≠ 2 * w - (d - 1) := by simpa [SimClock.fwdBond] using hne _ rfl
      simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
        simRightCell, simDetBwd, Option.map_eq_none_iff]
      cases τ <;> split_ifs <;> first | omega | rfl
  | p1bDone =>
    cases τ <;> simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
      simRightCell, simDetBwd, Option.map_eq_none_iff] <;> rfl
  | _ => simp [SimClock.group] at hgrp

private lemma simFramedWindow_detBwd_none_R_io {M : WallLift} {τ : Bool} {w : ℕ} (_hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w) (hgrp : c.group = 1)
    (x : ℕ) (hx_lo : w + 2 ≤ x) (hx_hi : x < 2 * w + 1)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → x ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  set r := x - (w + 2) with hr_def
  have hr1 : x + 1 - (w + 2) = r + 1 := by omega
  have hr_lt : r + 1 < w := by omega
  simp only [simFramedWindow, show x ≠ 0 by omega, show ¬ (x ≤ w) by omega,
    show x ≠ w + 1 by omega, show x ≤ 2 * w + 1 by omega,
    show ¬ (x + 1 = 0) by omega, show ¬ (x + 1 ≤ w) by omega,
    show ¬ (x + 1 = w + 1) by omega, show x + 1 ≤ 2 * w + 1 by omega, ↓reduceIte, ← hr_def, hr1]
  generalize hpc : c.prevStep w = pc at hne
  cases c with
  | ioGo _ | ioPickL _ _ | ioToRL _ _ | ioWToR _ | ioToRR _ _ | ioPair _
  | ioRetLR _ _ | ioWToL _ | ioRetLL _ _ | ioDoneL _ _
  | ioEndGo | ioEndPick _ | ioEndL _ | ioEndW | ioChkR _ =>
    cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
    simp only [SimClock.prevStep] at hpc
    (try split_ifs at hpc) <;> subst hpc
    all_goals
      have hne_p := hne _ rfl
      simp only [SimClock.fwdBond] at hne_p
      simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
        simRightCell, simDetBwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first | omega | rfl
  | _ => simp [SimClock.group] at hgrp

private lemma simFramedWindow_detBwd_none_R_oi {M : WallLift} {τ : Bool} {w : ℕ} (_hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w) (hgrp : c.group = 2)
    (x : ℕ) (hx_lo : w + 2 ≤ x) (hx_hi : x < 2 * w + 1)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → x ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  set r := x - (w + 2) with hr_def
  have hr1 : x + 1 - (w + 2) = r + 1 := by omega
  have hr_lt : r + 1 < w := by omega
  simp only [simFramedWindow, show x ≠ 0 by omega, show ¬ (x ≤ w) by omega,
    show x ≠ w + 1 by omega, show x ≤ 2 * w + 1 by omega,
    show ¬ (x + 1 = 0) by omega, show ¬ (x + 1 ≤ w) by omega,
    show ¬ (x + 1 = w + 1) by omega, show x + 1 ≤ 2 * w + 1 by omega, ↓reduceIte, ← hr_def, hr1]
  generalize hpc : c.prevStep w = pc at hne
  cases c with
  | oiGo _ | oiPickL _ _ | oiAtL _ | oiToRL _ _ | oiWToR _ | oiToRR _ _
  | oiPair _ | oiRetLR _ _ | oiWToL _ | oiRetLL _ _ | oiDoneL _ _
  | oiEndGo | oiEndW =>
    cases τ <;> simp only [SimClock.valid, reduceCtorEq, false_and] at hc
    simp only [SimClock.prevStep] at hpc
    (try split_ifs at hpc) <;> subst hpc
    all_goals
      have hne_p := hne _ rfl
      simp only [SimClock.fwdBond] at hne_p
      simp only [SimClock.b, show r < w by omega, hr_lt, ↓reduceIte,
        simRightCell, simDetBwd, Option.map_eq_none_iff]
      (try split_ifs) <;> first | omega | rfl
  | _ => simp [SimClock.group] at hgrp

private lemma simFramedWindow_detBwd_none_end {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) {c : SimClock} (hc : c.valid τ w) (hb : c.b w = w)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → 2 * w + 1 ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c (2 * w + 1),
                 simFramedWindow τ w SL SR wL c (2 * w + 2)) = none := by
  simp only [simFramedWindow, show 2 * w + 1 ≠ 0 by omega, show ¬ (2 * w + 1 ≤ w) by omega,
    show 2 * w + 1 ≠ w + 1 by omega, le_refl,
    show ¬ (2 * w + 2 = 0) by omega, show ¬ (2 * w + 2 ≤ w) by omega,
    show ¬ (2 * w + 2 = w + 1) by omega, show ¬ (2 * w + 2 ≤ 2 * w + 1) by omega,
    show 2 * w + 1 - (w + 2) = w - 1 by omega, hb, show w - 1 < w by omega, ↓reduceIte,
    simDetBwd, Option.map_eq_none_iff]
  refine simDetBwdBW_rest_eq_none ?_ ?_
  · intro p u h; cases c with
    | p1bRet d =>
      simp only [SimClock.valid] at hc
      by_cases hd0 : d = 0
      · subst hd0
        have hp := hne (.p1bOut (w - 1)) (by simp [SimClock.prevStep])
        simp only [SimClock.fwdBond] at hp; omega
      · simp [simRightCell, show ¬ (w - 1 < w - 1 - d) by omega, show w - 1 ≠ w - 1 - d by omega] at h
    | _ => simp [simRightCell, ite_eq_iff] at h
  · intro hτ a u h; subst hτ; cases c with
    | oiPair j =>
      rcases hc with ⟨_, hjw⟩
      by_cases hj0 : j = 0
      · subst hj0
        have hp := hne (.oiToRR 0 (w - 1 - 0)) (by simp [SimClock.prevStep])
        simp only [SimClock.fwdBond] at hp; omega
      · simp [simRightCell, show ¬ (w - 1 < w - 1 - j) by omega, show w - 1 ≠ w - 1 - j by omega] at h
    | ioPair _ => simp [SimClock.valid] at hc
    | _ => simp [simRightCell, ite_eq_iff] at h

/-- No `simDetBwd` rule fires on `simFramedWindow` at any interior bond other than `(prevStep c).fwdBond w`
    (assuming boundary bonds `x = 0` / `x = 2 * w + 1` are owned by wall `c`). -/
lemma simFramedWindow_detBwd_none_of_ne {M : WallLift} {τ : Bool} {w : ℕ} (hw : 1 ≤ w)
    (SL SR : ℕ → M.Sym) (wL : SimWall M) (hwL : wL.isLeftWall = true) (_hwL_tau : wL.tau = !τ)
    {c : SimClock} (hc : c.valid τ w)
    (x : ℕ) (hx_lt : x < 2 * w + 2)
    (hx0 : x = 0 → c.a w = w) (hxend : x = 2 * w + 1 → c.b w = w)
    (hne : ∀ c_prev : SimClock, c.prevStep w = some c_prev → x ≠ c_prev.fwdBond w) :
    simDetBwd M (simFramedWindow τ w SL SR wL c x,
                 simFramedWindow τ w SL SR wL c (x + 1)) = none := by
  by_cases h0 : x = 0
  · subst x; exact simFramedWindow_detBwd_none_0 hw SL SR wL hwL (hx0 rfl) hne
  · by_cases h1 : x < w
    · match hg : c.group with
      | ⟨0, _⟩ => exact simFramedWindow_detBwd_none_L_p1 hw SL SR wL hc hg x h0 h1 hne
      | ⟨1, _⟩ => exact simFramedWindow_detBwd_none_L_io hw SL SR wL hc hg x h0 h1 hne
      | ⟨2, _⟩ => exact simFramedWindow_detBwd_none_L_oi hw SL SR wL hc hg x h0 h1 hne
    · by_cases h2 : x = w
      · subst x; exact simFramedWindow_detBwd_none_W hw SL SR wL hc hne
      · by_cases h3 : x = w + 1
        · subst x; exact simFramedWindow_detBwd_none_WR hw SL SR wL hc hne
        · by_cases h4 : x < 2 * w + 1
          · match hg : c.group with
            | ⟨0, _⟩ => exact simFramedWindow_detBwd_none_R_p1 hw SL SR wL hc hg x (by omega) h4 hne
            | ⟨1, _⟩ => exact simFramedWindow_detBwd_none_R_io hw SL SR wL hc hg x (by omega) h4 hne
            | ⟨2, _⟩ => exact simFramedWindow_detBwd_none_R_oi hw SL SR wL hc hg x (by omega) h4 hne
          · have hxe : x = 2 * w + 1 := by omega
            subst hxe; exact simFramedWindow_detBwd_none_end hw SL SR wL hc (hxend rfl) hne

/-- Lift a single-wall `nextStep` transition onto `renderSimConfig w K u₀ S (updateSimClock ts m c')`! -/
lemma renderSimConfig_step_of_nextStep {M : WallLift} {w K : ℕ} (hw : 1 ≤ w) (u₀ : M.Sym)
    {S : Fin K → Fin w → M.Sym} (hok : StackOk w K S)
    {ts : Fin (K + 1) → SimClock} (hts : SimValidClocks w K ts)
    (m : Fin (K + 1)) {c' : SimClock}
    (hn : (ts m).nextStep (simWallTau m.val) w = some c')
    (hLfree : ∀ (hm0 : 0 < m.val), (ts ⟨m.val - 1, by omega⟩).b w + c'.a w ≤ w)
    (hRfree : ∀ (hm1 : m.val + 1 < K + 1), c'.b w + (ts ⟨m.val + 1, hm1⟩).a w ≤ w)
    (hcapL : m.val = 0 → c'.okAtLeftEnd)
    (hcapR : m.val = K → c'.okAtRightEnd)
    (i : Fin ((K + 2) * (w + 1) - 1)) (hi : i.val + 1 < (K + 2) * (w + 1) - 1)
    (hi_eq : i.val + 1 = m.val * (w + 1) + (ts m).fwdBond w) :
    SimValidClocks w K (updateSimClock ts m c') ∧
    simDetFwd M (renderSimConfig w K u₀ S ts i, renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩) =
      some (renderSimConfig w K u₀ S (updateSimClock ts m c') i,
            renderSimConfig w K u₀ S (updateSimClock ts m c') ⟨i.val + 1, hi⟩) ∧
    renderSimConfig w K u₀ S (updateSimClock ts m c') =
      fun k => if k = i then renderSimConfig w K u₀ S (updateSimClock ts m c') i
               else if k = ⟨i.val + 1, hi⟩ then renderSimConfig w K u₀ S (updateSimClock ts m c') ⟨i.val + 1, hi⟩
               else renderSimConfig w K u₀ S ts k := by
  rcases hts with ⟨hval, hnoov, hLcap, hRcap⟩
  have hval' : c'.valid (simWallTau m.val) w := simClock_nextStep_valid hw (hval m) hn
  have hts' : SimValidClocks w K (updateSimClock ts m c') := by
    refine ⟨fun m0 => ?_, fun m0 hm0 => ?_, ?_, ?_⟩
    · simp only [updateSimClock]; split_ifs with h; (subst h; exact hval'); exact hval m0
    · simp only [updateSimClock]
      by_cases h1 : m0 = m
      · subst h1
        have hne : (⟨m0.val + 1, hm0⟩ : Fin (K + 1)) ≠ m0 := by
          intro e; have := congr_arg Fin.val e; dsimp at this; omega
        simp only [↓reduceIte, hne]; exact hRfree hm0
      · by_cases h2 : (⟨m0.val + 1, hm0⟩ : Fin (K + 1)) = m
        · have hm0_pos : 0 < m.val := by rw [← h2]; dsimp; omega
          have hm0_eq : m0 = ⟨m.val - 1, by omega⟩ := Fin.ext (by have := congr_arg Fin.val h2; dsimp at this ⊢; omega)
          simp only [h1, h2, ↓reduceIte]; rw [hm0_eq]; exact hLfree hm0_pos
        · simp only [h1, h2, ↓reduceIte]; exact hnoov m0 hm0
    · simp only [updateSimClock]; split_ifs with h
      · exact hcapL (congr_arg Fin.val h.symm)
      · exact hLcap
    · simp only [updateSimClock]; split_ifs with h
      · exact hcapR (congr_arg Fin.val h.symm)
      · exact hRcap
  -- Build the flanking left wall `wL` (`simWallCell (m - 1)` when `m > 0` and `(ts (m - 1)).b = 0`, else `.rest (!τ)`)
  let wL : SimWall M :=
    if hm0 : 0 < m.val then
      if (ts ⟨m.val - 1, by omega⟩).b w = 0 then
        simWallCell (simWallTau (m.val - 1)) w (padSlot u₀ S (m.val - 1)) (padSlot u₀ S m.val) (ts ⟨m.val - 1, by omega⟩)
      else .rest (!(simWallTau m.val))
    else .rest (!(simWallTau m.val))
  have hwL : wL.isLeftWall = true := by
    dsimp only [wL]; split_ifs with hm0 hb0
    · exact simWallCell_isLeftWall_of_b_zero hw _ _ hb0
    · rfl
    · rfl
  have hwL_tau : wL.tau = !(simWallTau m.val) := by
    dsimp only [wL]; split_ifs with hm0 hb0
    · rw [simWallCell_tau _ _ _ _ _ (hval ⟨m.val - 1, by omega⟩)]
      simp only [simWallTau]
      have hmod : m.val % 2 = 0 ∨ m.val % 2 = 1 := by omega
      rcases hmod with h | h
      · simp [h, show (m.val - 1) % 2 = 1 by omega]
      · simp [h, show (m.val - 1) % 2 = 0 by omega]
    · rfl
    · rfl
  have hpair_m : (ts m).isPhase2 = true → PairStackOk w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) := by
    intro hp2
    have hm1 : 1 ≤ m.val := by
      by_contra h0; have hm0 : m = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hm0] at hp2; rw [SimClock.isPhase2_false_of_okAtLeftEnd hLcap] at hp2; cases hp2
    have hm2 : m.val < K := by
      by_contra hge; have hmK : m = ⟨K, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hmK] at hp2; rw [SimClock.isPhase2_false_of_okAtRightEnd hRcap] at hp2; cases hp2
    exact pairStackOk_of_stackOk u₀ hok hm1 hm2
  obtain ⟨hb_lt, hdet_win, hwin_other⟩ :=
    simFramedWindow_nextStep_spec hw (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1))
      wL hwL hwL_tau (hval m) hn hpair_m
  -- Helper: `renderSimConfig` agrees with `simFramedWindow` at sites belonging to wall `m`'s step!
  have hsite_win : ∀ (ts0 : Fin (K + 1) → SimClock) (c0 : SimClock),
      SimValidClocks w K ts0 → ts0 m = c0 →
      (∀ m' ≠ m, ts0 m' = ts m') →
      ∀ (k : Fin ((K + 2) * (w + 1) - 1)) (x : ℕ),
        k.val + 1 = m.val * (w + 1) + x →
        x ≤ 2 * w + 2 →
        (x = 0 → ∀ (hm0 : 0 < m.val), (ts ⟨m.val - 1, by omega⟩).b w = 0) →
        (x = 2 * w + 2 → ∀ (hm1 : m.val + 1 < K + 1), ts ⟨m.val + 1, hm1⟩ = .rest) →
        (1 ≤ x ∧ x ≤ w → ∀ (hm0 : 0 < m.val), ¬ (x - 1 < (ts ⟨m.val - 1, by omega⟩).b w)) →
        (w + 2 ≤ x ∧ x ≤ 2 * w + 1 → ∀ (hm1 : m.val + 1 < K + 1), ¬ (w - (x - (w + 2)) ≤ (ts ⟨m.val + 1, hm1⟩).a w)) →
        renderSimConfig w K u₀ S ts0 k =
          simFramedWindow (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) wL c0 x := by
    intro ts0 c0 hts0 hts0_m hts0_oth k x hkx hxle hx0 hx2w hfreeL hfreeR
    by_cases h0 : x = 0
    · subst h0
      have hm0 : 0 < m.val := by
        by_contra h
        have hm_eq : m.val = 0 := by omega
        rw [hm_eq] at hkx; simp at hkx
      have hkeq : k.val = (m.val - 1) * (w + 1) + w := by
        have : m.val * (w + 1) = (m.val - 1) * (w + 1) + (w + 1) := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      obtain ⟨hd, hm⟩ := sim_div_mod_site w (m.val - 1) w (by omega)
      rw [← hkeq] at hd hm
      have hne_prev : (⟨m.val - 1, by omega⟩ : Fin (K + 1)) ≠ m := by
        intro e; have := congr_arg Fin.val e; dsimp at this; omega
      have hb0 := hx0 rfl hm0
      simp only [renderSimConfig, hd, hm, show m.val - 1 < K + 1 by omega, ↓reduceIte, ↓reduceDIte,
        hts0_oth _ hne_prev, simFramedWindow, wL, hm0, hb0, show m.val - 1 + 1 = m.val by omega]
    · by_cases h1 : x ≤ w
      · have hkeq : k.val = m.val * (w + 1) + (x - 1) := by omega
        obtain ⟨hd, hm⟩ := sim_div_mod_site w m.val (x - 1) (by omega)
        rw [← hkeq] at hd hm
        simp only [renderSimConfig, hd, hm, show x - 1 ≠ w by omega, ↓reduceIte,
          simFramedWindow, h0, h1, simLPar_wallTau, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S m.val)]
        congr 1; unfold renderSimBody
        by_cases hm0 : 0 < m.val
        · have hne_prev : (⟨m.val - 1, by omega⟩ : Fin (K + 1)) ≠ m := by
            intro e; have := congr_arg Fin.val e; dsimp at this; omega
          have hnb := hfreeL ⟨by omega, h1⟩ hm0
          simp only [hm0, show m.val - 1 < K + 1 by omega, hts0_oth _ hne_prev, hnb, m.isLt,
            hts0_m, ↓reduceDIte, ↓reduceIte]
        · simp only [hm0, m.isLt, hts0_m, ↓reduceDIte]
      · by_cases h2 : x = w + 1
        · subst h2
          have hkeq : k.val = m.val * (w + 1) + w := by omega
          obtain ⟨hd, hm⟩ := sim_div_mod_site w m.val w (by omega)
          rw [← hkeq] at hd hm
          simp only [renderSimConfig, hd, hm, m.isLt, ↓reduceIte, ↓reduceDIte, hts0_m,
            simFramedWindow, h0, h1]
        · by_cases h3 : x ≤ 2 * w + 1
          · have hkeq : k.val = (m.val + 1) * (w + 1) + (x - (w + 2)) := by
              have : (m.val + 1) * (w + 1) = m.val * (w + 1) + w + 1 := by ring
              omega
            obtain ⟨hd, hm⟩ := sim_div_mod_site w (m.val + 1) (x - (w + 2)) (by omega)
            rw [← hkeq] at hd hm
            simp only [renderSimConfig, hd, hm, show x - (w + 2) ≠ w by omega, ↓reduceIte,
              simFramedWindow, h0, h1, h2, h3, simRPar_wallTau, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S (m.val + 1))]
            congr 1; unfold renderSimBody
            have hpos1 : 0 < m.val + 1 := by omega
            simp only [hpos1, Nat.add_sub_cancel, m.isLt, ↓reduceDIte, Fin.eta, hts0_m]
            by_cases hrb : x - (w + 2) < c0.b w
            · simp only [hrb, ↓reduceIte]
            · simp only [hrb, ↓reduceIte]
              by_cases hm1 : m.val + 1 < K + 1
              · have hne_next : (⟨m.val + 1, hm1⟩ : Fin (K + 1)) ≠ m := by
                  intro e; have := congr_arg Fin.val e; dsimp at this; omega
                have hna := hfreeR ⟨by omega, h3⟩ hm1
                simp only [hm1, ↓reduceDIte, hts0_oth _ hne_next, hna, ↓reduceIte]
              · simp only [hm1, ↓reduceDIte]
          · have hx_end : x = 2 * w + 2 := by omega
            subst hx_end
            have hm1 : m.val + 1 < K + 1 := by
              have hklt := k.isLt
              have hle : (m.val + 2) * (w + 1) < (K + 2) * (w + 1) := by
                have h1 : (m.val + 2) * (w + 1) = m.val * (w + 1) + (2 * w + 2) := by ring
                have h2 : (K + 2) * (w + 1) - 1 < (K + 2) * (w + 1) := by
                  have : 0 < (K + 2) * (w + 1) := Nat.mul_pos (by omega) (by omega)
                  omega
                omega
              have hlt : m.val + 2 < K + 2 := lt_of_mul_lt_mul_right hle (Nat.zero_le _)
              omega
            have hkeq : k.val = (m.val + 1) * (w + 1) + w := by
              have : (m.val + 1) * (w + 1) = m.val * (w + 1) + w + 1 := by ring
              omega
            obtain ⟨hd, hm⟩ := sim_div_mod_site w (m.val + 1) w (by omega)
            rw [← hkeq] at hd hm
            have hne_next : (⟨m.val + 1, hm1⟩ : Fin (K + 1)) ≠ m := by
              intro e; have := congr_arg Fin.val e; dsimp at this; omega
            have hrest := hx2w rfl hm1
            have htau : simWallTau (m.val + 1) = !(simWallTau m.val) := by
              simp only [simWallTau]
              have hmod : m.val % 2 = 0 ∨ m.val % 2 = 1 := by omega
              rcases hmod with h | h <;> simp [h, Nat.add_mod]
            simp only [renderSimConfig, hd, hm, hm1, ↓reduceIte, ↓reduceDIte, hts0_oth _ hne_next,
              hrest, simWallCell, htau, simFramedWindow, h0, h1, h2, h3]
  -- Check bond `(i, i + 1)` matches `(fwdBond, fwdBond + 1)` of `simFramedWindow`!
  have hbond_b0 : (ts m).fwdBond w = 0 → ∀ (hm0 : 0 < m.val), (ts ⟨m.val - 1, by omega⟩).b w = 0 := by
    intro hb0 hm0
    have hca : (ts m).a w = w := by
      have hm_val := hval m
      cases htsm : ts m <;> rw [htsm] at hb0 hn hm_val <;>
        simp [SimClock.fwdBond, SimClock.a, SimClock.valid] at hb0 hm_val ⊢ <;> omega
    have hov := hnoov ⟨m.val - 1, by omega⟩ (by dsimp; omega)
    have hfin : (⟨(⟨m.val - 1, by omega⟩ : Fin (K + 1)).val + 1, by dsimp; omega⟩ : Fin (K + 1)) = m :=
      Fin.ext (by dsimp; omega)
    rw [hfin, hca] at hov; omega
  have hbond_end : (ts m).fwdBond w + 1 = 2 * w + 2 → ∀ (hm1 : m.val + 1 < K + 1), ts ⟨m.val + 1, hm1⟩ = .rest := by
    intro hbe hm1
    have hcb : (ts m).b w = w := by
      have hm_val := hval m
      cases htsm : ts m <;> rw [htsm] at hbe hn hm_val <;>
        simp [SimClock.fwdBond, SimClock.b, SimClock.valid] at hbe hm_val ⊢ <;> omega
    have hov := hnoov m hm1
    rw [hcb] at hov
    exact simClock_eq_rest_of_a_zero hw (by omega)
  have hfreeL_b : ∀ x, (x = (ts m).fwdBond w ∨ x = (ts m).fwdBond w + 1) →
      1 ≤ x ∧ x ≤ w → ∀ (hm0 : 0 < m.val), ¬ (x - 1 < (ts ⟨m.val - 1, by omega⟩).b w) := by
    intro x hx hxr hm0
    have h1 := hLfree hm0
    have hca : w - (x - 1) ≤ c'.a w := by
      have hm_val := hval m
      cases htsm : ts m <;> rw [htsm] at hx hn hm_val <;>
        simp only [SimClock.nextStep, SimClock.fwdBond, SimClock.valid] at hx hn hm_val <;>
        (try split_ifs at hn) <;> cases hn <;> simp only [SimClock.a] <;> omega
    omega
  have hfreeR_b : ∀ x, (x = (ts m).fwdBond w ∨ x = (ts m).fwdBond w + 1) →
      w + 2 ≤ x ∧ x ≤ 2 * w + 1 → ∀ (hm1 : m.val + 1 < K + 1),
      ¬ (w - (x - (w + 2)) ≤ (ts ⟨m.val + 1, hm1⟩).a w) := by
    intro x hx hxr hm1
    have h1 := hRfree hm1
    have hcb : x - (w + 2) < c'.b w := by
      have hm_val := hval m
      cases htsm : ts m <;> rw [htsm] at hx hn hm_val <;>
        simp only [SimClock.nextStep, SimClock.fwdBond, SimClock.valid] at hx hn hm_val <;>
        (try split_ifs at hn) <;> cases hn <;> simp only [SimClock.b] <;> omega
    omega
  have hi_ts : renderSimConfig w K u₀ S ts i =
      simFramedWindow (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) wL (ts m) ((ts m).fwdBond w) :=
    hsite_win ts (ts m) ⟨hval, hnoov, hLcap, hRcap⟩ rfl (fun _ _ => rfl) i ((ts m).fwdBond w)
      hi_eq (by omega) hbond_b0 (fun h _ => by omega) (hfreeL_b _ (Or.inl rfl)) (hfreeR_b _ (Or.inl rfl))
  have hi1_ts : renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
      simFramedWindow (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) wL (ts m) ((ts m).fwdBond w + 1) :=
    hsite_win ts (ts m) ⟨hval, hnoov, hLcap, hRcap⟩ rfl (fun _ _ => rfl) ⟨i.val + 1, hi⟩ ((ts m).fwdBond w + 1)
      (by dsimp only; omega) (by omega) (fun h _ => by omega) hbond_end (hfreeL_b _ (Or.inr rfl)) (hfreeR_b _ (Or.inr rfl))
  have hi_ts' : renderSimConfig w K u₀ S (updateSimClock ts m c') i =
      simFramedWindow (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) wL c' ((ts m).fwdBond w) :=
    hsite_win (updateSimClock ts m c') c' hts' (by simp [updateSimClock])
      (fun m' hm' => by simp [updateSimClock, hm']) i ((ts m).fwdBond w)
      hi_eq (by omega) hbond_b0 (fun h _ => by omega) (hfreeL_b _ (Or.inl rfl)) (hfreeR_b _ (Or.inl rfl))
  have hi1_ts' : renderSimConfig w K u₀ S (updateSimClock ts m c') ⟨i.val + 1, hi⟩ =
      simFramedWindow (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) wL c' ((ts m).fwdBond w + 1) :=
    hsite_win (updateSimClock ts m c') c' hts' (by simp [updateSimClock])
      (fun m' hm' => by simp [updateSimClock, hm']) ⟨i.val + 1, hi⟩ ((ts m).fwdBond w + 1)
      (by dsimp only; omega) (by omega) (fun h _ => by omega) hbond_end (hfreeL_b _ (Or.inr rfl)) (hfreeR_b _ (Or.inr rfl))
  refine ⟨hts', by rw [hi_ts, hi1_ts, hi_ts', hi1_ts']; exact hdet_win, ?_⟩
  -- For every site `k ∉ {i, i + 1}`, `renderSimConfig (updateSimClock ts m c') k = renderSimConfig ts k`!
  funext k
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · let sk := k.val / (w + 1)
    let rk := k.val % (w + 1)
    have hrk_lt : rk < w + 1 := Nat.mod_lt _ (by omega)
    have hdm : (w + 1) * sk + rk = k.val := Nat.div_add_mod k.val (w + 1)
    by_cases hrkw : rk = w
    · simp only [renderSimConfig, show k.val / (w + 1) = sk from rfl,
        show k.val % (w + 1) = rk from rfl, hrkw, ↓reduceIte]
      split_ifs with hsk
      · by_cases hskm : (⟨sk, hsk⟩ : Fin (K + 1)) = m
        · subst hskm
          dsimp only at hi_eq
          have hkx : k.val + 1 = sk * (w + 1) + (w + 1) := by rw [← hdm, hrkw]; ring
          have hx_ne1 : w + 1 ≠ (ts ⟨sk, hsk⟩).fwdBond w := fun e => h1 (Fin.ext (by omega))
          have hx_ne2 : w + 1 ≠ (ts ⟨sk, hsk⟩).fwdBond w + 1 := fun e => h2 (Fin.ext (by dsimp only; omega))
          have hwo := hwin_other (w + 1) hx_ne1 hx_ne2
          simp only [simFramedWindow, show w + 1 ≠ 0 by omega, show ¬ (w + 1 ≤ w) by omega, ↓reduceIte] at hwo
          simp only [updateSimClock, ↓reduceIte]; exact hwo
        · simp [updateSimClock, hskm]
      · rfl
    · have hrk_w : rk < w := by omega
      simp only [renderSimConfig, show k.val / (w + 1) = sk from rfl,
        show k.val % (w + 1) = rk from rfl, hrkw, ↓reduceIte]
      congr 1
      by_cases hskm : sk = m.val
      · -- Segment `m`: check left-wall `m - 1` (unchanged!) vs wall `m`!
        have hkx : k.val + 1 = m.val * (w + 1) + (rk + 1) := by rw [← hdm, hskm]; ring
        have hx_ne1 : rk + 1 ≠ (ts m).fwdBond w := fun e => h1 (Fin.ext (by omega))
        have hx_ne2 : rk + 1 ≠ (ts m).fwdBond w + 1 := fun e => h2 (Fin.ext (by dsimp only; omega))
        have hwo := hwin_other (rk + 1) hx_ne1 hx_ne2
        simp only [simFramedWindow, show rk + 1 ≠ 0 by omega, show rk + 1 ≤ w by omega,
          ↓reduceIte, Nat.add_sub_cancel, simLPar_wallTau, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S m.val)] at hwo
        have hwo_b := Sum.inr.inj hwo
        unfold renderSimBody
        by_cases hs0 : 0 < sk
        · have hs1 : sk - 1 < K + 1 := by omega
          have hne_prev : (⟨sk - 1, hs1⟩ : Fin (K + 1)) ≠ m := by
            intro e; have := congr_arg Fin.val e; dsimp at this; omega
          have hfin_m : (⟨sk, by omega⟩ : Fin (K + 1)) = m := Fin.ext hskm
          simp only [hs0, hs1, show sk < K + 1 by omega, ↓reduceDIte, updateSimClock, hne_prev, ↓reduceIte]
          by_cases hrb : rk < (ts ⟨sk - 1, hs1⟩).b w
          · simp only [hrb, ↓reduceIte]
          · simp only [hrb, hfin_m, ↓reduceIte]
            simp only [hskm]
            exact hwo_b
        · simp only [hs0, ↓reduceDIte]
          simp only [hskm, m.isLt, Fin.eta, updateSimClock, ↓reduceIte]
          exact hwo_b
      · by_cases hskm1 : sk = m.val + 1
        · -- Segment `m + 1`: check wall `m` vs right-wall `m + 1` (unchanged!)
          have hkx : k.val + 1 = m.val * (w + 1) + (w + 2 + rk) := by
            have : (w + 1) * (m.val + 1) = m.val * (w + 1) + w + 1 := by ring
            rw [← hdm, hskm1]; omega
          have hx_ne1 : w + 2 + rk ≠ (ts m).fwdBond w := fun e => h1 (Fin.ext (by omega))
          have hx_ne2 : w + 2 + rk ≠ (ts m).fwdBond w + 1 := fun e => h2 (Fin.ext (by dsimp only; omega))
          have hwo := hwin_other (w + 2 + rk) hx_ne1 hx_ne2
          simp only [simFramedWindow, show w + 2 + rk ≠ 0 by omega, show ¬ (w + 2 + rk ≤ w) by omega,
            show ¬ (w + 2 + rk = w + 1) by omega, show w + 2 + rk ≤ 2 * w + 1 by omega,
            ↓reduceIte, show w + 2 + rk - (w + 2) = rk by omega, simRPar_wallTau, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S (m.val + 1))] at hwo
          have hwo_b := Sum.inr.inj hwo
          have hs0 : 0 < sk := by omega
          have hs1 : sk - 1 < K + 1 := by omega
          have hfin_m : (⟨sk - 1, hs1⟩ : Fin (K + 1)) = m := Fin.ext (by dsimp; omega)
          have hrb_iff : rk < c'.b w ↔ rk < (ts m).b w := by
            by_cases h1b : rk < c'.b w <;> by_cases h2b : rk < (ts m).b w
            · exact iff_of_true h1b h2b
            · exfalso
              simp only [h1b, h2b, ↓reduceIte] at hwo_b
              cases hc' : c' <;> rw [hc'] at h1b hwo_b <;> simp [SimClock.b, simRightCell] at h1b hwo_b
              all_goals split_ifs at hwo_b
            · exfalso
              simp only [h1b, h2b, ↓reduceIte] at hwo_b
              cases htsm : ts m <;> rw [htsm] at h2b hwo_b <;> simp [SimClock.b, simRightCell] at h2b hwo_b
              all_goals split_ifs at hwo_b
            · exact iff_of_false h1b h2b
          unfold renderSimBody
          simp only [hs0, hs1, ↓reduceDIte, updateSimClock, hfin_m, ↓reduceIte]
          by_cases hrb : rk < (ts m).b w
          · have hrb' : rk < c'.b w := hrb_iff.mpr hrb
            simp only [hrb, hrb', ↓reduceIte] at hwo_b ⊢
            simpa [show sk - 1 = m.val by omega, hskm1] using hwo_b
          · have hrb' : ¬ (rk < c'.b w) := fun h => hrb (hrb_iff.mp h)
            simp only [hrb, hrb', ↓reduceIte]
            by_cases hsk : sk < K + 1
            · have hne_next : (⟨sk, hsk⟩ : Fin (K + 1)) ≠ m := by
                intro e; have := congr_arg Fin.val e; dsimp at this; omega
              simp [hsk, hne_next]
            · simp [hsk]
        · -- Segment `sk ∉ {m, m + 1}`: completely untouched by `updateSimClock ts m c'`!
          unfold renderSimBody
          by_cases hs0 : 0 < sk
          · by_cases hs1 : sk - 1 < K + 1
            · have hne1 : (⟨sk - 1, hs1⟩ : Fin (K + 1)) ≠ m := by
                intro e; have := congr_arg Fin.val e; dsimp at this; omega
              by_cases hsk : sk < K + 1
              · have hne2 : (⟨sk, hsk⟩ : Fin (K + 1)) ≠ m := by
                  intro e; have := congr_arg Fin.val e; dsimp at this; omega
                simp [hs0, hs1, hsk, updateSimClock, hne1, hne2]
              · simp [hs0, hs1, hsk, updateSimClock, hne1]
            · simp [hs0, hs1]
          · by_cases hsk : sk < K + 1
            · have hne2 : (⟨sk, hsk⟩ : Fin (K + 1)) ≠ m := by
                intro e; have := congr_arg Fin.val e; dsimp at this; omega
              simp [hs0, hsk, updateSimClock, hne2]
            · simp [hs0, hsk]

/-- **Master Deterministic Forward Dispatch**: any `simDetFwd` firing at bond `(i, i + 1)` of
    `renderSimConfig w K u₀ S ts` updates a unique wall `m` to `nextStep (ts m)`. -/
theorem renderSimConfig_detFwd_step {M : WallLift} {w K : ℕ} (hw : 1 ≤ w) (u₀ : M.Sym)
    {S : Fin K → Fin w → M.Sym} (hok : StackOk w K S)
    {ts : Fin (K + 1) → SimClock} (hts : SimValidClocks w K ts)
    (i : Fin ((K + 2) * (w + 1) - 1)) (hi : i.val + 1 < (K + 2) * (w + 1) - 1)
    (p q : SimSym M)
    (hdet : simDetFwd M (renderSimConfig w K u₀ S ts i,
                         renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩) = some (p, q)) :
    ∃ ts' : Fin (K + 1) → SimClock,
      SimValidClocks w K ts' ∧
      renderSimConfig w K u₀ S ts' =
        fun k => if k = i then p else if k = ⟨i.val + 1, hi⟩ then q else renderSimConfig w K u₀ S ts k := by
  -- Helper: once we identify wall `m` whose `simFramedWindow` matches `(z i, z (i + 1))` at `x`,
  -- `simFramedWindow_detFwd_none_of_ne` pins `x = (ts m).fwdBond w` and `c' = (ts m).nextStep`!
  rcases hts with ⟨hval, hnoov, hLcap, hRcap⟩
  have hts_full : SimValidClocks w K ts := ⟨hval, hnoov, hLcap, hRcap⟩
  have hdispatch_wall : ∀ (m : Fin (K + 1)) (x : ℕ),
      x < 2 * w + 2 →
      i.val + 1 = m.val * (w + 1) + x →
      (x = 0 → (ts m).a w = w ∧ 0 < m.val) →
      (x = 2 * w + 1 → (ts m).b w = w ∧ m.val + 1 < K + 1) →
      (∀ (wL : SimWall M), wL.isLeftWall = true → wL.tau = !(simWallTau m.val) →
        renderSimConfig w K u₀ S ts i =
          simFramedWindow (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) wL (ts m) x ∧
        renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
          simFramedWindow (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) wL (ts m) (x + 1)) →
      (∀ (hm0 : 0 < m.val), ∀ c', (ts m).nextStep (simWallTau m.val) w = some c' → x = (ts m).fwdBond w →
        (ts ⟨m.val - 1, by omega⟩).b w + c'.a w ≤ w) →
      (∀ (hm1 : m.val + 1 < K + 1), ∀ c', (ts m).nextStep (simWallTau m.val) w = some c' → x = (ts m).fwdBond w →
        c'.b w + (ts ⟨m.val + 1, hm1⟩).a w ≤ w) →
      ∃ ts', SimValidClocks w K ts' ∧
        renderSimConfig w K u₀ S ts' =
          fun k => if k = i then p else if k = ⟨i.val + 1, hi⟩ then q else renderSimConfig w K u₀ S ts k := by
    intro m x hx_lt hix hx0 hxend hwin hLfr hRfr
    have ⟨hwi, hwi1⟩ := hwin (.rest (!(simWallTau m.val))) rfl rfl
    rw [hwi, hwi1] at hdet
    have hnx_ex : ∃ c', (ts m).nextStep (simWallTau m.val) w = some c' ∧ x = (ts m).fwdBond w := by
      by_contra hno
      have hne : (ts m).nextStep (simWallTau m.val) w = none ∨ x ≠ (ts m).fwdBond w := by
        cases hn : (ts m).nextStep (simWallTau m.val) w with
        | none => exact Or.inl rfl
        | some c' => right; intro heq; exact hno ⟨c', hn, heq⟩
      have hnone := simFramedWindow_detFwd_none_of_ne hw (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1))
        (.rest (!(simWallTau m.val))) rfl rfl (hval m) x hx_lt (fun h => (hx0 h).1) (fun h => (hxend h).1) hne
      rw [hnone] at hdet; cases hdet
    rcases hnx_ex with ⟨c', hn, hxb⟩
    have hcapL : m.val = 0 → c'.okAtLeftEnd := by
      intro hm0
      have h0 : m = ⟨0, by omega⟩ := Fin.ext hm0
      rw [h0] at hn hxb; rw [hxb] at hx0
      cases hts0 : ts ⟨0, by omega⟩ <;> rw [hts0] at hLcap hn <;>
        simp [SimClock.okAtLeftEnd, SimClock.nextStep] at hLcap hn
      · subst hn; trivial
      · split_ifs at hn <;> cases hn
        · trivial
        · exfalso
          have hm0_val := hval ⟨0, by omega⟩; rw [hts0] at hm0_val; simp [SimClock.valid] at hm0_val
          have := (hx0 (by rw [hts0]; simp [SimClock.fwdBond]; omega)).2; omega
    have hcapR : m.val = K → c'.okAtRightEnd := by
      intro hmK
      have hK : m = ⟨K, by omega⟩ := Fin.ext hmK
      rw [hK] at hn hxb; rw [hxb] at hxend
      cases htsK : ts ⟨K, by omega⟩ <;> rw [htsK] at hRcap hn <;>
        simp [SimClock.okAtRightEnd, SimClock.nextStep] at hRcap hn
      · subst hn; trivial
      · split_ifs at hn <;> cases hn <;> trivial
      · split_ifs at hn <;> cases hn <;> trivial
      · subst hn; trivial
      · split_ifs at hn <;> cases hn
        · trivial
        · exfalso
          have hmK_val := hval ⟨K, by omega⟩; rw [htsK] at hmK_val; simp [SimClock.valid] at hmK_val
          have := (hxend (by rw [htsK]; simp [SimClock.fwdBond]; omega)).2; omega
    obtain ⟨hts', hdet', hupd⟩ := renderSimConfig_step_of_nextStep hw u₀ hok hts_full m hn
      (fun hm0 => hLfr hm0 c' hn hxb) (fun hm1 => hRfr hm1 c' hn hxb) hcapL hcapR i hi (by omega)
    rw [hwi, hwi1] at hdet'
    rw [hdet] at hdet'
    obtain ⟨hp_eq, hq_eq⟩ := Prod.mk.inj (Option.some.inj hdet')
    rw [← hp_eq, ← hq_eq] at hupd
    exact ⟨updateSimClock ts m c', hts', hupd⟩
  -- Split on the 3 geometric bond classes `(s, r)` of `i`!
  obtain ⟨s, hs_def⟩ : ∃ s, i.val / (w + 1) = s := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r, i.val % (w + 1) = r := ⟨_, rfl⟩
  have hr_lt : r < w + 1 := by rw [← hr_def]; exact Nat.mod_lt _ (by omega)
  have hi_dm : s * (w + 1) + r = i.val := by
    rw [← hs_def, ← hr_def, mul_comm]; exact Nat.div_add_mod i.val (w + 1)
  have hs_le : s ≤ K + 1 := by
    have h1 : i.val < (w + 1) * (K + 2) :=
      Nat.lt_of_lt_of_eq (lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) (mul_comm _ _)
    have h2 : s < K + 2 := by rw [← hs_def]; exact Nat.div_lt_of_lt_mul h1
    omega
  by_cases hrw : r = w
  · -- Bond `(wall s, seg (s + 1) offset 0)`: either wall `s` (`x = w + 1`) or wall `s + 1` (`x = 0`)!
    have hs_lt : s < K + 1 := by
      by_contra hge; have hse : s = K + 1 := by omega
      have hmul : (K + 2) * (w + 1) = (K + 1) * (w + 1) + w + 1 := by ring
      rw [hse] at hi_dm; have := i.isLt; omega
    have hdiv1 : (i.val + 1) / (w + 1) = s + 1 := by
      have heq : i.val + 1 = (s + 1) * (w + 1) + 0 := by rw [← hi_dm, hrw]; ring
      rw [heq]; exact (sim_div_mod_site w (s + 1) 0 (by omega)).1
    have hmod1 : (i.val + 1) % (w + 1) = 0 := by
      have heq : i.val + 1 = (s + 1) * (w + 1) + 0 := by rw [← hi_dm, hrw]; ring
      rw [heq]; exact (sim_div_mod_site w (s + 1) 0 (by omega)).2
    by_cases hown_next : ∃ hs1 : s + 1 < K + 1, (ts ⟨s + 1, hs1⟩).a w = w
    · -- Wall `s + 1` owns offset `0` (so wall `s` has `b = 0` -> `isLeftWall`!) -> dispatch to wall `s + 1`, `x = 0`!
      rcases hown_next with ⟨hs1, ha_w⟩
      have hb0 : (ts ⟨s, hs_lt⟩).b w = 0 := by
        have hov := hnoov ⟨s, hs_lt⟩ hs1; rw [ha_w] at hov; omega
      have hlw := simWallCell_isLeftWall_of_b_zero (τ := simWallTau s) hw (padSlot u₀ S s) (padSlot u₀ S (s + 1)) hb0
      have htau : (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩)).tau =
          !(simWallTau (s + 1)) := by
        rw [simWallCell_tau _ _ _ _ _ (hval ⟨s, hs_lt⟩)]
        simp only [simWallTau]
        have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
        rcases hmod with h | h <;> simp [h, Nat.add_mod]
      -- Note: at `x = 0`, `simDetFwd (wL, b)` depends ONLY on `wL.isLeftWall` & `wL.tau`, AND returns `(wL, b')`!
      have hzi : renderSimConfig w K u₀ S ts i =
          Sum.inl (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩)) := by
        simp only [renderSimConfig, hs_def, hr_def, hrw, hs_lt, ↓reduceIte, ↓reduceDIte]
      have hzi1 : renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
          Sum.inr (simLeftCell (simWallTau (s + 1)) w (padSlot u₀ S (s + 1)) (padSlot u₀ S (s + 2)) (ts ⟨s + 1, hs1⟩) 0) := by
        simp only [renderSimConfig, hdiv1, hmod1, show 0 ≠ w by omega, ↓reduceIte,
          renderSimBody, Nat.succ_pos s, Nat.add_sub_cancel, hs_lt, ↓reduceDIte,
          hb0, Nat.not_lt_zero, hs1, ha_w, show w - 0 ≤ w by omega]
      -- Check `simFramedWindow` with `wL := simWallCell s` directly!
      have hnx_ex : ∃ c', (ts ⟨s + 1, hs1⟩).nextStep (simWallTau (s + 1)) w = some c' ∧ 0 = (ts ⟨s + 1, hs1⟩).fwdBond w := by
        by_contra hno
        have hne : (ts ⟨s + 1, hs1⟩).nextStep (simWallTau (s + 1)) w = none ∨ 0 ≠ (ts ⟨s + 1, hs1⟩).fwdBond w := by
          cases hn : (ts ⟨s + 1, hs1⟩).nextStep (simWallTau (s + 1)) w with
          | none => exact Or.inl rfl
          | some c' => right; intro heq; exact hno ⟨c', hn, heq⟩
        have hnone := simFramedWindow_detFwd_none_of_ne hw (padSlot u₀ S (s + 1)) (padSlot u₀ S (s + 2))
          (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩))
          hlw htau (hval ⟨s + 1, hs1⟩) 0 (by omega) (fun _ => ha_w) (fun h => by omega) hne
        simp only [simFramedWindow, ↓reduceIte, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ w by omega,
          ha_w, show w - (0 + 1 - 1) ≤ w by omega, Nat.add_sub_cancel] at hnone
        rw [hzi, hzi1] at hdet; rw [hnone] at hdet; cases hdet
      rcases hnx_ex with ⟨c', hn, hxb⟩
      have hc'a : c'.a w = w := by
        cases hts1 : ts ⟨s + 1, hs1⟩ <;> rw [hts1] at hxb hn ha_w <;>
          simp [SimClock.fwdBond, SimClock.nextStep, SimClock.a] at hxb hn ha_w
        all_goals ((try split_ifs at hn) <;> cases hn <;> simp [SimClock.a])
        all_goals omega
      have hc'b : c'.b w = (ts ⟨s + 1, hs1⟩).b w := by
        cases hts1 : ts ⟨s + 1, hs1⟩ <;> rw [hts1] at hxb hn ha_w <;>
          simp [SimClock.fwdBond, SimClock.nextStep] at hxb hn ha_w
        all_goals ((try split_ifs at hn) <;> cases hn <;> simp [SimClock.b] <;> omega)
      have hcapR : s + 1 = K → c'.okAtRightEnd := by
        intro hK
        have hfinK : (⟨s + 1, hs1⟩ : Fin (K + 1)) = ⟨K, by omega⟩ := Fin.ext hK
        rw [hfinK] at hn hxb
        cases htsK : ts ⟨K, by omega⟩ <;> rw [htsK] at hRcap hn hxb <;>
          simp [SimClock.okAtRightEnd, SimClock.nextStep, SimClock.fwdBond] at hRcap hn hxb
        all_goals ((try split_ifs at hn) <;> cases hn <;> first | trivial | omega)
      obtain ⟨hts', hdet', hupd⟩ := renderSimConfig_step_of_nextStep hw u₀ hok hts_full ⟨s + 1, hs1⟩ hn
        (fun _ => by simp only [Nat.add_sub_cancel, show (⟨s, by omega⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ from rfl, hb0, hc'a]; omega)
        (fun hm1 => by rw [hc'b]; exact hnoov ⟨s + 1, hs1⟩ hm1)
        (fun h0 => by dsimp only at h0; omega) hcapR i hi (by dsimp only; rw [← hxb, ← hi_dm, hrw]; ring)
      rw [hdet] at hdet'
      obtain ⟨hp_eq, hq_eq⟩ := Prod.mk.inj (Option.some.inj hdet')
      rw [← hp_eq, ← hq_eq] at hupd
      exact ⟨updateSimClock ts ⟨s + 1, hs1⟩ c', hts', hupd⟩
    · -- Offset `0` of segment `s + 1` is NOT owned by wall `s + 1` -> dispatch to wall `s`, `x = w + 1`!
      have hna_next : ∀ hs1 : s + 1 < K + 1, ¬ (w - 0 ≤ (ts ⟨s + 1, hs1⟩).a w) := by
        intro hs1 hge; apply hown_next
        exact ⟨hs1, le_antisymm ((ts ⟨s + 1, hs1⟩).a_le (hval ⟨s + 1, hs1⟩)) (by omega)⟩
      refine hdispatch_wall ⟨s, hs_lt⟩ (w + 1) (by omega) (by dsimp only; rw [← hi_dm, hrw]; ring)
        (fun h => by omega) (fun h => by omega) ?_ ?_ ?_
      · intro wL _ _
        refine ⟨?_, ?_⟩
        · simp only [renderSimConfig, hs_def, hr_def,
            hrw, hs_lt, ↓reduceIte, ↓reduceDIte, simFramedWindow, show w + 1 ≠ 0 by omega, show ¬ (w + 1 ≤ w) by omega]
        · simp only [renderSimConfig, hdiv1, hmod1, show 0 ≠ w by omega, ↓reduceIte,
            simFramedWindow, show w + 1 + 1 ≠ 0 by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
            show w + 1 + 1 ≠ w + 1 by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega,
            show w + 1 + 1 - (w + 2) = 0 by omega, simRPar_wallTau, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S (s + 1))]
          congr 1; unfold renderSimBody
          simp only [Nat.succ_pos s, Nat.add_sub_cancel, hs_lt, ↓reduceDIte]
          by_cases hrb : 0 < (ts ⟨s, hs_lt⟩).b w
          · simp only [hrb, ↓reduceIte]
          · simp only [hrb, ↓reduceIte]
            by_cases hs1 : s + 1 < K + 1
            · simp only [hs1, hna_next hs1, ↓reduceDIte, ↓reduceIte]
            · simp only [hs1, ↓reduceDIte]
      · intro hm0 c' hn hxb
        dsimp only at hm0 ⊢
        have hca : c'.a w = (ts ⟨s, hs_lt⟩).a w := by
          cases hts0 : ts ⟨s, hs_lt⟩ <;> rw [hts0] at hn hxb <;>
            simp only [SimClock.nextStep, SimClock.fwdBond, SimClock.a] at hn hxb ⊢ <;>
            (try split_ifs at hn) <;> cases hn <;> simp only <;> omega
        rw [hca]
        have hov := hnoov ⟨s - 1, by omega⟩ (by dsimp only; omega)
        have hfin : (⟨(⟨s - 1, by omega⟩ : Fin (K + 1)).val + 1, by dsimp only; omega⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [hfin] at hov
      · intro hm1 c' hn hxb
        dsimp only at hm1 ⊢
        by_cases hcb_inc : c'.b w = (ts ⟨s, hs_lt⟩).b w
        · rw [hcb_inc]; exact hnoov ⟨s, hs_lt⟩ hm1
        · -- Only `p1aDone → p1bOut 0` increases `b` from `0` to `1` at `x = w + 1`!
          have hcb1 : c'.b w = 1 := by
            cases hts0 : ts ⟨s, hs_lt⟩ with
            | p1aDone =>
              rw [hts0] at hn; simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn; rfl
            | p1bOut d =>
              rw [hts0] at hxb; simp only [SimClock.fwdBond] at hxb; omega
            | _ =>
              rw [hts0] at hn hcb_inc; simp only [SimClock.nextStep, SimClock.b] at hn hcb_inc
              (try split_ifs at hn) <;> cases hn <;> exact absurd rfl hcb_inc
          have hlt := hna_next hm1
          rw [hcb1]; omega
  · by_cases hrw1 : r = w - 1
    · -- Bond `(seg s offset (w - 1), wall s)`: either wall `s - 1` (`x = 2 * w + 1`) or wall `s` (`x = w`)!
      have hs_lt : s < K + 1 := by
        by_contra hge; have hse : s = K + 1 := by omega
        have hmul : (K + 2) * (w + 1) = (K + 1) * (w + 1) + w + 1 := by ring
        rw [hse] at hi_dm; omega
      have hdiv1 : (i.val + 1) / (w + 1) = s := by
        have heq : i.val + 1 = s * (w + 1) + w := by rw [← hi_dm, hrw1]; omega
        rw [heq]; exact (sim_div_mod_site w s w (by omega)).1
      have hmod1 : (i.val + 1) % (w + 1) = w := by
        have heq : i.val + 1 = s * (w + 1) + w := by rw [← hi_dm, hrw1]; omega
        rw [heq]; exact (sim_div_mod_site w s w (by omega)).2
      by_cases hown_prev : ∃ (hs0 : 0 < s) (hs1 : s - 1 < K + 1), (ts ⟨s - 1, hs1⟩).b w = w
      · -- Wall `s - 1` owns offset `w - 1` (so wall `s` has `a = 0` -> `.rest`!) -> dispatch to wall `s - 1`, `x = 2 * w + 1`!
        rcases hown_prev with ⟨hs0, hs1, hb_w⟩
        have ha0 : (ts ⟨s, hs_lt⟩).a w = 0 := by
          have hov := hnoov ⟨s - 1, hs1⟩ (by dsimp only; omega)
          have hfin : (⟨(⟨s - 1, hs1⟩ : Fin (K + 1)).val + 1, by dsimp only; omega⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin, hb_w] at hov; omega
        have hrest : ts ⟨s, hs_lt⟩ = .rest := simClock_eq_rest_of_a_zero hw ha0
        have htau : simWallTau s = !(simWallTau (s - 1)) := by
          simp only [simWallTau]
          have hmod : (s - 1) % 2 = 0 ∨ (s - 1) % 2 = 1 := by omega
          have hse : s = (s - 1) + 1 := by omega
          rw [hse]; rcases hmod with h | h <;> simp [h, Nat.add_mod]
        refine hdispatch_wall ⟨s - 1, hs1⟩ (2 * w + 1) (by omega)
          (by dsimp only
              have : s * (w + 1) = (s - 1) * (w + 1) + (w + 1) := by rw [← Nat.succ_mul]; congr 1; omega
              rw [← hi_dm, hrw1]; omega)
          (fun h => by omega) (fun _ => ⟨hb_w, by dsimp only; omega⟩) ?_ ?_ ?_
        · intro wL _ _
          refine ⟨?_, ?_⟩
          · simp only [renderSimConfig, hs_def, hr_def, hrw, ↓reduceIte]
            rw [hrw1]
            simp only [simFramedWindow, show 2 * w + 1 ≠ 0 by omega, show ¬ (2 * w + 1 ≤ w) by omega,
              show 2 * w + 1 ≠ w + 1 by omega, le_refl, show 2 * w + 1 - (w + 2) = w - 1 by omega,
              hb_w, show w - 1 < w by omega, ↓reduceIte]
            congr 1; simp only [renderSimBody, hs0, hs1, hb_w, show w - 1 < w by omega,
              show s - 1 + 1 = s by omega, ↓reduceDIte, ↓reduceIte]
          · simp only [renderSimConfig, hdiv1, hmod1, hs_lt, ↓reduceIte, ↓reduceDIte, hrest, simWallCell, htau,
              simFramedWindow, show 2 * w + 1 + 1 ≠ 0 by omega, show ¬ (2 * w + 1 + 1 ≤ w) by omega,
              show 2 * w + 1 + 1 ≠ w + 1 by omega, show ¬ (2 * w + 1 + 1 ≤ 2 * w + 1) by omega]
        · intro hm0 c' hn hxb
          dsimp only at hm0 ⊢
          have hca : c'.a w = (ts ⟨s - 1, hs1⟩).a w := by
            cases hts0 : ts ⟨s - 1, hs1⟩ <;> rw [hts0] at hn hxb hb_w <;>
              simp only [SimClock.nextStep, SimClock.fwdBond, SimClock.a, SimClock.b] at hn hxb hb_w ⊢ <;>
              (try split_ifs at hn) <;> cases hn <;> simp only <;> omega
          rw [hca]
          have hov := hnoov ⟨s - 1 - 1, by omega⟩ (by dsimp only; omega)
          have hfin : (⟨(⟨s - 1 - 1, by omega⟩ : Fin (K + 1)).val + 1, by dsimp only; omega⟩ : Fin (K + 1)) = ⟨s - 1, hs1⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hfin] at hov
        · intro hm1 c' hn hxb
          dsimp only at hm1 ⊢
          have hcb : c'.b w = w := by
            cases hts0 : ts ⟨s - 1, hs1⟩ <;> rw [hts0] at hn hxb hb_w <;>
              simp only [SimClock.nextStep, SimClock.fwdBond, SimClock.b] at hn hxb hb_w ⊢ <;>
              (try split_ifs at hn) <;> cases hn <;> simp only <;> omega
          have hfin : (⟨s - 1 + 1, hm1⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hcb, hfin, ha0]; omega
      · -- Offset `w - 1` of segment `s` is NOT owned by wall `s - 1` -> dispatch to wall `s`, `x = w`!
        have hnb_prev : ∀ (hs0 : 0 < s) (hs1 : s - 1 < K + 1), ¬ (w - 1 < (ts ⟨s - 1, hs1⟩).b w) := by
          intro hs0 hs1 hlt; apply hown_prev
          exact ⟨hs0, hs1, le_antisymm ((ts ⟨s - 1, hs1⟩).b_le (hval ⟨s - 1, hs1⟩)) (by omega)⟩
        refine hdispatch_wall ⟨s, hs_lt⟩ w (by omega) (by dsimp only; rw [← hi_dm, hrw1]; omega)
          (fun h => by omega) (fun h => by omega) ?_ ?_ ?_
        · intro wL _ _
          refine ⟨?_, ?_⟩
          · simp only [renderSimConfig, hs_def, hr_def, hrw, ↓reduceIte]
            rw [hrw1]
            simp only [simFramedWindow, show w ≠ 0 by omega, le_refl, simLPar_wallTau, ↓reduceIte, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S s)]
            congr 1; unfold renderSimBody
            by_cases hs0 : 0 < s
            · have hs1 : s - 1 < K + 1 := by omega
              simp only [hs0, hs1, hnb_prev hs0 hs1, hs_lt, ↓reduceDIte, ↓reduceIte]
            · simp only [hs0, hs_lt, ↓reduceDIte]
          · simp only [renderSimConfig, hdiv1, hmod1, hs_lt, ↓reduceIte, ↓reduceDIte,
              simFramedWindow, show w + 1 ≠ 0 by omega, show ¬ (w + 1 ≤ w) by omega]
        · intro hm0 c' hn hxb
          dsimp only at hm0 ⊢
          by_cases hca_inc : c'.a w = (ts ⟨s, hs_lt⟩).a w
          · rw [hca_inc]
            have hov := hnoov ⟨s - 1, by omega⟩ (by dsimp only; omega)
            have hfin : (⟨(⟨s - 1, by omega⟩ : Fin (K + 1)).val + 1, by dsimp only; omega⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [hfin] at hov
          · -- Only `rest → p1aOut 0` increases `a` from `0` to `1` at `x = w`!
            have hca1 : c'.a w = 1 := by
              cases hts0 : ts ⟨s, hs_lt⟩ with
              | rest =>
                rw [hts0] at hn; simp only [SimClock.nextStep, Option.some.injEq] at hn; subst hn; rfl
              | p1aOut d =>
                rw [hts0] at hxb; simp only [SimClock.fwdBond] at hxb; omega
              | _ =>
                rw [hts0] at hn hca_inc; simp only [SimClock.nextStep, SimClock.a] at hn hca_inc
                (try split_ifs at hn) <;> cases hn <;> exact absurd rfl hca_inc
            have hlt := hnb_prev hm0 (by omega)
            rw [hca1]; omega
        · intro hm1 c' hn hxb
          dsimp only at hm1 ⊢
          have hcb : c'.b w = (ts ⟨s, hs_lt⟩).b w := by
            cases hts0 : ts ⟨s, hs_lt⟩ <;> rw [hts0] at hn hxb <;>
              simp only [SimClock.nextStep, SimClock.fwdBond, SimClock.b] at hn hxb ⊢ <;>
              (try split_ifs at hn) <;> cases hn <;> simp only <;> omega
          rw [hcb]; exact hnoov ⟨s, hs_lt⟩ hm1
    · -- Interior body-body bond `(seg s offset r, seg s offset (r + 1))` with `r + 1 < w`!
      have hr1_lt : r + 1 < w := by omega
      have hdiv1 : (i.val + 1) / (w + 1) = s := by
        have heq : i.val + 1 = s * (w + 1) + (r + 1) := by rw [← hi_dm]; omega
        rw [heq]; exact (sim_div_mod_site w s (r + 1) (by omega)).1
      have hmod1 : (i.val + 1) % (w + 1) = r + 1 := by
        have heq : i.val + 1 = s * (w + 1) + (r + 1) := by rw [← hi_dm]; omega
        rw [heq]; exact (sim_div_mod_site w s (r + 1) (by omega)).2
      let bL : ℕ := if h : 0 < s ∧ s - 1 < K + 1 then (ts ⟨s - 1, h.2⟩).b w else 0
      let aR : ℕ := if h : s < K + 1 then (ts ⟨s, h⟩).a w else 0
      have hba : bL + aR ≤ w := by
        dsimp only [bL, aR]
        by_cases h1 : 0 < s ∧ s - 1 < K + 1 <;> by_cases h2 : s < K + 1
        · simp only [h1, h2, and_self, ↓reduceDIte]
          have hov := hnoov ⟨s - 1, h1.2⟩ (by dsimp only; omega)
          have hfin : (⟨(⟨s - 1, h1.2⟩ : Fin (K + 1)).val + 1, by dsimp only; omega⟩ : Fin (K + 1)) = ⟨s, h2⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hfin] at hov
        · simp only [h1, h2, and_self, ↓reduceDIte]
          have := (ts ⟨s - 1, h1.2⟩).b_le (hval ⟨s - 1, h1.2⟩); omega
        · simp only [h1, h2, ↓reduceDIte]
          have := (ts ⟨s, h2⟩).a_le (hval ⟨s, h2⟩); omega
        · simp only [h1, h2, ↓reduceDIte]; omega
      by_cases h1 : r < bL
      · -- Site `i` is owned by wall `s - 1` (`simRightCell`)!
        have hs_pos : 0 < s ∧ s - 1 < K + 1 := by by_contra h; simp only [bL, h, ↓reduceDIte] at h1; omega
        have h1' : r < (ts ⟨s - 1, hs_pos.2⟩).b w := by simpa [bL, hs_pos] using h1
        by_cases hcol : ¬ (r + 1 < bL) ∧ w - (r + 1) ≤ aR
        · -- Head-to-head `(hrOut, hlOut)` collision -> `simDetFwd = none`, impossible!
          exfalso
          have h1n : ¬ (r + 1 < (ts ⟨s - 1, hs_pos.2⟩).b w) := by simpa [bL, hs_pos] using hcol.1
          have hb_eq : (ts ⟨s - 1, hs_pos.2⟩).b w = r + 1 := by omega
          have hp1b : ts ⟨s - 1, hs_pos.2⟩ = .p1bOut r := by
            cases htsm : ts ⟨s - 1, hs_pos.2⟩ <;> rw [htsm] at hb_eq <;>
              simp [SimClock.b] at hb_eq <;> try omega
            subst hb_eq; rfl
          have hs_lt : s < K + 1 := by by_contra h; simp only [aR, h, ↓reduceDIte] at hcol; omega
          have ha_eq : (ts ⟨s, hs_lt⟩).a w = w - (r + 1) := by
            have := hcol.2; simp only [bL, aR, hs_pos, hs_lt, and_self, ↓reduceDIte] at hba this; omega
          have hp1a : ts ⟨s, hs_lt⟩ = .p1aOut (w - (r + 1) - 1) := by
            cases htsm : ts ⟨s, hs_lt⟩ <;> rw [htsm] at ha_eq <;>
              simp [SimClock.a] at ha_eq <;> try omega
            congr 1; omega
          have hzi : renderSimConfig w K u₀ S ts i =
              Sum.inr (.hrOut (simSegPar s) (if simSegPar s then padSlot u₀ S s (w - 1 - r) else padSlot u₀ S s r)) := by
            simp only [renderSimConfig, hs_def, hr_def,
              hrw, ↓reduceIte, renderSimBody, hs_pos.1, hs_pos.2, ↓reduceDIte, h1']
            simp only [hp1b, simRightCell, show ¬ (r < r) by omega, ↓reduceIte]
            have hpar : simRPar (simWallTau (s - 1)) = simSegPar s := by
              simpa [show s - 1 + 1 = s by omega] using simRPar_wallTau (s - 1)
            simp only [hpar]
          have hzi1 : renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
              Sum.inr (.hlOut (simSegPar s) (if simSegPar s then padSlot u₀ S s (w - 1 - (r + 1)) else padSlot u₀ S s (r + 1))) := by
            simp only [renderSimConfig, hdiv1, hmod1, show r + 1 ≠ w by omega, ↓reduceIte,
              renderSimBody, hs_pos.1, hs_pos.2, ↓reduceDIte, h1n, hs_lt, ha_eq, le_refl]
            simp only [hp1a, simLeftCell, simLPar_wallTau, show w - 1 - (w - (r + 1) - 1) = r + 1 by omega, ↓reduceIte]
          rw [hzi, hzi1] at hdet; simp [simDetFwd, simDetFwdBB] at hdet
        · -- Dispatch to wall `s - 1` at `x = w + 2 + r`!
          have hna_r1 : ∀ hs_lt : s < K + 1, ¬ (r + 1 < (ts ⟨s - 1, hs_pos.2⟩).b w) →
              ¬ (w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a w) := by
            intro hs_lt hnb hge; apply hcol
            exact ⟨by simpa [bL, hs_pos] using hnb, by simpa [aR, hs_lt] using hge⟩
          refine hdispatch_wall ⟨s - 1, hs_pos.2⟩ (w + 2 + r) (by omega)
            (by dsimp only
                have : s * (w + 1) = (s - 1) * (w + 1) + (w + 1) := by rw [← Nat.succ_mul]; congr 1; omega
                rw [← hi_dm]; omega)
            (fun h => by omega) (fun h => by omega) ?_ ?_ ?_
          · intro wL _ _
            have hpar : simRPar (simWallTau (s - 1)) = simSegPar s := by
              simpa [show s - 1 + 1 = s by omega] using simRPar_wallTau (s - 1)
            refine ⟨?_, ?_⟩
            · simp only [renderSimConfig, hs_def, hr_def,
                hrw, ↓reduceIte, renderSimBody, hs_pos.1, hs_pos.2, ↓reduceDIte, h1',
                simFramedWindow, show w + 2 + r ≠ 0 by omega, show ¬ (w + 2 + r ≤ w) by omega,
                show w + 2 + r ≠ w + 1 by omega, show w + 2 + r ≤ 2 * w + 1 by omega,
                show w + 2 + r - (w + 2) = r by omega, show s - 1 + 1 = s by omega]
            · simp only [renderSimConfig, hdiv1, hmod1, show r + 1 ≠ w by omega, ↓reduceIte,
                renderSimBody, hs_pos.1, hs_pos.2, ↓reduceDIte,
                simFramedWindow, show w + 2 + r + 1 ≠ 0 by omega, show ¬ (w + 2 + r + 1 ≤ w) by omega,
                show w + 2 + r + 1 ≠ w + 1 by omega, show w + 2 + r + 1 ≤ 2 * w + 1 by omega,
                show w + 2 + r + 1 - (w + 2) = r + 1 by omega, show s - 1 + 1 = s by omega, hpar, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S s)]
              congr 1
              by_cases hrb : r + 1 < (ts ⟨s - 1, hs_pos.2⟩).b w
              · simp only [hrb, ↓reduceIte]
              · simp only [hrb, ↓reduceIte]
                by_cases hs_lt : s < K + 1
                · simp only [hs_lt, hna_r1 hs_lt hrb, ↓reduceDIte, ↓reduceIte]
                · simp only [hs_lt, ↓reduceDIte]
          · intro hm0 c' hn hxb
            dsimp only at hm0 ⊢
            have hca : c'.a w = (ts ⟨s - 1, hs_pos.2⟩).a w := by
              cases hts0 : ts ⟨s - 1, hs_pos.2⟩ <;> rw [hts0] at hn hxb <;>
                simp only [SimClock.nextStep, SimClock.fwdBond, SimClock.a] at hn hxb ⊢ <;>
                (try split_ifs at hn) <;> cases hn <;> simp only <;> omega
            rw [hca]
            have hov := hnoov ⟨s - 1 - 1, by omega⟩ (by dsimp only; omega)
            have hfin : (⟨(⟨s - 1 - 1, by omega⟩ : Fin (K + 1)).val + 1, by dsimp only; omega⟩ : Fin (K + 1)) = ⟨s - 1, hs_pos.2⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [hfin] at hov
          · intro hm1 c' hn hxb
            dsimp only at hm1 ⊢
            by_cases hcb_inc : c'.b w = (ts ⟨s - 1, hs_pos.2⟩).b w
            · rw [hcb_inc]; exact hnoov ⟨s - 1, hs_pos.2⟩ hm1
            · -- Only `p1bOut r → p1bOut (r + 1)` increases `b` from `r + 1` to `r + 2`!
              have hcb_eq : (ts ⟨s - 1, hs_pos.2⟩).b w = r + 1 ∧ c'.b w = r + 2 := by
                cases hts0 : ts ⟨s - 1, hs_pos.2⟩ with
                | p1aDone =>
                  rw [hts0] at hxb; simp only [SimClock.fwdBond] at hxb; omega
                | p1bOut d =>
                  rw [hts0] at hn hxb; simp only [SimClock.nextStep, SimClock.fwdBond] at hn hxb
                  have hd : d = r := by omega
                  subst hd
                  simp only [hr1_lt, ↓reduceIte, Option.some.injEq] at hn; subst hn
                  exact ⟨rfl, rfl⟩
                | _ =>
                  rw [hts0] at hn hcb_inc; simp only [SimClock.nextStep, SimClock.b] at hn hcb_inc
                  (try split_ifs at hn) <;> cases hn <;> exact absurd rfl hcb_inc
              have hs_lt : s < K + 1 := by omega
              have hfin : (⟨s - 1 + 1, hm1⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ :=
                Fin.ext (by dsimp only; omega)
              have hna := hna_r1 hs_lt (by omega)
              rw [hfin, hcb_eq.2]; omega
      · -- `¬ (r < bL)` (and hence `¬ (r + 1 < bL)`): neither site is owned by wall `s - 1`!
        by_cases ha_next : w - (r + 1) ≤ aR
        · -- Site `i + 1` is owned by wall `s` (`simLeftCell`) -> dispatch to wall `s`, `x = r + 1`!
          have hs_lt : s < K + 1 := by by_contra h; simp only [aR, h, ↓reduceDIte] at ha_next; omega
          have ha_next' : w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a w := by simpa [aR, hs_lt] using ha_next
          have hnb_both : ∀ (hs0 : 0 < s) (hs1 : s - 1 < K + 1),
              ¬ (r < (ts ⟨s - 1, hs1⟩).b w) ∧ ¬ (r + 1 < (ts ⟨s - 1, hs1⟩).b w) := by
            intro hs0 hs1
            have h1' : ¬ (r < (ts ⟨s - 1, hs1⟩).b w) := by
              have hp : 0 < s ∧ s - 1 < K + 1 := ⟨hs0, hs1⟩; simpa [bL, hp] using h1
            exact ⟨h1', by omega⟩
          refine hdispatch_wall ⟨s, hs_lt⟩ (r + 1) (by omega) (by dsimp only; rw [← hi_dm]; omega)
            (fun h => by omega) (fun h => by omega) ?_ ?_ ?_
          · intro wL _ _
            refine ⟨?_, ?_⟩
            · simp only [renderSimConfig, hs_def, hr_def,
                hrw, ↓reduceIte, simFramedWindow, show r + 1 ≠ 0 by omega, show r + 1 ≤ w by omega,
                Nat.add_sub_cancel, simLPar_wallTau, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S s)]
              congr 1; unfold renderSimBody
              by_cases hs0 : 0 < s
              · have hs1 : s - 1 < K + 1 := by omega
                simp only [hs0, hs1, (hnb_both hs0 hs1).1, hs_lt, ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hs_lt, ↓reduceDIte]
            · simp only [renderSimConfig, hdiv1, hmod1, show r + 1 ≠ w by omega, ↓reduceIte,
                simFramedWindow, show r + 1 + 1 ≠ 0 by omega, show r + 1 + 1 ≤ w by omega,
                Nat.add_sub_cancel, ha_next']
              congr 1; unfold renderSimBody
              by_cases hs0 : 0 < s
              · have hs1 : s - 1 < K + 1 := by omega
                simp only [hs0, hs1, (hnb_both hs0 hs1).2, hs_lt, ha_next', ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hs_lt, ha_next', ↓reduceDIte, ↓reduceIte]
          · intro hm0 c' hn hxb
            dsimp only at hm0 ⊢
            by_cases hca_inc : c'.a w = (ts ⟨s, hs_lt⟩).a w
            · rw [hca_inc]
              have hov := hnoov ⟨s - 1, by omega⟩ (by dsimp only; omega)
              have hfin : (⟨(⟨s - 1, by omega⟩ : Fin (K + 1)).val + 1, by dsimp only; omega⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ :=
                Fin.ext (by dsimp only; omega)
              rwa [hfin] at hov
            · -- Only `p1aOut d → p1aOut (d + 1)` increases `a` from `w - (r + 1)` to `w - r`!
              have hca_eq : c'.a w = w - r := by
                cases hts0 : ts ⟨s, hs_lt⟩ with
                | rest =>
                  rw [hts0] at hxb; simp only [SimClock.fwdBond] at hxb; omega
                | p1aOut d =>
                  have hm_val := hval ⟨s, hs_lt⟩
                  rw [hts0] at hn hxb hm_val
                  simp only [SimClock.nextStep, SimClock.fwdBond, SimClock.valid] at hn hxb hm_val
                  split_ifs at hn with hlt
                  · cases hn; simp only [SimClock.a]; omega
                  · cases hn; simp only [SimClock.a]; omega
                | _ =>
                  rw [hts0] at hn hca_inc; simp only [SimClock.nextStep, SimClock.a] at hn hca_inc
                  (try split_ifs at hn) <;> cases hn <;> exact absurd rfl hca_inc
              have hnb := (hnb_both hm0 (by omega)).1
              rw [hca_eq]; omega
          · intro hm1 c' hn hxb
            dsimp only at hm1 ⊢
            have hcb : c'.b w = (ts ⟨s, hs_lt⟩).b w := by
              cases hts0 : ts ⟨s, hs_lt⟩ with
              | p1aDone => rw [hts0] at hxb; simp only [SimClock.fwdBond] at hxb; omega
              | p1bOut d => rw [hts0] at hxb; simp only [SimClock.fwdBond] at hxb; omega
              | _ =>
                rw [hts0] at hn; simp only [SimClock.nextStep] at hn
                (try split_ifs at hn) <;> cases hn <;> rfl
            rw [hcb]; exact hnoov ⟨s, hs_lt⟩ hm1
        · -- Both sites `i` and `i + 1` are `uCell`: `simDetFwd (uCell, uCell) = none`, impossible!
          exfalso
          have hzi : renderSimConfig w K u₀ S ts i =
              Sum.inr (.uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - r else r))) := by
            simp only [renderSimConfig, hs_def, hr_def,
              hrw, ↓reduceIte]; congr 1; unfold renderSimBody
            by_cases hs0 : 0 < s
            · by_cases hs1 : s - 1 < K + 1
              · have hp : 0 < s ∧ s - 1 < K + 1 := ⟨hs0, hs1⟩
                have hnb : ¬ (r < (ts ⟨s - 1, hs1⟩).b w) := by simpa [bL, hp] using h1
                by_cases hsk : s < K + 1
                · have hna : ¬ (w - r ≤ (ts ⟨s, hsk⟩).a w) := by
                    have := ha_next; simp only [aR, hsk, ↓reduceDIte] at this; omega
                  simp only [hs0, hs1, hnb, hsk, hna, ↓reduceDIte, ↓reduceIte]
                · simp only [hs0, hs1, hnb, hsk, ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hs1, ↓reduceDIte]
            · by_cases hsk : s < K + 1
              · have hna : ¬ (w - r ≤ (ts ⟨s, hsk⟩).a w) := by
                  have := ha_next; simp only [aR, hsk, ↓reduceDIte] at this; omega
                simp only [hs0, hsk, hna, ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hsk, ↓reduceDIte]
          have hzi1 : renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
              Sum.inr (.uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - (r + 1) else r + 1))) := by
            simp only [renderSimConfig, hdiv1, hmod1, show r + 1 ≠ w by omega, ↓reduceIte]; congr 1; unfold renderSimBody
            by_cases hs0 : 0 < s
            · by_cases hs1 : s - 1 < K + 1
              · have hp : 0 < s ∧ s - 1 < K + 1 := ⟨hs0, hs1⟩
                have hnb : ¬ (r + 1 < (ts ⟨s - 1, hs1⟩).b w) := by
                  have : ¬ (r < (ts ⟨s - 1, hs1⟩).b w) := by simpa [bL, hp] using h1
                  omega
                by_cases hsk : s < K + 1
                · have hna : ¬ (w - (r + 1) ≤ (ts ⟨s, hsk⟩).a w) := by simpa [aR, hsk] using ha_next
                  simp only [hs0, hs1, hnb, hsk, hna, ↓reduceDIte, ↓reduceIte]
                · simp only [hs0, hs1, hnb, hsk, ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hs1, ↓reduceDIte]
            · by_cases hsk : s < K + 1
              · have hna : ¬ (w - (r + 1) ≤ (ts ⟨s, hsk⟩).a w) := by simpa [aR, hsk] using ha_next
                simp only [hs0, hsk, hna, ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hsk, ↓reduceDIte]
          rw [hzi, hzi1] at hdet; simp [simDetFwd, simDetFwdBB] at hdet

private lemma setTwo_symm_sim {α : Type*} {L : ℕ} {f g : Fin L → α} {i i1 : Fin L} (_hne : i ≠ i1)
    {x y : α} (h : g = fun k => if k = i then x else if k = i1 then y else f k) :
    f = fun k => if k = i then f i else if k = i1 then f i1 else g k := by
  funext k; rw [h]; split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · simp [h1, h2]

/-- **Master Deterministic Backward Dispatch**: any `simDetBwd` firing at bond `(i, i + 1)` of
    `renderSimConfig w K u₀ S ts` updates a unique wall `m` to `prevStep (ts m)`. -/
theorem renderSimConfig_detBwd_step {M : WallLift} {w K : ℕ} (hw : 1 ≤ w) (u₀ : M.Sym)
    {S : Fin K → Fin w → M.Sym} (hok : StackOk w K S)
    {ts : Fin (K + 1) → SimClock} (hts : SimValidClocks w K ts)
    (i : Fin ((K + 2) * (w + 1) - 1)) (hi : i.val + 1 < (K + 2) * (w + 1) - 1)
    (p q : SimSym M)
    (hbwd : simDetBwd M (renderSimConfig w K u₀ S ts i,
                         renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩) = some (p, q)) :
    ∃ ts' : Fin (K + 1) → SimClock,
      SimValidClocks w K ts' ∧
      renderSimConfig w K u₀ S ts' =
        fun k => if k = i then p else if k = ⟨i.val + 1, hi⟩ then q else renderSimConfig w K u₀ S ts k := by
  rcases hts with ⟨hval, hnoov, hLcap, hRcap⟩
  have hts_full : SimValidClocks w K ts := ⟨hval, hnoov, hLcap, hRcap⟩
  have hne_i : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; dsimp at this; omega
  -- Helper: given wall `m` matching `simFramedWindow` at `x`, `simFramedWindow_detBwd_none_of_ne`
  -- finds `c_prev = prevStep (ts m)` with `x = c_prev.fwdBond w`, and `renderSimConfig_step_of_nextStep`
  -- + `updateSimClock_idem_rev` flips the step directly!
  have hdispatch_bwd : ∀ (m : Fin (K + 1)) (x : ℕ) (wL : SimWall M),
      wL.isLeftWall = true → wL.tau = !(simWallTau m.val) →
      x < 2 * w + 2 →
      i.val + 1 = m.val * (w + 1) + x →
      (x = 0 → (ts m).a w = w) →
      (x = 2 * w + 1 → (ts m).b w = w) →
      renderSimConfig w K u₀ S ts i =
        simFramedWindow (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) wL (ts m) x →
      renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
        simFramedWindow (simWallTau m.val) w (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1)) wL (ts m) (x + 1) →
      ∃ ts', SimValidClocks w K ts' ∧
        renderSimConfig w K u₀ S ts' =
          fun k => if k = i then p else if k = ⟨i.val + 1, hi⟩ then q else renderSimConfig w K u₀ S ts k := by
    intro m x wL hwL hwL_tau hx_lt hix hx0 hxend hwi hwi1
    have hpr_ex : ∃ c_prev, (ts m).prevStep w = some c_prev ∧ x = c_prev.fwdBond w := by
      by_contra hno
      have hne : ∀ c_prev, (ts m).prevStep w = some c_prev → x ≠ c_prev.fwdBond w :=
        fun c_prev hp heq => hno ⟨c_prev, hp, heq⟩
      have hnone := simFramedWindow_detBwd_none_of_ne hw (padSlot u₀ S m.val) (padSlot u₀ S (m.val + 1))
        wL hwL hwL_tau (hval m) x hx_lt hx0 hxend hne
      rw [hwi, hwi1] at hbwd; rw [hnone] at hbwd; cases hbwd
    rcases hpr_ex with ⟨c_prev, hpr, hxb⟩
    obtain ⟨hval_p, hnext_p⟩ := simClock_prevStep_valid hw (hval m) hpr
    -- Note: `prevStep` NEVER increases `a` or `b`, and ALWAYS preserves `okAtLeftEnd` / `okAtRightEnd`!
    have ha_le : c_prev.a w ≤ (ts m).a w := by
      cases htsm : ts m with
      | rest => rw [htsm] at hpr; simp [SimClock.prevStep] at hpr
      | p1aOut d =>
        rw [htsm] at hpr; simp only [SimClock.prevStep] at hpr
        split_ifs at hpr <;> cases hpr <;> simp only [SimClock.a] <;> omega
      | _ => exact c_prev.a_le hval_p
    have hb_le : c_prev.b w ≤ (ts m).b w := by
      cases htsm : ts m with
      | rest => rw [htsm] at hpr; simp [SimClock.prevStep] at hpr
      | p1aOut d | p1aRet d =>
        rw [htsm] at hpr; simp only [SimClock.prevStep] at hpr
        split_ifs at hpr <;> cases hpr <;> simp only [SimClock.b] <;> omega
      | p1aDone =>
        rw [htsm] at hpr; simp only [SimClock.prevStep] at hpr; cases hpr; simp only [SimClock.b]; omega
      | p1bOut d =>
        rw [htsm] at hpr; simp only [SimClock.prevStep] at hpr
        split_ifs at hpr <;> cases hpr <;> simp only [SimClock.b] <;> omega
      | _ => exact c_prev.b_le hval_p
    have hcapL_p : m.val = 0 → c_prev.okAtLeftEnd := by
      intro hm0; have h0 : m = ⟨0, by omega⟩ := Fin.ext hm0; rw [h0] at hpr
      cases hts0 : ts ⟨0, by omega⟩ <;> rw [hts0] at hLcap hpr <;>
        simp [SimClock.okAtLeftEnd, SimClock.prevStep] at hLcap hpr
      split_ifs at hpr <;> cases hpr <;> trivial
    have hcapR_p : m.val = K → c_prev.okAtRightEnd := by
      intro hmK; have hK : m = ⟨K, by omega⟩ := Fin.ext hmK; rw [hK] at hpr
      cases htsK : ts ⟨K, by omega⟩ <;> rw [htsK] at hRcap hpr <;>
        simp [SimClock.okAtRightEnd, SimClock.prevStep] at hRcap hpr
      all_goals ((try split_ifs at hpr) <;> cases hpr <;> trivial)
    let ts_prev := updateSimClock ts m c_prev
    have hts_prev : SimValidClocks w K ts_prev := by
      refine ⟨fun m0 => ?_, fun m0 hm0 => ?_, ?_, ?_⟩
      · simp only [ts_prev, updateSimClock]; split_ifs with h; (subst h; exact hval_p); exact hval m0
      · simp only [ts_prev, updateSimClock]
        by_cases h1 : m0 = m
        · subst h1
          have hne : (⟨m0.val + 1, hm0⟩ : Fin (K + 1)) ≠ m0 := by
            intro e; have := congr_arg Fin.val e; dsimp at this; omega
          simp only [↓reduceIte, hne]; have := hnoov m0 hm0; omega
        · by_cases h2 : (⟨m0.val + 1, hm0⟩ : Fin (K + 1)) = m
          · subst h2; simp only [h1, ↓reduceIte]; have := hnoov m0 hm0; omega
          · simp only [h1, h2, ↓reduceIte]; exact hnoov m0 hm0
      · simp only [ts_prev, updateSimClock]; split_ifs with h
        · exact hcapL_p (congr_arg Fin.val h.symm)
        · exact hLcap
      · simp only [ts_prev, updateSimClock]; split_ifs with h
        · exact hcapR_p (congr_arg Fin.val h.symm)
        · exact hRcap
    -- Apply `renderSimConfig_step_of_nextStep` forward from `ts_prev` to `updateSimClock ts_prev m (ts m) = ts`!
    have hnext_prev : (ts_prev m).nextStep (simWallTau m.val) w = some (ts m) := by
      simpa [ts_prev, updateSimClock] using hnext_p
    have hLfr_prev : ∀ (hm0 : 0 < m.val), (ts_prev ⟨m.val - 1, by omega⟩).b w + (ts m).a w ≤ w := by
      intro hm0
      have hne : (⟨m.val - 1, by omega⟩ : Fin (K + 1)) ≠ m := by
        intro e; have := congr_arg Fin.val e; dsimp at this; omega
      simp only [ts_prev, updateSimClock, hne, ↓reduceIte]
      have hov := hnoov ⟨m.val - 1, by omega⟩ (by dsimp; omega)
      have hfin : (⟨(⟨m.val - 1, by omega⟩ : Fin (K + 1)).val + 1, by dsimp; omega⟩ : Fin (K + 1)) = m :=
        Fin.ext (by dsimp; omega)
      rwa [hfin] at hov
    have hRfr_prev : ∀ (hm1 : m.val + 1 < K + 1), (ts m).b w + (ts_prev ⟨m.val + 1, hm1⟩).a w ≤ w := by
      intro hm1
      have hne : (⟨m.val + 1, hm1⟩ : Fin (K + 1)) ≠ m := by
        intro e; have := congr_arg Fin.val e; dsimp at this; omega
      simp only [ts_prev, updateSimClock, hne, ↓reduceIte]; exact hnoov m hm1
    have hcapL_cur : m.val = 0 → (ts m).okAtLeftEnd := fun hm0 => by
      have h0 : m = ⟨0, by omega⟩ := Fin.ext hm0; rwa [h0]
    have hcapR_cur : m.val = K → (ts m).okAtRightEnd := fun hmK => by
      have hK : m = ⟨K, by omega⟩ := Fin.ext hmK; rwa [hK]
    obtain ⟨_, hfwd_eq, hupd_eq⟩ := renderSimConfig_step_of_nextStep hw u₀ hok hts_prev m hnext_prev
      hLfr_prev hRfr_prev hcapL_cur hcapR_cur i hi
      (by simp only [ts_prev, updateSimClock, ↓reduceIte]; omega)
    dsimp only [ts_prev] at hfwd_eq hupd_eq
    rw [updateSimClock_idem_rev] at hfwd_eq hupd_eq
    have hbwd_from_fwd := simDetBwd_simDetFwd M hfwd_eq
    rw [hbwd] at hbwd_from_fwd
    obtain ⟨hp_eq, hq_eq⟩ := Prod.mk.inj (Option.some.inj hbwd_from_fwd)
    refine ⟨ts_prev, hts_prev, ?_⟩
    rw [hp_eq, hq_eq]
    exact setTwo_symm_sim hne_i hupd_eq
  -- Same 3-way geometric split on `(s, r)` as `renderSimConfig_detFwd_step`!
  obtain ⟨s, hs_def⟩ : ∃ s, i.val / (w + 1) = s := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r, i.val % (w + 1) = r := ⟨_, rfl⟩
  have hr_lt : r < w + 1 := by rw [← hr_def]; exact Nat.mod_lt _ (by omega)
  have hi_dm : s * (w + 1) + r = i.val := by
    rw [← hs_def, ← hr_def, mul_comm]; exact Nat.div_add_mod i.val (w + 1)
  have hs_le : s ≤ K + 1 := by
    have h1 : i.val < (w + 1) * (K + 2) :=
      Nat.lt_of_lt_of_eq (lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) (mul_comm _ _)
    have h2 : s < K + 2 := by rw [← hs_def]; exact Nat.div_lt_of_lt_mul h1
    omega
  by_cases hrw : r = w
  · have hs_lt : s < K + 1 := by
      by_contra hge; have hse : s = K + 1 := by omega
      have hmul : (K + 2) * (w + 1) = (K + 1) * (w + 1) + w + 1 := by ring
      rw [hse] at hi_dm; have := i.isLt; omega
    have hdiv1 : (i.val + 1) / (w + 1) = s + 1 := by
      have heq : i.val + 1 = (s + 1) * (w + 1) + 0 := by rw [← hi_dm, hrw]; ring
      rw [heq]; exact (sim_div_mod_site w (s + 1) 0 (by omega)).1
    have hmod1 : (i.val + 1) % (w + 1) = 0 := by
      have heq : i.val + 1 = (s + 1) * (w + 1) + 0 := by rw [← hi_dm, hrw]; ring
      rw [heq]; exact (sim_div_mod_site w (s + 1) 0 (by omega)).2
    by_cases hown_next : ∃ hs1 : s + 1 < K + 1, (ts ⟨s + 1, hs1⟩).a w = w
    · rcases hown_next with ⟨hs1, ha_w⟩
      have hb0 : (ts ⟨s, hs_lt⟩).b w = 0 := by have hov := hnoov ⟨s, hs_lt⟩ hs1; rw [ha_w] at hov; omega
      have hlw := simWallCell_isLeftWall_of_b_zero (τ := simWallTau s) hw (padSlot u₀ S s) (padSlot u₀ S (s + 1)) hb0
      have htau : (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩)).tau =
          !(simWallTau (s + 1)) := by
        rw [simWallCell_tau _ _ _ _ _ (hval ⟨s, hs_lt⟩)]
        simp only [simWallTau]
        have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
        rcases hmod with h | h <;> simp [h, Nat.add_mod]
      refine hdispatch_bwd ⟨s + 1, hs1⟩ 0
        (simWallCell (simWallTau s) w (padSlot u₀ S s) (padSlot u₀ S (s + 1)) (ts ⟨s, hs_lt⟩))
        hlw htau (by omega) (by dsimp only; rw [← hi_dm, hrw]; ring) (fun _ => ha_w) (fun h => by omega) ?_ ?_
      · simp only [renderSimConfig, hs_def, hr_def,
          hrw, hs_lt, ↓reduceIte, ↓reduceDIte, simFramedWindow]
      · simp only [renderSimConfig, hdiv1, hmod1, show 0 ≠ w by omega, ↓reduceIte,
          renderSimBody, Nat.succ_pos s, Nat.add_sub_cancel, hs_lt, ↓reduceDIte,
          hb0, Nat.not_lt_zero, hs1, ha_w, show w - 0 ≤ w by omega,
          simFramedWindow, show 0 + 1 ≠ 0 by omega, show 0 + 1 ≤ w by omega, Nat.add_sub_cancel]
    · have hna_next : ∀ hs1 : s + 1 < K + 1, ¬ (w - 0 ≤ (ts ⟨s + 1, hs1⟩).a w) := fun hs1 hge =>
        hown_next ⟨hs1, le_antisymm ((ts ⟨s + 1, hs1⟩).a_le (hval ⟨s + 1, hs1⟩)) (by omega)⟩
      refine hdispatch_bwd ⟨s, hs_lt⟩ (w + 1) (.rest (!(simWallTau s))) rfl rfl (by omega)
        (by dsimp only; rw [← hi_dm, hrw]; ring) (fun h => by omega) (fun h => by omega) ?_ ?_
      · simp only [renderSimConfig, hs_def, hr_def,
          hrw, hs_lt, ↓reduceIte, ↓reduceDIte, simFramedWindow, show w + 1 ≠ 0 by omega, show ¬ (w + 1 ≤ w) by omega]
      · simp only [renderSimConfig, hdiv1, hmod1, show 0 ≠ w by omega, ↓reduceIte,
          simFramedWindow, show w + 1 + 1 ≠ 0 by omega, show ¬ (w + 1 + 1 ≤ w) by omega,
          show w + 1 + 1 ≠ w + 1 by omega, show w + 1 + 1 ≤ 2 * w + 1 by omega,
          show w + 1 + 1 - (w + 2) = 0 by omega, simRPar_wallTau, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S (s + 1))]
        congr 1; unfold renderSimBody
        simp only [Nat.succ_pos s, Nat.add_sub_cancel, hs_lt, ↓reduceDIte]
        by_cases hrb : 0 < (ts ⟨s, hs_lt⟩).b w
        · simp only [hrb, ↓reduceIte]
        · simp only [hrb, ↓reduceIte]
          by_cases hs1 : s + 1 < K + 1
          · simp only [hs1, hna_next hs1, ↓reduceDIte, ↓reduceIte]
          · simp only [hs1, ↓reduceDIte]
  · by_cases hrw1 : r = w - 1
    · have hs_lt : s < K + 1 := by
        by_contra hge; have hse : s = K + 1 := by omega
        have hmul : (K + 2) * (w + 1) = (K + 1) * (w + 1) + w + 1 := by ring
        rw [hse] at hi_dm; omega
      have hdiv1 : (i.val + 1) / (w + 1) = s := by
        have heq : i.val + 1 = s * (w + 1) + w := by rw [← hi_dm, hrw1]; omega
        rw [heq]; exact (sim_div_mod_site w s w (by omega)).1
      have hmod1 : (i.val + 1) % (w + 1) = w := by
        have heq : i.val + 1 = s * (w + 1) + w := by rw [← hi_dm, hrw1]; omega
        rw [heq]; exact (sim_div_mod_site w s w (by omega)).2
      by_cases hown_prev : ∃ (hs0 : 0 < s) (hs1 : s - 1 < K + 1), (ts ⟨s - 1, hs1⟩).b w = w
      · rcases hown_prev with ⟨hs0, hs1, hb_w⟩
        have ha0 : (ts ⟨s, hs_lt⟩).a w = 0 := by
          have hov := hnoov ⟨s - 1, hs1⟩ (by dsimp only; omega)
          have hfin : (⟨(⟨s - 1, hs1⟩ : Fin (K + 1)).val + 1, by dsimp only; omega⟩ : Fin (K + 1)) = ⟨s, hs_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin, hb_w] at hov; omega
        have hrest : ts ⟨s, hs_lt⟩ = .rest := simClock_eq_rest_of_a_zero hw ha0
        have htau : simWallTau s = !(simWallTau (s - 1)) := by
          simp only [simWallTau]
          have hmod : (s - 1) % 2 = 0 ∨ (s - 1) % 2 = 1 := by omega
          have hse : s = (s - 1) + 1 := by omega
          rw [hse]; rcases hmod with h | h <;> simp [h, Nat.add_mod]
        refine hdispatch_bwd ⟨s - 1, hs1⟩ (2 * w + 1) (.rest (!(simWallTau (s - 1)))) rfl rfl (by omega)
          (by dsimp only
              have : s * (w + 1) = (s - 1) * (w + 1) + (w + 1) := by rw [← Nat.succ_mul]; congr 1; omega
              rw [← hi_dm, hrw1]; omega)
          (fun h => by omega) (fun _ => hb_w) ?_ ?_
        · simp only [renderSimConfig, hs_def, hr_def, hrw, ↓reduceIte]
          rw [hrw1]
          simp only [simFramedWindow, show 2 * w + 1 ≠ 0 by omega, show ¬ (2 * w + 1 ≤ w) by omega,
            show 2 * w + 1 ≠ w + 1 by omega, le_refl, show 2 * w + 1 - (w + 2) = w - 1 by omega,
            hb_w, show w - 1 < w by omega, ↓reduceIte]
          congr 1; simp only [renderSimBody, hs0, hs1, hb_w, show w - 1 < w by omega,
            show s - 1 + 1 = s by omega, ↓reduceDIte, ↓reduceIte]
        · simp only [renderSimConfig, hdiv1, hmod1, hs_lt, ↓reduceIte, ↓reduceDIte, hrest, simWallCell, htau,
            simFramedWindow, show 2 * w + 1 + 1 ≠ 0 by omega, show ¬ (2 * w + 1 + 1 ≤ w) by omega,
            show 2 * w + 1 + 1 ≠ w + 1 by omega, show ¬ (2 * w + 1 + 1 ≤ 2 * w + 1) by omega]
      · have hnb_prev : ∀ (hs0 : 0 < s) (hs1 : s - 1 < K + 1), ¬ (w - 1 < (ts ⟨s - 1, hs1⟩).b w) :=
          fun hs0 hs1 hlt => hown_prev ⟨hs0, hs1, le_antisymm ((ts ⟨s - 1, hs1⟩).b_le (hval ⟨s - 1, hs1⟩)) (by omega)⟩
        refine hdispatch_bwd ⟨s, hs_lt⟩ w (.rest (!(simWallTau s))) rfl rfl (by omega)
          (by dsimp only; rw [← hi_dm, hrw1]; omega) (fun h => by omega) (fun h => by omega) ?_ ?_
        · simp only [renderSimConfig, hs_def, hr_def, hrw, ↓reduceIte]
          rw [hrw1]
          simp only [simFramedWindow, show w ≠ 0 by omega, le_refl, simLPar_wallTau, ↓reduceIte, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S s)]
          congr 1; unfold renderSimBody
          by_cases hs0 : 0 < s
          · have hs1 : s - 1 < K + 1 := by omega
            simp only [hs0, hs1, hnb_prev hs0 hs1, hs_lt, ↓reduceDIte, ↓reduceIte]
          · simp only [hs0, hs_lt, ↓reduceDIte]
        · simp only [renderSimConfig, hdiv1, hmod1, hs_lt, ↓reduceIte, ↓reduceDIte,
            simFramedWindow, show w + 1 ≠ 0 by omega, show ¬ (w + 1 ≤ w) by omega]
    · have hr1_lt : r + 1 < w := by omega
      have hdiv1 : (i.val + 1) / (w + 1) = s := by
        have heq : i.val + 1 = s * (w + 1) + (r + 1) := by rw [← hi_dm]; omega
        rw [heq]; exact (sim_div_mod_site w s (r + 1) (by omega)).1
      have hmod1 : (i.val + 1) % (w + 1) = r + 1 := by
        have heq : i.val + 1 = s * (w + 1) + (r + 1) := by rw [← hi_dm]; omega
        rw [heq]; exact (sim_div_mod_site w s (r + 1) (by omega)).2
      let bL : ℕ := if h : 0 < s ∧ s - 1 < K + 1 then (ts ⟨s - 1, h.2⟩).b w else 0
      let aR : ℕ := if h : s < K + 1 then (ts ⟨s, h⟩).a w else 0
      have hba : bL + aR ≤ w := by
        dsimp only [bL, aR]
        by_cases h1 : 0 < s ∧ s - 1 < K + 1 <;> by_cases h2 : s < K + 1
        · simp only [h1, h2, and_self, ↓reduceDIte]
          have hov := hnoov ⟨s - 1, h1.2⟩ (by dsimp only; omega)
          have hfin : (⟨(⟨s - 1, h1.2⟩ : Fin (K + 1)).val + 1, by dsimp only; omega⟩ : Fin (K + 1)) = ⟨s, h2⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hfin] at hov
        · simp only [h1, h2, and_self, ↓reduceDIte]
          have := (ts ⟨s - 1, h1.2⟩).b_le (hval ⟨s - 1, h1.2⟩); omega
        · simp only [h1, h2, ↓reduceDIte]
          have := (ts ⟨s, h2⟩).a_le (hval ⟨s, h2⟩); omega
        · simp only [h1, h2, ↓reduceDIte]; omega
      by_cases h1 : r < bL
      · have hs_pos : 0 < s ∧ s - 1 < K + 1 := by by_contra h; simp only [bL, h, ↓reduceDIte] at h1; omega
        have h1' : r < (ts ⟨s - 1, hs_pos.2⟩).b w := by simpa [bL, hs_pos] using h1
        by_cases hcol : ¬ (r + 1 < bL) ∧ w - (r + 1) ≤ aR
        · exfalso
          have h1n : ¬ (r + 1 < (ts ⟨s - 1, hs_pos.2⟩).b w) := by simpa [bL, hs_pos] using hcol.1
          have hb_eq : (ts ⟨s - 1, hs_pos.2⟩).b w = r + 1 := by omega
          have hp1b : ts ⟨s - 1, hs_pos.2⟩ = .p1bOut r := by
            cases htsm : ts ⟨s - 1, hs_pos.2⟩ <;> rw [htsm] at hb_eq <;>
              simp [SimClock.b] at hb_eq <;> try omega
            subst hb_eq; rfl
          have hs_lt : s < K + 1 := by by_contra h; simp only [aR, h, ↓reduceDIte] at hcol; omega
          have ha_eq : (ts ⟨s, hs_lt⟩).a w = w - (r + 1) := by
            have := hcol.2; simp only [bL, aR, hs_pos, hs_lt, and_self, ↓reduceDIte] at hba this; omega
          have hp1a : ts ⟨s, hs_lt⟩ = .p1aOut (w - (r + 1) - 1) := by
            cases htsm : ts ⟨s, hs_lt⟩ <;> rw [htsm] at ha_eq <;>
              simp [SimClock.a] at ha_eq <;> try omega
            congr 1; omega
          have hzi : renderSimConfig w K u₀ S ts i =
              Sum.inr (.hrOut (simSegPar s) (if simSegPar s then padSlot u₀ S s (w - 1 - r) else padSlot u₀ S s r)) := by
            simp only [renderSimConfig, hs_def, hr_def,
              hrw, ↓reduceIte, renderSimBody, hs_pos.1, hs_pos.2, ↓reduceDIte, h1']
            simp only [hp1b, simRightCell, show ¬ (r < r) by omega, ↓reduceIte]
            have hpar : simRPar (simWallTau (s - 1)) = simSegPar s := by
              simpa [show s - 1 + 1 = s by omega] using simRPar_wallTau (s - 1)
            simp only [hpar]
          have hzi1 : renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
              Sum.inr (.hlOut (simSegPar s) (if simSegPar s then padSlot u₀ S s (w - 1 - (r + 1)) else padSlot u₀ S s (r + 1))) := by
            simp only [renderSimConfig, hdiv1, hmod1, show r + 1 ≠ w by omega, ↓reduceIte,
              renderSimBody, hs_pos.1, hs_pos.2, ↓reduceDIte, h1n, hs_lt, ha_eq, le_refl]
            simp only [hp1a, simLeftCell, simLPar_wallTau, show w - 1 - (w - (r + 1) - 1) = r + 1 by omega, ↓reduceIte]
          rw [hzi, hzi1] at hbwd; simp [simDetBwd, simDetBwdBB] at hbwd
        · have hna_r1 : ∀ hs_lt : s < K + 1, ¬ (r + 1 < (ts ⟨s - 1, hs_pos.2⟩).b w) →
              ¬ (w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a w) := fun hs_lt hnb hge =>
            hcol ⟨by simpa [bL, hs_pos] using hnb, by simpa [aR, hs_lt] using hge⟩
          have hpar : simRPar (simWallTau (s - 1)) = simSegPar s := by
            simpa [show s - 1 + 1 = s by omega] using simRPar_wallTau (s - 1)
          refine hdispatch_bwd ⟨s - 1, hs_pos.2⟩ (w + 2 + r) (.rest (!(simWallTau (s - 1)))) rfl rfl (by omega)
            (by dsimp only
                have : s * (w + 1) = (s - 1) * (w + 1) + (w + 1) := by rw [← Nat.succ_mul]; congr 1; omega
                rw [← hi_dm]; omega)
            (fun h => by omega) (fun h => by omega) ?_ ?_
          · simp only [renderSimConfig, hs_def, hr_def,
              hrw, ↓reduceIte, renderSimBody, hs_pos.1, hs_pos.2, ↓reduceDIte, h1',
              simFramedWindow, show w + 2 + r ≠ 0 by omega, show ¬ (w + 2 + r ≤ w) by omega,
              show w + 2 + r ≠ w + 1 by omega, show w + 2 + r ≤ 2 * w + 1 by omega,
              show w + 2 + r - (w + 2) = r by omega, show s - 1 + 1 = s by omega]
          · simp only [renderSimConfig, hdiv1, hmod1, show r + 1 ≠ w by omega, ↓reduceIte,
              renderSimBody, hs_pos.1, hs_pos.2, ↓reduceDIte,
              simFramedWindow, show w + 2 + r + 1 ≠ 0 by omega, show ¬ (w + 2 + r + 1 ≤ w) by omega,
              show w + 2 + r + 1 ≠ w + 1 by omega, show w + 2 + r + 1 ≤ 2 * w + 1 by omega,
              show w + 2 + r + 1 - (w + 2) = r + 1 by omega, show s - 1 + 1 = s by omega, hpar, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S s)]
            congr 1
            by_cases hrb : r + 1 < (ts ⟨s - 1, hs_pos.2⟩).b w
            · simp only [hrb, ↓reduceIte]
            · simp only [hrb, ↓reduceIte]
              by_cases hs_lt : s < K + 1
              · simp only [hs_lt, hna_r1 hs_lt hrb, ↓reduceDIte, ↓reduceIte]
              · simp only [hs_lt, ↓reduceDIte]
      · by_cases ha_next : w - (r + 1) ≤ aR
        · have hs_lt : s < K + 1 := by by_contra h; simp only [aR, h, ↓reduceDIte] at ha_next; omega
          have ha_next' : w - (r + 1) ≤ (ts ⟨s, hs_lt⟩).a w := by simpa [aR, hs_lt] using ha_next
          have hnb_both : ∀ (hs0 : 0 < s) (hs1 : s - 1 < K + 1),
              ¬ (r < (ts ⟨s - 1, hs1⟩).b w) ∧ ¬ (r + 1 < (ts ⟨s - 1, hs1⟩).b w) := by
            intro hs0 hs1
            have h1' : ¬ (r < (ts ⟨s - 1, hs1⟩).b w) := by
              have hp : 0 < s ∧ s - 1 < K + 1 := ⟨hs0, hs1⟩; simpa [bL, hp] using h1
            exact ⟨h1', by omega⟩
          refine hdispatch_bwd ⟨s, hs_lt⟩ (r + 1) (.rest (!(simWallTau s))) rfl rfl (by omega)
            (by dsimp only; rw [← hi_dm]; omega) (fun h => by omega) (fun h => by omega) ?_ ?_
          · simp only [renderSimConfig, hs_def, hr_def,
              hrw, ↓reduceIte, simFramedWindow, show r + 1 ≠ 0 by omega, show r + 1 ≤ w by omega,
              Nat.add_sub_cancel, simLPar_wallTau, ← apply_ite Sum.inr, ← apply_ite (padSlot u₀ S s)]
            congr 1; unfold renderSimBody
            by_cases hs0 : 0 < s
            · have hs1 : s - 1 < K + 1 := by omega
              simp only [hs0, hs1, (hnb_both hs0 hs1).1, hs_lt, ↓reduceDIte, ↓reduceIte]
            · simp only [hs0, hs_lt, ↓reduceDIte]
          · simp only [renderSimConfig, hdiv1, hmod1, show r + 1 ≠ w by omega, ↓reduceIte,
              simFramedWindow, show r + 1 + 1 ≠ 0 by omega, show r + 1 + 1 ≤ w by omega,
              Nat.add_sub_cancel, ha_next']
            congr 1; unfold renderSimBody
            by_cases hs0 : 0 < s
            · have hs1 : s - 1 < K + 1 := by omega
              simp only [hs0, hs1, (hnb_both hs0 hs1).2, hs_lt, ha_next', ↓reduceDIte, ↓reduceIte]
            · simp only [hs0, hs_lt, ha_next', ↓reduceDIte, ↓reduceIte]
        · exfalso
          have hzi : renderSimConfig w K u₀ S ts i =
              Sum.inr (.uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - r else r))) := by
            simp only [renderSimConfig, hs_def, hr_def,
              hrw, ↓reduceIte]; congr 1; unfold renderSimBody
            by_cases hs0 : 0 < s
            · by_cases hs1 : s - 1 < K + 1
              · have hp : 0 < s ∧ s - 1 < K + 1 := ⟨hs0, hs1⟩
                have hnb : ¬ (r < (ts ⟨s - 1, hs1⟩).b w) := by simpa [bL, hp] using h1
                by_cases hsk : s < K + 1
                · have hna : ¬ (w - r ≤ (ts ⟨s, hsk⟩).a w) := by
                    have := ha_next; simp only [aR, hsk, ↓reduceDIte] at this; omega
                  simp only [hs0, hs1, hnb, hsk, hna, ↓reduceDIte, ↓reduceIte]
                · simp only [hs0, hs1, hnb, hsk, ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hs1, ↓reduceDIte]
            · by_cases hsk : s < K + 1
              · have hna : ¬ (w - r ≤ (ts ⟨s, hsk⟩).a w) := by
                  have := ha_next; simp only [aR, hsk, ↓reduceDIte] at this; omega
                simp only [hs0, hsk, hna, ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hsk, ↓reduceDIte]
          have hzi1 : renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩ =
              Sum.inr (.uCell (simSegPar s) (padSlot u₀ S s (if simSegPar s then w - 1 - (r + 1) else r + 1))) := by
            simp only [renderSimConfig, hdiv1, hmod1, show r + 1 ≠ w by omega, ↓reduceIte]; congr 1; unfold renderSimBody
            by_cases hs0 : 0 < s
            · by_cases hs1 : s - 1 < K + 1
              · have hp : 0 < s ∧ s - 1 < K + 1 := ⟨hs0, hs1⟩
                have hnb : ¬ (r + 1 < (ts ⟨s - 1, hs1⟩).b w) := by
                  have : ¬ (r < (ts ⟨s - 1, hs1⟩).b w) := by simpa [bL, hp] using h1
                  omega
                by_cases hsk : s < K + 1
                · have hna : ¬ (w - (r + 1) ≤ (ts ⟨s, hsk⟩).a w) := by simpa [aR, hsk] using ha_next
                  simp only [hs0, hs1, hnb, hsk, hna, ↓reduceDIte, ↓reduceIte]
                · simp only [hs0, hs1, hnb, hsk, ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hs1, ↓reduceDIte]
            · by_cases hsk : s < K + 1
              · have hna : ¬ (w - (r + 1) ≤ (ts ⟨s, hsk⟩).a w) := by simpa [aR, hsk] using ha_next
                simp only [hs0, hsk, hna, ↓reduceDIte, ↓reduceIte]
              · simp only [hs0, hsk, ↓reduceDIte]
          rw [hzi, hzi1] at hbwd; simp [simDetBwd, simDetBwdBB] at hbwd


/-! #### Part 3F: Black-Box Stack-to-`SimLift_v3` Lower Bound (`simLift_hasPeriodicGS`) -/

/-- Single symmetric rewrite step of `simLift M` on length `L`. -/
def SimStep (M : WallLift) {L : ℕ} (z z' : Fin L → SimSym M) : Prop :=
  ∃ (i : Fin L) (hi : i.val + 1 < L) (c d : SimSym M),
    (simRew M (z i) (z ⟨i.val + 1, hi⟩) c d = true ∨
     simRew M c d (z i) (z ⟨i.val + 1, hi⟩) = true) ∧
    z' = fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d else z k

lemma simStep_symm {M : WallLift} {L : ℕ} {z z' : Fin L → SimSym M}
    (h : SimStep M z z') : SimStep M z' z := by
  rcases h with ⟨i, hi, c, d, hrew, hz'⟩
  let i1 : Fin L := ⟨i.val + 1, hi⟩
  have hne : i ≠ i1 := by intro e; have := congr_arg Fin.val e; dsimp [i1] at this; omega
  have hzi : z' i = c := by rw [hz']; simp
  have hzi1 : z' i1 = d := by rw [hz']; dsimp only; simp only [hne.symm, ↓reduceIte]; dsimp only [i1]; simp
  refine ⟨i, hi, z i, z i1, ?_, setTwo_symm_sim hne hz'⟩
  rw [hzi, hzi1]; exact hrew.symm

lemma simBridge_symm (M : WallLift) {a b c d : SimSym M}
    (h : simBridge M a b c d = true) : simBridge M c d a b = true := by
  unfold simBridge at h
  split at h
  · simp_all [simBridge, Bool.or_comm]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, h3⟩
    simp only [simBridge, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
    exact h3.symm
  · simp_all [simBridge, Bool.or_comm]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, h3⟩
    simp only [simBridge, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
    exact h3.symm
  · exact Bool.noConfusion h

/-- **Flagship Lower-Bound Theorem for `simLift`**: lifts ANY `IsStackGroundState M w K ψ`
    directly to a nonzero `(simLift M).IsGroundState ((K + 2) * (w + 1) - 1) (periodicMask w (K + 2)) Ψ`! -/
theorem exists_simGroundState_of_stack {M : WallLift} {w K : ℕ} (hw : 1 ≤ w) (_hK : 1 ≤ K)
    {ψ : (Fin K → Fin w → M.Sym) → ℂ} (hψ : IsStackGroundState M w K ψ) :
    ∃ Ψ, (simLift M).IsGroundState ((K + 2) * (w + 1) - 1) (periodicMask w (K + 2)) Ψ := by
  classical
  let u₀ : M.Sym := Classical.arbitrary M.Sym
  let L := (K + 2) * (w + 1) - 1
  let ReachValid (z : Fin L → SimSym M) : Prop :=
    ∃ S₀ : Fin K → Fin w → M.Sym, ψ S₀ ≠ 0 ∧
      Relation.ReflTransGen (SimStep M) (restSimConfig w K u₀ S₀) z
  let Ψ : (Fin L → SimSym M) → ℂ := fun z =>
    if ReachValid z then ψ (extractMacro w K u₀ z) else 0
  -- Key inductive invariant on `ReachValid`:
  -- every reachable `z` has `ψ (extractMacro z) ≠ 0` and `∃ ts, SimValidClocks w K ts ∧ z = renderSimConfig S ts`!
  have hinv_step : ∀ {z z' : Fin L → SimSym M},
      (ψ (extractMacro w K u₀ z) ≠ 0 ∧
        ∃ ts, SimValidClocks w K ts ∧ z = renderSimConfig w K u₀ (extractMacro w K u₀ z) ts) →
      SimStep M z z' →
      (ψ (extractMacro w K u₀ z') = ψ (extractMacro w K u₀ z) ∧
        ∃ ts', SimValidClocks w K ts' ∧ z' = renderSimConfig w K u₀ (extractMacro w K u₀ z') ts') := by
    rintro z z' ⟨hψz, ts, hts, hz_eq⟩ ⟨i, hi, c, d, hrew_or, hz'_eq⟩
    let S := extractMacro w K u₀ z
    have hok : StackOk w K S := stackOk_of_isStackGS hψ hψz
    rw [hz_eq] at hrew_or hz'_eq
    have hcases :
        simDetFwd M (renderSimConfig w K u₀ S ts i, renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩) = some (c, d) ∨
        simDetBwd M (renderSimConfig w K u₀ S ts i, renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩) = some (c, d) ∨
        simBridge M (renderSimConfig w K u₀ S ts i) (renderSimConfig w K u₀ S ts ⟨i.val + 1, hi⟩) c d = true := by
      rcases hrew_or with hfw | hbw
      · simp only [simRew, Bool.or_eq_true, beq_iff_eq] at hfw
        rcases hfw with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · simp only [simRew, Bool.or_eq_true, beq_iff_eq] at hbw
        rcases hbw with h1 | h2
        · exact Or.inr (Or.inl (simDetBwd_simDetFwd M h1))
        · exact Or.inr (Or.inr (simBridge_symm M h2))
    rcases hcases with hdet | hbwd | hbr
    · obtain ⟨ts', hts', hrend'⟩ := renderSimConfig_detFwd_step hw u₀ hok hts i hi c d hdet
      have hz'_r : z' = renderSimConfig w K u₀ S ts' := hz'_eq.trans hrend'.symm
      have hex' : extractMacro w K u₀ z' = S := by rw [hz'_r]; exact extractMacro_renderSimConfig hw u₀ S ts' hts'
      exact ⟨by rw [hex'], ts', hts', by rw [hex']; exact hz'_r⟩
    · obtain ⟨ts', hts', hrend'⟩ := renderSimConfig_detBwd_step hw u₀ hok hts i hi c d hbwd
      have hz'_r : z' = renderSimConfig w K u₀ S ts' := hz'_eq.trans hrend'.symm
      have hex' : extractMacro w K u₀ z' = S := by rw [hz'_r]; exact extractMacro_renderSimConfig hw u₀ S ts' hts'
      exact ⟨by rw [hex'], ts', hts', by rw [hex']; exact hz'_r⟩
    · obtain ⟨S', hψ', hrend'⟩ := renderSimConfig_bridge_step hw u₀ hψ hts i hi c d hbr
      have hz'_r : z' = renderSimConfig w K u₀ S' ts := hz'_eq.trans hrend'.symm
      have hex' : extractMacro w K u₀ z' = S' := by rw [hz'_r]; exact extractMacro_renderSimConfig hw u₀ S' ts hts
      exact ⟨by rw [hex']; exact hψ', ts, hts, by rw [hex']; exact hz'_r⟩
  have hreach_inv : ∀ z : Fin L → SimSym M, ReachValid z →
      ψ (extractMacro w K u₀ z) ≠ 0 ∧
      ∃ ts, SimValidClocks w K ts ∧ z = renderSimConfig w K u₀ (extractMacro w K u₀ z) ts := by
    rintro z ⟨S₀, hS₀, hrt⟩
    induction hrt with
    | refl =>
      have hts0 : SimValidClocks w K (fun _ => .rest) :=
        ⟨fun _ => trivial, fun _ _ => by simp, trivial, trivial⟩
      have hex0 : extractMacro w K u₀ (restSimConfig w K u₀ S₀) = S₀ :=
        extractMacro_renderSimConfig hw u₀ S₀ (fun _ => .rest) hts0
      exact ⟨by rw [hex0]; exact hS₀, fun _ => .rest, hts0, by rw [hex0]; rfl⟩
    | tail _ hstep ih =>
      obtain ⟨hψ_eq, ts', hts', hz'_eq⟩ := hinv_step ih hstep
      exact ⟨by rw [hψ_eq]; exact ih.1, ts', hts', hz'_eq⟩
  -- Verify all 4 clauses of `(simLift M).IsGroundState`!
  refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: `Ψ ≠ 0`
    have hS0_ex : ∃ S₀ : Fin K → Fin w → M.Sym, ψ S₀ ≠ 0 := by
      by_contra hall; exact hψ.1 (funext fun S₀ => by_contra fun hne => hall ⟨S₀, hne⟩)
    rcases hS0_ex with ⟨S₀, hS₀⟩
    have hr0 : ReachValid (restSimConfig w K u₀ S₀) := ⟨S₀, hS₀, Relation.ReflTransGen.refl⟩
    have hts0 : SimValidClocks w K (fun _ => .rest) :=
      ⟨fun _ => trivial, fun _ _ => by simp, trivial, trivial⟩
    have hex0 : extractMacro w K u₀ (restSimConfig w K u₀ S₀) = S₀ :=
      extractMacro_renderSimConfig hw u₀ S₀ (fun _ => .rest) hts0
    intro h0
    have hv := congr_fun h0 (restSimConfig w K u₀ S₀)
    simp only [Ψ, hr0, ↓reduceIte, hex0] at hv
    exact hS₀ hv
  · -- Clause 2: Mask support `periodicMask w (K + 2)`
    intro z hz i
    by_cases hr : ReachValid z
    · obtain ⟨_, ts, _, hzeq⟩ := hreach_inv z hr
      rw [hzeq]; exact renderSimConfig_mask w K u₀ _ ts i
    · simp [Ψ, hr] at hz
  · -- Clause 3: Forbidden pairs vanish
    intro z i hi hforb
    simp only [Ψ]
    split_ifs with hr
    · exfalso
      obtain ⟨hψz, ts, hts, hzeq⟩ := hreach_inv z hr
      have hok := stackOk_of_isStackGS hψ hψz
      have hall := renderSimConfig_allowed hw u₀ hok hts i hi
      rw [← hzeq] at hall
      change simAllowed M (z i) (z ⟨i.val + 1, hi⟩) = false at hforb
      rw [hall] at hforb; exact Bool.noConfusion hforb
    · rfl
  · -- Clause 4: Rewrite invariance
    intro z i hi c d hrew
    let z' : Fin L → SimSym M := fun k => if k = i then c else if k = ⟨i.val + 1, hi⟩ then d else z k
    have hstep : SimStep M z z' := ⟨i, hi, c, d, Or.inl hrew, rfl⟩
    have hreach_iff : ReachValid z ↔ ReachValid z' := by
      constructor
      · rintro ⟨S₀, hS₀, hrt⟩; exact ⟨S₀, hS₀, Relation.ReflTransGen.tail hrt hstep⟩
      · rintro ⟨S₀, hS₀, hrt⟩; exact ⟨S₀, hS₀, Relation.ReflTransGen.tail hrt (simStep_symm hstep)⟩
    change Ψ z = Ψ z'
    simp only [Ψ]
    by_cases hr : ReachValid z
    · have hr' := hreach_iff.mp hr
      simp only [hr, hr', ↓reduceIte]
      exact (hinv_step (hreach_inv z hr) hstep).1.symm
    · have hr' : ¬ ReachValid z' := fun h => hr (hreach_iff.mpr h)
      simp [hr, hr']

/-- **Higher-Order Growth Promotion Theorem**:
    If `M : WallLift` has periodic ground-state growth `f` (`f` monotone, `∀ w ≥ 1, 2 ≤ f w`),
    then `simLift M` has periodic ground-state growth `w ↦ f^[w] 1`! -/
theorem simLift_hasPeriodicGS {M : WallLift} {f : ℕ → ℕ}
    (hL : M.HasPeriodicGS f) (hf2 : ∀ w, 1 ≤ w → 2 ≤ f w) (hfMono : Monotone f) :
    (simLift M).HasPeriodicGS (fun w => f^[w] 1) := by
  intro w hw
  obtain ⟨K, hK1, hKf, ψ, hψ⟩ := exists_stackGroundState_of_hasPeriodicGS hL (fun n hn => le_trans (by omega) (hf2 n hn)) hfMono w
  refine ⟨K + 2, by omega, ?_, exists_simGroundState_of_stack hw hK1 hψ⟩
  have hmul : K * 2 ≤ (K + 2) * (w + 1) := Nat.mul_le_mul (by omega) (by omega)
  dsimp only; omega

end PU2





