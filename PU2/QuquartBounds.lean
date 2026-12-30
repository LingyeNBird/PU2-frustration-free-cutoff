module

public import PU2.QuquartCert
public import PU2.QutritBounds

@[expose] public section


/-!
# PU2.QuquartBounds: Exact Ququart (`d = 4`) Open Lower Bound `≥ 17` & Superadditivity Records

Proves explicit, pure-kernel-checked (zero `sorry`, zero `native_decide`, zero custom axioms)
quantum frustration-freeness cutoff lower bounds in `d = 4, 5, 7`:

1. **Ququart (`d = 4`) 1D & 2D Open Cutoff Lower Bound `≥ 17`**
   (`ququart_1d_open_lower_17`, `ququart_2d_open_lower_17`):
   Explicit pure `{-1, 0, 1}` rank-6 PSD two-ququart interaction `hQuquartOpen` extending
   `hQutritOpen` by three coupling relations (`x2x3 = 0`, `x3x3 = 0`, `x1x3 + x0x3 - x3x0 = 0`).
   Its quadratic algebra has exact Hilbert series
   `[1, 4, 10, 20, 33, 45, 52, 56, 57, 55, 49, 39, 26, 14, 7, 3, 1, 0]`:
   - **Frustration-free at `L = 16`** (`isFF1DOpenQ_hQuquartOpen_16`), certified via exact
     sparse integer graded right-multiplication matrices (`checkBondRel4`).
   - **Frustrated at `L = 17`** (`not_isFF1DOpenQ_hQuquartOpen_17`), certified via its
     26-element exact reduced Gröbner basis under `x1 > x0 > x2 > x3` with `B_17 = []`.
   Strictly beats the Wave-1 bound `≥ 15` (`14 + 1` via superadditivity) and the classical
   diagonal cutoff `d + 1 = 5` by `3.4×`!

2. **Improved Formal Lower Bounds at `d = 5` (`≥ 18`) and `d = 7` (`≥ 30`)**
   (`qudit_d5_open_lower_18`, `qudit_d7_open_lower_30` + 2D open corollaries):
   Combining `hQuquartOpen` (`d = 4, L = 16`) via `superadditivity_1d_open` with `padOne_witness`
   (`d = 1`) and `hQutritOpen` (`d = 3, L = 13`) beats ALL previous Wave-1 formal bounds
   (both `QutritBounds` and the quadratic `VarB(d) = d(d+1)/2 + 1` construction) at `d = 4, 5, 7`!
-/

namespace PU2

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix ComplexOrder

/-- Scale a `Poly4` by a nonzero integer `c`. -/
private def scalePoly4 (c : ℤ) (P : Poly4) : Poly4 :=
  P.map fun (a, u) => (c * a, u)

private lemma evalPoly4_scale {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4)
    (c : ℤ) (P : Poly4) :
    evalPoly4 ψ p s (scalePoly4 c P) = (c : ℂ) * evalPoly4 ψ p s P := by
  induction P with
  | nil => simp [scalePoly4, evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨a, u⟩
    change ((c * a : ℤ) : ℂ) * ψ (patchWord4 s p u) + evalPoly4 ψ p s (scalePoly4 c tl) = _
    simp only [evalPoly4, ih, Int.cast_mul]; ring

private lemma satisfiesPoly4_of_scaled_cert {L : ℕ} (ψ : QState 4 (Fin L)) (deg : ℕ)
    (table : List (ℕ × Poly4))
    (htab : ∀ (idx d : ℕ) (P : Poly4), table[idx]? = some (d, P) → SatisfiesPoly4 ψ d P)
    (comb : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)))
    (c : ℤ) (hc : c ≠ 0) (P_new : Poly4)
    (hvalid : validComb4 deg table comb = true)
    (hnorm : WordTrie4.addComb table comb .empty = normPoly4 (scalePoly4 c P_new)) :
    SatisfiesPoly4 ψ deg P_new := by
  have hsc := satisfiesPoly4_of_cert ψ deg table htab comb (scalePoly4 c P_new) hvalid hnorm
  intro p hp s
  have h1 := hsc p hp s
  rw [evalPoly4_scale] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hc)

/-- Six pure `{-1, 0, 1}` relation vectors defining `hQuquartOpen` (`d = 4, r = 6`):
    - `r0 = |22⟩` (`x2x2`)
    - `r1 = |23⟩` (`x2x3`)
    - `r2 = |33⟩` (`x3x3`)
    - `r3 = |10⟩ - |02⟩` (`x1x0 - x0x2`)
    - `r4 = |11⟩ + |01⟩ - |00⟩ + |02⟩ + |21⟩` (`x1x1 + x0x1 - x0x0 + x0x2 + x2x1`)
    - `r5 = |13⟩ + |03⟩ - |30⟩` (`x1x3 + x0x3 - x3x0`). -/
def rQuquartOpen : Fin 6 → TwoQudit 4
  | 0 => fun p => if p = (2, 2) then 1 else 0
  | 1 => fun p => if p = (2, 3) then 1 else 0
  | 2 => fun p => if p = (3, 3) then 1 else 0
  | 3 => fun p => if p = (1, 0) then 1 else if p = (0, 2) then -1 else 0
  | 4 => fun p =>
      if p = (0, 0) then -1
      else if p = (1, 1) ∨ p = (0, 1) ∨ p = (0, 2) ∨ p = (2, 1) then 1
      else 0
  | 5 => fun p => if p = (1, 3) ∨ p = (0, 3) then 1 else if p = (3, 0) then -1 else 0

/-- Explicit rank-6 PSD two-ququart interaction achieving `L_min^{1D,open}(4) ≥ 17`. -/
def hQuquartOpen : TwoQuditOp 4 := sumRankOneOpQ rQuquartOpen

lemma hQuquartOpen_posSemidef : hQuquartOpen.PosSemidef :=
  posSemidef_sumRankOneOpQ rQuquartOpen

lemma mem_opKerQ_hQuquartOpen_iff (v : TwoQudit 4) :
    v ∈ opKerQ hQuquartOpen ↔
      v (2, 2) = 0 ∧
      v (2, 3) = 0 ∧
      v (3, 3) = 0 ∧
      v (1, 0) - v (0, 2) = 0 ∧
      v (1, 1) + v (0, 1) - v (0, 0) + v (0, 2) + v (2, 1) = 0 ∧
      v (1, 3) + v (0, 3) - v (3, 0) = 0 := by
  rw [hQuquartOpen, mem_opKerQ_sumRankOneOpQ_iff]
  have h0 : star (rQuquartOpen 0) ⬝ᵥ v = v (2, 2) := by
    simp [dotProduct, rQuquartOpen]
  have h1 : star (rQuquartOpen 1) ⬝ᵥ v = v (2, 3) := by
    simp [dotProduct, rQuquartOpen]
  have h2 : star (rQuquartOpen 2) ⬝ᵥ v = v (3, 3) := by
    simp [dotProduct, rQuquartOpen]
  have h3 : star (rQuquartOpen 3) ⬝ᵥ v = v (1, 0) - v (0, 2) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, rQuquartOpen]; ring
  have h4 : star (rQuquartOpen 4) ⬝ᵥ v =
      v (1, 1) + v (0, 1) - v (0, 0) + v (0, 2) + v (2, 1) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, rQuquartOpen]; ring
  have h5 : star (rQuquartOpen 5) ⬝ᵥ v = v (1, 3) + v (0, 3) - v (3, 0) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, rQuquartOpen]; ring
  constructor
  · intro hall
    exact ⟨by simpa [h0] using hall 0, by simpa [h1] using hall 1, by simpa [h2] using hall 2,
      by simpa [h3] using hall 3, by simpa [h4] using hall 4, by simpa [h5] using hall 5⟩
  · rintro ⟨e0, e1, e2, e3, e4, e5⟩ k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · rwa [h0]
    · rwa [h1]
    · rwa [h2]
    · rwa [h3]
    · rwa [h4]
    · rwa [h5]

/-! ### Part 1: Frustration-Freeness at `L = 16` via Sparse Integer Graded Matrices -/

private def ququartDims : Fin 17 → ℕ :=
  ![1, 4, 10, 20, 33, 45, 52, 56, 57, 55, 49, 39, 26, 14, 7, 3, 1]

private def qM_0_0 : SparseMat := [[(0, 1)]]
private def qM_0_1 : SparseMat := [[(1, 1)]]
private def qM_0_2 : SparseMat := [[(2, 1)]]
private def qM_0_3 : SparseMat := [[(3, 1)]]
private def qM_1_0 : SparseMat := [[(0, 1)], [(2, 1)], [(5, 1)], [(7, 1)]]
private def qM_1_1 : SparseMat := [[(1, 1)], [(0, 1), (1, -1), (2, -1), (6, -1)], [(6, 1)], [(8, 1)]]
private def qM_1_2 : SparseMat := [[(2, 1)], [(4, 1)], [], [(9, 1)]]
private def qM_1_3 : SparseMat := [[(3, 1)], [(3, -1), (7, 1)], [], []]
private def qM_2_0 : SparseMat := [[(1, 2), (3, 2), (11, 2)], [(1, 2)], [(3, 2)], [(5, 2)], [(8, 2)], [(9, 2)], [(11, 2)], [(14, 2)], [(16, 2)], [(18, 2)]]
private def qM_2_1 : SparseMat := [[(0, 2)], [(0, -2), (3, 2), (4, -2), (11, 2)], [(4, 2)], [(6, 2)], [(0, -4), (3, 4), (4, -2), (9, 2), (10, -2)], [(10, 2)], [(9, 2), (10, -2), (11, -2)], [(15, 2)], [(14, 2), (15, -2), (16, -2), (19, -2)], [(19, 2)]]
private def qM_2_2 : SparseMat := [[(1, 2)], [(2, 2)], [], [(7, 2)], [], [(11, 2)], [(13, 2)], [(16, 2)], [(17, 2)], []]
private def qM_2_3 : SparseMat := [[(12, -1), (14, 1)], [(5, 2), (12, 1), (14, -1)], [], [], [], [(12, 2)], [(12, -2)], [], [], []]
private def qM_3_0 : SparseMat := [[(5, 6)], [(1, 6)], [(3, 6)], [(5, 12), (17, -6)], [(5, 6)], [(7, 6)], [(9, 6)], [(11, 6)], [(13, 6)], [(15, 6), (17, 6)], [(15, 6)], [(17, 6)], [(19, 6)], [(22, 6)], [(24, 6), (26, 6), (31, 6)], [(24, 6)], [(26, 6)], [(28, 6)], [(29, 6)], [(31, 6)]]
private def qM_3_1 : SparseMat := [[(1, 6), (2, -12), (4, -6), (5, 6), (18, -6)], [(2, 6)], [(1, 12), (2, -18), (4, -18), (5, 12), (17, -6), (18, -12)], [(4, 6)], [(4, -6), (5, 6), (17, -6)], [(8, 6)], [(7, 6), (8, -6), (9, -6), (12, -6)], [(12, 6)], [(1, 12), (2, -24), (4, -30), (5, 12), (13, 6), (14, -12), (17, 6), (18, -18)], [(14, 6)], [(14, -6), (17, 6), (18, -6)], [(18, 6)], [(20, 6)], [(14, -12), (17, 12), (18, -6)], [(23, 6)], [(23, -6), (26, 6), (27, -6), (31, 6)], [(27, 6)], [(23, -12), (26, 12), (27, -6), (29, 6), (30, -6)], [(30, 6)], [(29, 6), (30, -6), (31, -6)]]
private def qM_3_2 : SparseMat := [[(0, 6)], [], [], [(5, 6)], [(6, 6)], [(9, 6)], [(10, 6)], [], [(5, 6), (17, -6)], [(15, 6)], [(16, 6)], [], [(21, 6)], [], [(24, 6)], [(25, 6)], [], [], [(31, 6)], [(32, 6)]]
private def qM_3_3 : SparseMat := [[(7, -2), (19, -3), (24, 3), (26, 3), (31, 3)], [], [], [(7, 2)], [(7, -2)], [], [], [], [(7, -10), (24, 6), (26, 6), (31, 6)], [], [(19, 6)], [], [], [], [], [], [], [], [], []]
private def qM_4_0 : SparseMat := [[(0, 6)], [(2, 12)], [(2, 6)], [(4, 6)], [], [], [(7, 6)], [(9, 6), (11, 6), (16, 6)], [(9, 6)], [(11, 6)], [(13, 6)], [(14, 6)], [(16, 6)], [(18, 6)], [], [(20, 6)], [(22, 6)], [], [], [], [(26, 6)], [(28, 6)], [(30, 6)], [(36, 6)], [(32, 6)], [(34, 6)], [(36, 12), (42, -6)], [(36, 6)], [(38, 6)], [(40, 6), (42, 6)], [(40, 6)], [(42, 6)], [(44, 6)]]
private def qM_4_1 : SparseMat := [[(1, -18), (2, 12), (6, -30)], [(1, 6)], [(1, -6), (2, 6)], [(1, -30), (2, 12), (4, 6), (6, -66), (23, 12)], [(6, -18), (23, 6)], [(6, 6)], [(6, -30), (23, 12)], [(8, 6)], [(8, -6), (11, 6), (12, -6), (16, 6)], [(12, 6)], [(8, -12), (11, 12), (12, -6), (14, 6), (15, -6)], [(15, 6)], [(14, 6), (15, -6), (16, -6)], [(1, -18), (2, 12), (6, -54), (20, 6), (21, -12)], [(20, 6), (21, -12), (23, -6)], [(21, 6)], [(20, 12), (21, -18), (23, -18)], [(23, 6)], [(23, -6)], [(25, 6)], [(25, -6), (26, -6), (29, -6)], [(29, 6)], [(20, 12), (21, -24), (23, -30), (30, 6)], [(32, 6), (33, -12), (35, -6), (36, 6), (43, -6)], [(33, 6)], [(32, 12), (33, -18), (35, -18), (36, 12), (42, -6), (43, -12)], [(35, 6)], [(35, -6), (36, 6), (42, -6)], [(32, 12), (33, -24), (35, -30), (36, 12), (38, 6), (39, -12), (42, 6), (43, -18)], [(39, 6)], [(39, -6), (42, 6), (43, -6)], [(43, 6)], [(39, -12), (42, 12), (43, -6)]]
private def qM_4_2 : SparseMat := [[], [(2, 6)], [(3, 6)], [(2, 6)], [(5, 6)], [], [], [(9, 6)], [(10, 6)], [], [], [(16, 6)], [(17, 6)], [(18, 6)], [(19, 6)], [], [], [], [(24, 6)], [(26, 6)], [(27, 6)], [], [], [(31, 6)], [], [], [(36, 6)], [(37, 6)], [(36, 6), (42, -6)], [(40, 6)], [(41, 6)], [], []]
private def qM_4_3 : SparseMat := [[], [(32, 1), (36, 2)], [(32, -1), (36, -2)], [(9, 6), (11, 6), (16, 6), (32, -5), (36, -10)], [(9, 2), (11, 2), (16, 2)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_5_0 : SparseMat := [[(0, 2)], [], [], [(3, 2)], [(4, 2)], [(5, 2)], [], [(7, 2)], [(12, 2)], [(12, -4)], [(10, 2)], [(12, 4), (18, -2)], [(12, 2)], [(14, 2)], [(16, 2), (18, 2)], [(16, 2)], [(18, 2)], [(20, 2)], [(21, 2)], [(22, 2)], [(24, 4)], [(24, 2)], [(26, 2)], [], [(28, 2)], [], [(34, -2)], [(31, 2)], [(32, 2)], [(34, 2)], [(36, 2)], [(37, 2)], [], [], [(40, 2)], [], [], [(43, 2)], [(44, 2)], [], [(46, 2)], [(48, 2)], [], [], [(51, 2)]]
private def qM_5_1 : SparseMat := [[(0, 2), (2, -22)], [(2, -6)], [(2, 2)], [(2, -10)], [(2, -18)], [], [], [(7, 2)], [(9, -4), (11, -2), (12, -2), (19, -2)], [(9, 2)], [(9, -6), (11, -6), (12, -4), (18, -2), (19, -4)], [(11, 2)], [(11, -2), (12, 2), (18, -2)], [(9, -8), (11, -10), (12, -4), (14, 2), (15, -4), (18, 2), (19, -6)], [(15, 2)], [(15, -2), (18, 2), (19, -2)], [(19, 2)], [(15, -4), (18, 4), (19, -2)], [(2, -11), (21, 1), (23, -3), (24, 2)], [(23, -6), (24, 4)], [(23, 2)], [(23, -2), (24, 2)], [(23, -10), (24, 4), (26, 2)], [], [], [(30, -2)], [(30, 2)], [(30, -2), (32, 2), (33, -2), (34, -4)], [(33, 2)], [(32, 2), (33, -2), (34, -2)], [(23, -6), (24, 4)], [(38, -6), (42, -10)], [(38, 2)], [(38, -2)], [(38, -10), (40, 2), (42, -22), (49, 4)], [(42, -6), (49, 2)], [(42, 2)], [(42, -10), (49, 4)], [(38, -6), (42, -18), (46, 2), (47, -4)], [(46, 2), (47, -4), (49, -2)], [(47, 2)], [(46, 4), (47, -6), (49, -6)], [(49, 2)], [(49, -2)], [(46, 4), (47, -8), (49, -10), (51, 2)]]
private def qM_5_2 : SparseMat := [[], [(1, 2)], [], [], [(4, 2)], [], [(6, 2)], [], [(8, 2)], [], [], [(12, 2)], [(13, 2)], [(12, 2), (18, -2)], [(16, 2)], [(17, 2)], [], [], [], [], [(24, 2)], [(25, 2)], [(24, 2)], [(27, 2)], [], [(29, 2)], [], [], [(34, 2)], [(35, 2)], [(36, 2)], [], [], [(39, 2)], [], [(41, 2)], [], [], [(44, 2)], [(45, 2)], [], [], [], [(50, 2)], []]
private def qM_5_3 : SparseMat := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_6_0 : SparseMat := [[(0, 6)], [(1, 6)], [], [(3, 6)], [(4, 6)], [(5, 6)], [(6, 6)], [(7, 6)], [(8, 6)], [], [(10, 6)], [], [], [(13, 6)], [(14, 6)], [], [(16, 6)], [(18, 6)], [], [], [(21, 6)], [(22, 12)], [(23, 6)], [], [], [(26, 6)], [(27, 6)], [(28, 6)], [(29, 6)], [(30, 6)], [], [(32, 6)], [(34, 6), (36, 6)], [(34, 6)], [(36, 6)], [(38, 6)], [(39, 6)], [(40, 6)], [], [(42, 6)], [(43, 6)], [(44, 6)], [], [(46, 6)], [(47, 6)], [(48, 6)], [(50, 12)], [(50, 6)], [(52, 6)], [], [(54, 6)], [(55, 6)]]
private def qM_6_1 : SparseMat := [[], [], [], [(3, 6)], [(4, 3)], [(5, 6)], [], [], [(12, 6)], [(12, 12)], [(10, 6), (12, -6), (19, 12)], [(12, -18), (19, 6)], [(12, 6)], [(12, -30), (19, 12)], [(12, -18), (16, 6), (17, -12)], [(16, 6), (17, -12), (19, -6)], [(17, 6)], [(16, 12), (17, -18), (19, -18)], [(19, 6)], [(19, -6)], [(16, 12), (17, -24), (19, -30), (21, 6)], [(22, 4), (25, -22)], [(23, 6), (25, -66)], [(25, -18)], [(25, 6)], [(25, -30)], [(25, -54)], [], [(29, 6)], [(36, -6), (37, 6)], [(36, -6), (37, 6)], [(32, 6), (33, -12), (36, 6), (37, 12)], [(33, 6)], [(33, -6), (36, 6), (37, -6)], [(37, 6)], [(33, -12), (36, 12), (37, -6)], [(25, -33), (39, 3)], [(40, 6)], [], [], [], [], [], [(46, 6)], [(47, 3), (49, -9), (50, 6)], [(49, -18), (50, 12)], [(49, 6)], [(49, -6), (50, 6)], [(49, -30), (50, 12), (52, 6)], [], [], [(49, -18), (50, 12)]]
private def qM_6_2 : SparseMat := [[(0, 6)], [], [(2, 6)], [], [], [], [], [(7, 6)], [], [(9, 6)], [], [(11, 6)], [], [], [(14, 6)], [(15, 6)], [], [], [], [(20, 6)], [], [(22, 6)], [], [(24, 6)], [], [], [(27, 6)], [], [], [], [(31, 6)], [(36, -6)], [(34, 6)], [(35, 6)], [], [], [], [], [(41, 6)], [], [(43, 6)], [], [(45, 6)], [], [], [], [(50, 6)], [(51, 6)], [(50, 6)], [(53, 6)], [], [(55, 6)]]
private def qM_6_3 : SparseMat := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_7_0 : SparseMat := [[(0, 6)], [(1, 6)], [(2, 6)], [(3, 6)], [(4, 12)], [(5, 6)], [(6, 6)], [(7, 6)], [(8, 6)], [(9, 6)], [(10, 6)], [(11, 6)], [], [(13, 6)], [(14, 6)], [(15, 6)], [(17, 12)], [(17, 6)], [(19, 6)], [], [(21, 6)], [(22, 6)], [], [(23, 6)], [(24, 6)], [], [(26, 6)], [(27, 6)], [(28, 6)], [(29, 6)], [(30, 6)], [(31, 6)], [(32, 6)], [], [(34, 6)], [(36, 6)], [], [], [(39, 6)], [(40, 12)], [(41, 6)], [(42, 6)], [(43, 6)], [(44, 6)], [(45, 6)], [(46, 6)], [(47, 6)], [(48, 12)], [(49, 6)], [], [], [(52, 6)], [(53, 6)], [(54, 6)], [(55, 6)], [(56, 6)]]
private def qM_7_1 : SparseMat := [[(0, 3)], [(1, 6)], [], [], [(4, 4)], [], [(6, 6)], [(7, 3)], [(8, 6)], [], [], [], [], [(13, 6)], [(14, 3), (16, -9), (17, 6)], [(16, -18), (17, 12)], [(16, 6)], [(16, -6), (17, 6)], [(16, -30), (17, 12), (19, 6)], [], [], [(16, -18), (17, 12)], [], [], [], [], [(26, 6)], [(27, 3)], [(28, 6)], [], [(30, 6), (37, 12)], [(37, 12)], [(34, 6), (35, -12)], [(34, 6), (35, -12), (37, -6)], [(35, 6)], [(34, 12), (35, -18), (37, -18)], [(37, 6)], [(37, -6)], [(34, 12), (35, -24), (37, -30), (39, 6)], [(40, 4)], [], [], [(43, 6)], [(44, 3)], [(45, 6)], [], [], [(48, 4), (51, -22)], [(49, 6), (51, -66)], [(51, -18)], [(51, 6)], [(51, -30)], [(51, -54)], [], [(55, 6)], [(51, -33), (56, 3)]]
private def qM_7_2 : SparseMat := [[], [], [], [(3, 6)], [(4, 6)], [(5, 6)], [], [], [], [], [(10, 6)], [], [(12, 6)], [], [], [], [(17, 6)], [(18, 6)], [(17, 6)], [(20, 6)], [], [(22, 6)], [], [(23, 6)], [], [(25, 6)], [], [], [], [(29, 6)], [], [], [(32, 6)], [(33, 6)], [], [], [], [(38, 6)], [], [(40, 6)], [(41, 6)], [], [], [], [], [], [(47, 6)], [(48, 6)], [], [(50, 6)], [], [], [(53, 6)], [], [], []]
private def qM_7_3 : SparseMat := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_8_0 : SparseMat := [[(0, 12)], [(1, 6)], [(2, 6)], [(3, 6)], [], [(4, 6)], [(5, 6)], [(6, 12)], [(7, 6)], [(8, 6)], [(9, 6)], [(10, 6)], [(11, 6)], [(12, 6)], [(13, 12)], [(14, 6)], [], [], [(17, 6)], [(18, 6)], [(19, 6)], [(20, 6)], [(21, 6)], [(22, 6)], [(23, 6)], [(24, 6)], [(25, 6)], [(26, 12)], [(27, 6)], [(28, 6)], [(29, 6)], [(30, 6)], [(31, 6)], [(32, 6)], [(34, 12)], [(34, 6)], [(36, 6)], [], [(38, 6)], [(39, 6)], [], [(40, 6)], [(41, 6)], [(42, 6)], [(43, 12)], [(44, 6)], [(45, 6)], [(46, 6)], [], [(47, 6)], [(48, 6)], [], [(50, 6)], [(51, 6)], [(52, 6)], [(53, 6)], [(54, 12)]]
private def qM_8_1 : SparseMat := [[(0, 4)], [], [(2, 6)], [(3, 3)], [], [(4, 3)], [], [(6, 4)], [], [(8, 6)], [(9, 3)], [(10, 6)], [], [], [(13, 4), (16, -22)], [(14, 6), (16, -66)], [(16, -18)], [(16, 6)], [(16, -30)], [(16, -54)], [], [(20, 6)], [(16, -33), (21, 3)], [(22, 3)], [(23, 6)], [], [], [(26, 4)], [], [(28, 3)], [], [(30, 6)], [(31, 3), (33, -9), (34, 6)], [(33, -18), (34, 12)], [(33, 6)], [(33, -6), (34, 6)], [(33, -30), (34, 12), (36, 6)], [], [], [(33, -18), (34, 12)], [], [(40, 3)], [(41, 6)], [], [(43, 4)], [], [(45, 6)], [(46, 3)], [], [], [], [], [(50, 6)], [(51, 3)], [(52, 6)], [], [(54, 4)]]
private def qM_8_2 : SparseMat := [[(0, 6)], [(1, 6)], [], [], [], [], [(5, 6)], [(6, 6)], [(7, 6)], [], [], [], [], [(12, 6)], [(13, 6)], [], [(15, 6)], [], [], [(18, 6)], [], [], [], [], [], [], [(25, 6)], [(26, 6)], [(27, 6)], [], [(29, 6)], [], [], [], [(34, 6)], [(35, 6)], [(34, 6)], [(37, 6)], [], [(39, 6)], [], [], [], [(42, 6)], [(43, 6)], [(44, 6)], [], [], [], [(47, 6)], [], [(49, 6)], [], [], [], [(53, 6)], [(54, 6)]]
private def qM_8_3 : SparseMat := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_9_0 : SparseMat := [[], [(0, 6)], [(1, 6)], [(2, 12)], [(3, 12)], [(4, 6)], [], [(5, 6)], [(6, 6)], [(7, 12)], [(8, 6)], [(9, 6)], [(10, 6)], [], [(11, 6)], [(12, 6)], [], [(14, 6)], [(15, 6)], [(16, 6)], [(17, 6)], [(18, 12)], [(19, 12)], [(20, 6)], [(21, 6)], [(22, 6)], [], [(23, 6)], [(24, 12)], [(25, 6)], [(26, 6)], [(27, 12)], [(28, 6)], [], [], [(31, 6)], [(32, 6)], [(33, 6)], [(34, 6)], [(35, 6)], [(36, 12)], [(37, 6)], [(38, 6)], [], [(39, 6)], [(40, 6)], [(41, 12)], [(42, 6)], [(43, 6)], [(44, 6)], [(45, 6)], [(46, 12)], [(47, 6)], [(48, 6)], []]
private def qM_9_1 : SparseMat := [[], [(0, 3)], [], [(2, 4)], [(3, 4)], [(4, 3)], [], [(5, 3)], [], [(7, 4)], [], [(9, 6)], [(10, 3)], [], [], [], [], [(14, 6)], [(15, 3)], [(16, 6)], [], [(18, 4)], [(19, 4)], [], [(21, 6)], [(22, 3)], [], [(23, 3)], [(24, 4)], [(25, 3)], [], [(27, 4), (30, -22)], [(28, 6), (30, -66)], [(30, -18)], [(30, 6)], [(30, -30)], [(30, -54)], [], [(34, 6)], [(30, -33), (35, 3)], [(36, 4)], [], [(38, 3)], [], [(39, 3)], [], [(41, 4)], [(42, 3)], [(43, 6)], [], [], [(46, 4)], [], [(48, 3)], []]
private def qM_9_2 : SparseMat := [[], [], [(1, 6)], [(2, 6)], [(3, 6)], [], [], [], [(6, 6)], [(7, 6)], [(8, 6)], [], [], [], [(11, 6)], [], [(13, 6)], [], [], [], [(17, 6)], [(18, 6)], [(19, 6)], [(20, 6)], [], [], [], [], [(24, 6)], [], [(26, 6)], [(27, 6)], [], [(29, 6)], [], [], [(32, 6)], [], [], [], [(36, 6)], [(37, 6)], [], [], [], [(40, 6)], [(41, 6)], [], [], [], [(45, 6)], [(46, 6)], [(47, 6)], [], []]
private def qM_9_3 : SparseMat := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_10_0 : SparseMat := [[(0, 12)], [(1, 6)], [], [], [(2, 12)], [(3, 12)], [(4, 6)], [], [(5, 6)], [(6, 6)], [(7, 12)], [(8, 6)], [(9, 6)], [(10, 6)], [(11, 6)], [(12, 12)], [(13, 6)], [(14, 6)], [], [], [(15, 6)], [(16, 6)], [(17, 12)], [(18, 12)], [], [(19, 12)], [(20, 6)], [], [(21, 6)], [(22, 6)], [], [(24, 6)], [(25, 6)], [(26, 6)], [(27, 6)], [(28, 12)], [], [(29, 6)], [(30, 12)], [(31, 12)], [(32, 6)], [], [(33, 12)], [(34, 6)], [(35, 6)], [(36, 6)], [], [(37, 6)], [(38, 12)]]
private def qM_10_1 : SparseMat := [[(0, 4)], [(1, 3)], [], [], [(2, 4)], [(3, 4)], [(4, 3)], [], [(5, 3)], [], [(7, 4)], [(8, 3)], [(9, 6)], [], [], [(12, 4)], [], [(14, 3)], [], [], [(15, 3)], [], [(17, 4)], [(18, 4)], [], [(19, 4)], [(20, 3)], [], [], [], [], [(24, 6)], [(25, 3)], [(26, 6)], [], [(28, 4)], [], [(29, 3)], [(30, 4)], [(31, 4)], [(32, 3)], [], [(33, 4)], [], [(35, 6)], [(36, 3)], [], [(37, 3)], [(38, 4)]]
private def qM_10_2 : SparseMat := [[(0, 6)], [], [], [], [(2, 6)], [(3, 6)], [], [], [], [(6, 6)], [(7, 6)], [], [], [], [(11, 6)], [(12, 6)], [(13, 6)], [], [], [], [], [(16, 6)], [(17, 6)], [(18, 6)], [], [(19, 6)], [], [], [(21, 6)], [], [(23, 6)], [], [], [], [(27, 6)], [(28, 6)], [], [], [(30, 6)], [(31, 6)], [], [], [(33, 6)], [(34, 6)], [], [], [], [], [(38, 6)]]
private def qM_10_3 : SparseMat := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_11_0 : SparseMat := [[], [(0, 12)], [], [], [(1, 12)], [(2, 12)], [(3, 6)], [], [(4, 12)], [(5, 6)], [(6, 6)], [(7, 6)], [], [(8, 6)], [(9, 12)], [(10, 12)], [(11, 6)], [], [], [], [(12, 12)], [(13, 6)], [(14, 6)], [(15, 6)], [(16, 6)], [(17, 12)], [(18, 6)], [(19, 6)], [], [(20, 12)], [], [], [(21, 12)], [], [(22, 6)], [(23, 6)], [(24, 12)], [(25, 12)], []]
private def qM_11_1 : SparseMat := [[], [(0, 4)], [], [], [(1, 4)], [(2, 4)], [(3, 3)], [], [(4, 4)], [], [(6, 6)], [(7, 3)], [], [(8, 3)], [(9, 4)], [(10, 4)], [(11, 3)], [], [], [], [(12, 4)], [(13, 3)], [(14, 6)], [], [], [(17, 4)], [], [(19, 3)], [], [(20, 4)], [], [], [(21, 4)], [], [(22, 3)], [], [(24, 4)], [(25, 4)], []]
private def qM_11_2 : SparseMat := [[], [(0, 6)], [], [], [(1, 6)], [(2, 6)], [], [], [(4, 6)], [(5, 6)], [], [], [], [], [(9, 6)], [(10, 6)], [], [], [], [], [(12, 6)], [], [], [], [(16, 6)], [(17, 6)], [(18, 6)], [], [], [(20, 6)], [], [], [(21, 6)], [], [], [(23, 6)], [(24, 6)], [(25, 6)], []]
private def qM_11_3 : SparseMat := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_12_0 : SparseMat := [[], [], [], [(0, 12)], [], [(1, 6)], [(2, 6)], [(3, 12)], [(4, 12)], [], [], [(5, 12)], [], [(6, 12)], [(7, 6)], [(8, 6)], [(9, 6)], [], [(10, 6)], [(11, 12)], [], [], [(12, 12)], [(13, 6)], [], []]
private def qM_12_1 : SparseMat := [[], [], [], [(0, 4)], [], [(1, 3)], [], [(3, 4)], [(4, 4)], [], [], [(5, 4)], [], [(6, 4)], [], [(8, 6)], [(9, 3)], [], [(10, 3)], [(11, 4)], [], [], [(12, 4)], [(13, 3)], [], []]
private def qM_12_2 : SparseMat := [[], [], [], [(0, 6)], [], [], [(2, 6)], [(3, 6)], [(4, 6)], [], [], [(5, 6)], [], [(6, 6)], [(7, 6)], [], [], [], [], [(11, 6)], [], [], [(12, 6)], [], [], []]
private def qM_12_3 : SparseMat := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_13_0 : SparseMat := [[], [(0, 12)], [(1, 6)], [], [], [], [], [(2, 6)], [(3, 6)], [(4, 12)], [(5, 12)], [], [], [(6, 12)]]
private def qM_13_1 : SparseMat := [[], [(0, 4)], [(1, 3)], [], [], [], [], [(2, 3)], [], [(4, 4)], [(5, 4)], [], [], [(6, 4)]]
private def qM_13_2 : SparseMat := [[], [(0, 6)], [], [], [], [], [], [], [(3, 6)], [(4, 6)], [(5, 6)], [], [], [(6, 6)]]
private def qM_13_3 : SparseMat := [[], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def qM_14_0 : SparseMat := [[], [(0, 12)], [(1, 12)], [(2, 6)], [], [], []]
private def qM_14_1 : SparseMat := [[], [(0, 4)], [(1, 4)], [(2, 3)], [], [], []]
private def qM_14_2 : SparseMat := [[], [(0, 6)], [(1, 6)], [], [], [], []]
private def qM_14_3 : SparseMat := [[], [], [], [], [], [], []]
private def qM_15_0 : SparseMat := [[], [], [(0, 6)]]
private def qM_15_1 : SparseMat := [[], [], [(0, 2)]]
private def qM_15_2 : SparseMat := [[], [], [(0, 3)]]
private def qM_15_3 : SparseMat := [[], [], []]

private def ququartM : Fin 16 → Fin 4 → SparseMat
  | ⟨0, _⟩, ⟨0, _⟩ => qM_0_0
  | ⟨0, _⟩, ⟨1, _⟩ => qM_0_1
  | ⟨0, _⟩, ⟨2, _⟩ => qM_0_2
  | ⟨0, _⟩, ⟨3, _⟩ => qM_0_3
  | ⟨1, _⟩, ⟨0, _⟩ => qM_1_0
  | ⟨1, _⟩, ⟨1, _⟩ => qM_1_1
  | ⟨1, _⟩, ⟨2, _⟩ => qM_1_2
  | ⟨1, _⟩, ⟨3, _⟩ => qM_1_3
  | ⟨2, _⟩, ⟨0, _⟩ => qM_2_0
  | ⟨2, _⟩, ⟨1, _⟩ => qM_2_1
  | ⟨2, _⟩, ⟨2, _⟩ => qM_2_2
  | ⟨2, _⟩, ⟨3, _⟩ => qM_2_3
  | ⟨3, _⟩, ⟨0, _⟩ => qM_3_0
  | ⟨3, _⟩, ⟨1, _⟩ => qM_3_1
  | ⟨3, _⟩, ⟨2, _⟩ => qM_3_2
  | ⟨3, _⟩, ⟨3, _⟩ => qM_3_3
  | ⟨4, _⟩, ⟨0, _⟩ => qM_4_0
  | ⟨4, _⟩, ⟨1, _⟩ => qM_4_1
  | ⟨4, _⟩, ⟨2, _⟩ => qM_4_2
  | ⟨4, _⟩, ⟨3, _⟩ => qM_4_3
  | ⟨5, _⟩, ⟨0, _⟩ => qM_5_0
  | ⟨5, _⟩, ⟨1, _⟩ => qM_5_1
  | ⟨5, _⟩, ⟨2, _⟩ => qM_5_2
  | ⟨5, _⟩, ⟨3, _⟩ => qM_5_3
  | ⟨6, _⟩, ⟨0, _⟩ => qM_6_0
  | ⟨6, _⟩, ⟨1, _⟩ => qM_6_1
  | ⟨6, _⟩, ⟨2, _⟩ => qM_6_2
  | ⟨6, _⟩, ⟨3, _⟩ => qM_6_3
  | ⟨7, _⟩, ⟨0, _⟩ => qM_7_0
  | ⟨7, _⟩, ⟨1, _⟩ => qM_7_1
  | ⟨7, _⟩, ⟨2, _⟩ => qM_7_2
  | ⟨7, _⟩, ⟨3, _⟩ => qM_7_3
  | ⟨8, _⟩, ⟨0, _⟩ => qM_8_0
  | ⟨8, _⟩, ⟨1, _⟩ => qM_8_1
  | ⟨8, _⟩, ⟨2, _⟩ => qM_8_2
  | ⟨8, _⟩, ⟨3, _⟩ => qM_8_3
  | ⟨9, _⟩, ⟨0, _⟩ => qM_9_0
  | ⟨9, _⟩, ⟨1, _⟩ => qM_9_1
  | ⟨9, _⟩, ⟨2, _⟩ => qM_9_2
  | ⟨9, _⟩, ⟨3, _⟩ => qM_9_3
  | ⟨10, _⟩, ⟨0, _⟩ => qM_10_0
  | ⟨10, _⟩, ⟨1, _⟩ => qM_10_1
  | ⟨10, _⟩, ⟨2, _⟩ => qM_10_2
  | ⟨10, _⟩, ⟨3, _⟩ => qM_10_3
  | ⟨11, _⟩, ⟨0, _⟩ => qM_11_0
  | ⟨11, _⟩, ⟨1, _⟩ => qM_11_1
  | ⟨11, _⟩, ⟨2, _⟩ => qM_11_2
  | ⟨11, _⟩, ⟨3, _⟩ => qM_11_3
  | ⟨12, _⟩, ⟨0, _⟩ => qM_12_0
  | ⟨12, _⟩, ⟨1, _⟩ => qM_12_1
  | ⟨12, _⟩, ⟨2, _⟩ => qM_12_2
  | ⟨12, _⟩, ⟨3, _⟩ => qM_12_3
  | ⟨13, _⟩, ⟨0, _⟩ => qM_13_0
  | ⟨13, _⟩, ⟨1, _⟩ => qM_13_1
  | ⟨13, _⟩, ⟨2, _⟩ => qM_13_2
  | ⟨13, _⟩, ⟨3, _⟩ => qM_13_3
  | ⟨14, _⟩, ⟨0, _⟩ => qM_14_0
  | ⟨14, _⟩, ⟨1, _⟩ => qM_14_1
  | ⟨14, _⟩, ⟨2, _⟩ => qM_14_2
  | ⟨14, _⟩, ⟨3, _⟩ => qM_14_3
  | ⟨15, _⟩, ⟨0, _⟩ => qM_15_0
  | ⟨15, _⟩, ⟨1, _⟩ => qM_15_1
  | ⟨15, _⟩, ⟨2, _⟩ => qM_15_2
  | ⟨15, _⟩, ⟨3, _⟩ => qM_15_3
  | _, _ => []

private def ququartTau : ℕ → ℤ := fun i => if i == 0 then 1 else 0

private def qRel0 : List (ℤ × Fin 4 × Fin 4) := [(1, 2, 2)]
private def qRel1 : List (ℤ × Fin 4 × Fin 4) := [(1, 2, 3)]
private def qRel2 : List (ℤ × Fin 4 × Fin 4) := [(1, 3, 3)]
private def qRel3 : List (ℤ × Fin 4 × Fin 4) := [(1, 1, 0), (-1, 0, 2)]
private def qRel4 : List (ℤ × Fin 4 × Fin 4) := [(1, 1, 1), (1, 0, 1), (-1, 0, 0), (1, 0, 2), (1, 2, 1)]
private def qRel5 : List (ℤ × Fin 4 × Fin 4) := [(1, 1, 3), (1, 0, 3), (-1, 3, 0)]

private lemma ququart_col_bounded : ∀ (k : Fin 16) (a : Fin 4), matColBounded (ququartDims k.succ) (ququartM k a) = true := by
  decide

private lemma qBond_0 :
    checkBondRel4 (ququartDims ⟨0, by decide⟩) (ququartM ⟨0, by decide⟩) (ququartM ⟨1, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨0, by decide⟩) (ququartM ⟨0, by decide⟩) (ququartM ⟨1, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨0, by decide⟩) (ququartM ⟨0, by decide⟩) (ququartM ⟨1, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨0, by decide⟩) (ququartM ⟨0, by decide⟩) (ququartM ⟨1, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨0, by decide⟩) (ququartM ⟨0, by decide⟩) (ququartM ⟨1, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨0, by decide⟩) (ququartM ⟨0, by decide⟩) (ququartM ⟨1, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_1 :
    checkBondRel4 (ququartDims ⟨1, by decide⟩) (ququartM ⟨1, by decide⟩) (ququartM ⟨2, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨1, by decide⟩) (ququartM ⟨1, by decide⟩) (ququartM ⟨2, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨1, by decide⟩) (ququartM ⟨1, by decide⟩) (ququartM ⟨2, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨1, by decide⟩) (ququartM ⟨1, by decide⟩) (ququartM ⟨2, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨1, by decide⟩) (ququartM ⟨1, by decide⟩) (ququartM ⟨2, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨1, by decide⟩) (ququartM ⟨1, by decide⟩) (ququartM ⟨2, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_2 :
    checkBondRel4 (ququartDims ⟨2, by decide⟩) (ququartM ⟨2, by decide⟩) (ququartM ⟨3, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨2, by decide⟩) (ququartM ⟨2, by decide⟩) (ququartM ⟨3, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨2, by decide⟩) (ququartM ⟨2, by decide⟩) (ququartM ⟨3, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨2, by decide⟩) (ququartM ⟨2, by decide⟩) (ququartM ⟨3, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨2, by decide⟩) (ququartM ⟨2, by decide⟩) (ququartM ⟨3, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨2, by decide⟩) (ququartM ⟨2, by decide⟩) (ququartM ⟨3, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_3 :
    checkBondRel4 (ququartDims ⟨3, by decide⟩) (ququartM ⟨3, by decide⟩) (ququartM ⟨4, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨3, by decide⟩) (ququartM ⟨3, by decide⟩) (ququartM ⟨4, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨3, by decide⟩) (ququartM ⟨3, by decide⟩) (ququartM ⟨4, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨3, by decide⟩) (ququartM ⟨3, by decide⟩) (ququartM ⟨4, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨3, by decide⟩) (ququartM ⟨3, by decide⟩) (ququartM ⟨4, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨3, by decide⟩) (ququartM ⟨3, by decide⟩) (ququartM ⟨4, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_4 :
    checkBondRel4 (ququartDims ⟨4, by decide⟩) (ququartM ⟨4, by decide⟩) (ququartM ⟨5, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨4, by decide⟩) (ququartM ⟨4, by decide⟩) (ququartM ⟨5, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨4, by decide⟩) (ququartM ⟨4, by decide⟩) (ququartM ⟨5, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨4, by decide⟩) (ququartM ⟨4, by decide⟩) (ququartM ⟨5, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨4, by decide⟩) (ququartM ⟨4, by decide⟩) (ququartM ⟨5, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨4, by decide⟩) (ququartM ⟨4, by decide⟩) (ququartM ⟨5, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_5 :
    checkBondRel4 (ququartDims ⟨5, by decide⟩) (ququartM ⟨5, by decide⟩) (ququartM ⟨6, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨5, by decide⟩) (ququartM ⟨5, by decide⟩) (ququartM ⟨6, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨5, by decide⟩) (ququartM ⟨5, by decide⟩) (ququartM ⟨6, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨5, by decide⟩) (ququartM ⟨5, by decide⟩) (ququartM ⟨6, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨5, by decide⟩) (ququartM ⟨5, by decide⟩) (ququartM ⟨6, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨5, by decide⟩) (ququartM ⟨5, by decide⟩) (ququartM ⟨6, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_6 :
    checkBondRel4 (ququartDims ⟨6, by decide⟩) (ququartM ⟨6, by decide⟩) (ququartM ⟨7, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨6, by decide⟩) (ququartM ⟨6, by decide⟩) (ququartM ⟨7, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨6, by decide⟩) (ququartM ⟨6, by decide⟩) (ququartM ⟨7, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨6, by decide⟩) (ququartM ⟨6, by decide⟩) (ququartM ⟨7, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨6, by decide⟩) (ququartM ⟨6, by decide⟩) (ququartM ⟨7, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨6, by decide⟩) (ququartM ⟨6, by decide⟩) (ququartM ⟨7, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_7 :
    checkBondRel4 (ququartDims ⟨7, by decide⟩) (ququartM ⟨7, by decide⟩) (ququartM ⟨8, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨7, by decide⟩) (ququartM ⟨7, by decide⟩) (ququartM ⟨8, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨7, by decide⟩) (ququartM ⟨7, by decide⟩) (ququartM ⟨8, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨7, by decide⟩) (ququartM ⟨7, by decide⟩) (ququartM ⟨8, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨7, by decide⟩) (ququartM ⟨7, by decide⟩) (ququartM ⟨8, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨7, by decide⟩) (ququartM ⟨7, by decide⟩) (ququartM ⟨8, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_8 :
    checkBondRel4 (ququartDims ⟨8, by decide⟩) (ququartM ⟨8, by decide⟩) (ququartM ⟨9, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨8, by decide⟩) (ququartM ⟨8, by decide⟩) (ququartM ⟨9, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨8, by decide⟩) (ququartM ⟨8, by decide⟩) (ququartM ⟨9, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨8, by decide⟩) (ququartM ⟨8, by decide⟩) (ququartM ⟨9, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨8, by decide⟩) (ququartM ⟨8, by decide⟩) (ququartM ⟨9, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨8, by decide⟩) (ququartM ⟨8, by decide⟩) (ququartM ⟨9, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_9 :
    checkBondRel4 (ququartDims ⟨9, by decide⟩) (ququartM ⟨9, by decide⟩) (ququartM ⟨10, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨9, by decide⟩) (ququartM ⟨9, by decide⟩) (ququartM ⟨10, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨9, by decide⟩) (ququartM ⟨9, by decide⟩) (ququartM ⟨10, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨9, by decide⟩) (ququartM ⟨9, by decide⟩) (ququartM ⟨10, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨9, by decide⟩) (ququartM ⟨9, by decide⟩) (ququartM ⟨10, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨9, by decide⟩) (ququartM ⟨9, by decide⟩) (ququartM ⟨10, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_10 :
    checkBondRel4 (ququartDims ⟨10, by decide⟩) (ququartM ⟨10, by decide⟩) (ququartM ⟨11, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨10, by decide⟩) (ququartM ⟨10, by decide⟩) (ququartM ⟨11, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨10, by decide⟩) (ququartM ⟨10, by decide⟩) (ququartM ⟨11, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨10, by decide⟩) (ququartM ⟨10, by decide⟩) (ququartM ⟨11, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨10, by decide⟩) (ququartM ⟨10, by decide⟩) (ququartM ⟨11, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨10, by decide⟩) (ququartM ⟨10, by decide⟩) (ququartM ⟨11, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_11 :
    checkBondRel4 (ququartDims ⟨11, by decide⟩) (ququartM ⟨11, by decide⟩) (ququartM ⟨12, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨11, by decide⟩) (ququartM ⟨11, by decide⟩) (ququartM ⟨12, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨11, by decide⟩) (ququartM ⟨11, by decide⟩) (ququartM ⟨12, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨11, by decide⟩) (ququartM ⟨11, by decide⟩) (ququartM ⟨12, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨11, by decide⟩) (ququartM ⟨11, by decide⟩) (ququartM ⟨12, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨11, by decide⟩) (ququartM ⟨11, by decide⟩) (ququartM ⟨12, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_12 :
    checkBondRel4 (ququartDims ⟨12, by decide⟩) (ququartM ⟨12, by decide⟩) (ququartM ⟨13, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨12, by decide⟩) (ququartM ⟨12, by decide⟩) (ququartM ⟨13, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨12, by decide⟩) (ququartM ⟨12, by decide⟩) (ququartM ⟨13, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨12, by decide⟩) (ququartM ⟨12, by decide⟩) (ququartM ⟨13, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨12, by decide⟩) (ququartM ⟨12, by decide⟩) (ququartM ⟨13, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨12, by decide⟩) (ququartM ⟨12, by decide⟩) (ququartM ⟨13, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_13 :
    checkBondRel4 (ququartDims ⟨13, by decide⟩) (ququartM ⟨13, by decide⟩) (ququartM ⟨14, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨13, by decide⟩) (ququartM ⟨13, by decide⟩) (ququartM ⟨14, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨13, by decide⟩) (ququartM ⟨13, by decide⟩) (ququartM ⟨14, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨13, by decide⟩) (ququartM ⟨13, by decide⟩) (ququartM ⟨14, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨13, by decide⟩) (ququartM ⟨13, by decide⟩) (ququartM ⟨14, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨13, by decide⟩) (ququartM ⟨13, by decide⟩) (ququartM ⟨14, by decide⟩) qRel5 = true := by
  decide
private lemma qBond_14 :
    checkBondRel4 (ququartDims ⟨14, by decide⟩) (ququartM ⟨14, by decide⟩) (ququartM ⟨15, by decide⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims ⟨14, by decide⟩) (ququartM ⟨14, by decide⟩) (ququartM ⟨15, by decide⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims ⟨14, by decide⟩) (ququartM ⟨14, by decide⟩) (ququartM ⟨15, by decide⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims ⟨14, by decide⟩) (ququartM ⟨14, by decide⟩) (ququartM ⟨15, by decide⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims ⟨14, by decide⟩) (ququartM ⟨14, by decide⟩) (ququartM ⟨15, by decide⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims ⟨14, by decide⟩) (ququartM ⟨14, by decide⟩) (ququartM ⟨15, by decide⟩) qRel5 = true := by
  decide

private lemma qBond_all (i : Fin 16) (hi : i.val + 1 < 16) :
    checkBondRel4 (ququartDims i.castSucc) (ququartM i) (ququartM ⟨i.val + 1, hi⟩) qRel0 = true ∧
    checkBondRel4 (ququartDims i.castSucc) (ququartM i) (ququartM ⟨i.val + 1, hi⟩) qRel1 = true ∧
    checkBondRel4 (ququartDims i.castSucc) (ququartM i) (ququartM ⟨i.val + 1, hi⟩) qRel2 = true ∧
    checkBondRel4 (ququartDims i.castSucc) (ququartM i) (ququartM ⟨i.val + 1, hi⟩) qRel3 = true ∧
    checkBondRel4 (ququartDims i.castSucc) (ququartM i) (ququartM ⟨i.val + 1, hi⟩) qRel4 = true ∧
    checkBondRel4 (ququartDims i.castSucc) (ququartM i) (ququartM ⟨i.val + 1, hi⟩) qRel5 = true := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hi
  have hiv15 : iv < 15 := by omega
  interval_cases iv
  · exact qBond_0
  · exact qBond_1
  · exact qBond_2
  · exact qBond_3
  · exact qBond_4
  · exact qBond_5
  · exact qBond_6
  · exact qBond_7
  · exact qBond_8
  · exact qBond_9
  · exact qBond_10
  · exact qBond_11
  · exact qBond_12
  · exact qBond_13
  · exact qBond_14

private def ququartWitnessWord : Fin 16 → Fin 4 := ![2, 0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2]

private lemma ququartWitness_ne_zero : evalSparseGraded ququartM ququartTau ququartWitnessWord ≠ 0 := by
  decide

/-- `hQuquartOpen` is frustration-free on the open chain of length `L = 16`. -/
theorem isFF1DOpenQ_hQuquartOpen_16 : IsFF1DOpenQ hQuquartOpen 16 := by
  let ψ : QState 4 (Fin 16) := fun s => (evalSparseGraded ququartM ququartTau s : ℂ)
  refine ⟨ψ, fun h0 => ququartWitness_ne_zero (Int.cast_eq_zero.mp (congr_fun h0 ququartWitnessWord)), fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff hQuquartOpen hne]
  intro t
  rw [mem_opKerQ_hQuquartOpen_iff]
  have hb := qBond_all i hi
  have h0 := evalSparseGraded_bond_rel_zero ququartDims ququartM ququartTau (by decide) ququart_col_bounded i hi qRel0 hb.1 t
  have h1 := evalSparseGraded_bond_rel_zero ququartDims ququartM ququartTau (by decide) ququart_col_bounded i hi qRel1 hb.2.1 t
  have h2 := evalSparseGraded_bond_rel_zero ququartDims ququartM ququartTau (by decide) ququart_col_bounded i hi qRel2 hb.2.2.1 t
  have h3 := evalSparseGraded_bond_rel_zero ququartDims ququartM ququartTau (by decide) ququart_col_bounded i hi qRel3 hb.2.2.2.1 t
  have h4 := evalSparseGraded_bond_rel_zero ququartDims ququartM ququartTau (by decide) ququart_col_bounded i hi qRel4 hb.2.2.2.2.1 t
  have h5 := evalSparseGraded_bond_rel_zero ququartDims ququartM ququartTau (by decide) ququart_col_bounded i hi qRel5 hb.2.2.2.2.2 t
  simp only [qRel0, qRel1, qRel2, qRel3, qRel4, qRel5, evalRelList4, one_mul, neg_mul, add_zero] at h0 h1 h2 h3 h4 h5
  have c0 : (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 2 2) : ℂ) = 0 := by exact_mod_cast h0
  have c1 : (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 2 3) : ℂ) = 0 := by exact_mod_cast h1
  have c2 : (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 3 3) : ℂ) = 0 := by exact_mod_cast h2
  have c3 : (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 1 0) : ℂ) + -(evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 2) : ℂ) = 0 := by exact_mod_cast h3
  have c4 : (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 1 1) : ℂ) + ((evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 1) : ℂ) + (-(evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 0) : ℂ) + ((evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 2) : ℂ) + (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 2 1) : ℂ)))) = 0 := by exact_mod_cast h4
  have c5 : (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 1 3) : ℂ) + ((evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 3) : ℂ) + -(evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 3 0) : ℂ)) = 0 := by exact_mod_cast h5
  refine ⟨c0, c1, c2, ?_, ?_, ?_⟩
  · change (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 1 0) : ℂ) - (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 2) : ℂ) = 0; linear_combination c3
  · change (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 1 1) : ℂ) + (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 1) : ℂ) - (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 0) : ℂ) + (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 2) : ℂ) + (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 2 1) : ℂ) = 0; linear_combination c4
  · change (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 1 3) : ℂ) + (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 0 3) : ℂ) - (evalSparseGraded ququartM ququartTau (setTwoQ t i ⟨i.val + 1, hi⟩ 3 0) : ℂ) = 0; linear_combination c5

/-! ### Part 2: Frustration at `L = 17` via Exact 26-Element Reduced Gröbner Basis -/

private def ordQuquart : Fin 4 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | 3 => 0

private def qP0 : Poly4 := [(1, [2, 2])]
private def qP1 : Poly4 := [(1, [2, 3])]
private def qP2 : Poly4 := [(1, [3, 3])]
private def qP3 : Poly4 := [(1, [1, 0]), (-1, [0, 2])]
private def qP4 : Poly4 := [(1, [1, 1]), (1, [0, 1]), (-1, [0, 0]), (1, [0, 2]), (1, [2, 1])]
private def qP5 : Poly4 := [(1, [1, 3]), (1, [0, 3]), (-1, [3, 0])]
private def qP6 : Poly4 := [(1, [3, 0, 3])]
private def qP7 : Poly4 := [(2, [0, 0, 3]), (1, [2, 0, 3]), (-1, [3, 0, 0])]
private def qP8 : Poly4 := [(1, [0, 0, 0]), (-1, [0, 0, 2]), (-1, [0, 2, 0]), (-1, [2, 0, 2])]
private def qP9 : Poly4 := [(1, [1, 2, 1]), (2, [0, 0, 1]), (-1, [0, 0, 0]), (1, [0, 0, 2]), (1, [0, 2, 1]), (-1, [0, 2, 0]), (1, [2, 0, 1]), (-1, [2, 0, 0]), (1, [2, 0, 2])]
private def qP10 : Poly4 := [(1, [3, 2, 0, 3])]
private def qP11 : Poly4 := [(3, [0, 2, 0, 3]), (-1, [0, 3, 0, 0])]
private def qP12 : Poly4 := [(1, [0, 2, 0, 0]), (-2, [0, 2, 0, 2]), (1, [2, 0, 2, 0])]
private def qP13 : Poly4 := [(3, [1, 2, 0, 3]), (5, [0, 3, 0, 0]), (-3, [3, 0, 0, 2]), (-3, [3, 0, 2, 0]), (-3, [3, 2, 0, 2])]
private def qP14 : Poly4 := [(1, [1, 2, 0, 2]), (-1, [0, 2, 0, 2]), (1, [2, 0, 2, 0])]
private def qP15 : Poly4 := [(1, [1, 2, 0, 1]), (-1, [1, 2, 0, 0]), (1, [1, 2, 0, 2]), (4, [0, 0, 2, 1]), (-2, [0, 0, 2, 0]), (5, [0, 2, 0, 1]), (-3, [0, 2, 0, 2]), (2, [2, 0, 0, 1]), (3, [2, 0, 2, 1])]
private def qP16 : Poly4 := [(1, [2, 0, 3, 0, 0])]
private def qP17 : Poly4 := [(1, [2, 0, 2, 0, 2])]
private def qP18 : Poly4 := [(1, [0, 2, 0, 2, 0])]
private def qP19 : Poly4 := [(2, [1, 2, 0, 0, 1]), (6, [0, 0, 2, 0, 1]), (-4, [0, 0, 2, 0, 2]), (18, [0, 2, 0, 2, 1]), (-3, [0, 2, 0, 2, 0]), (4, [2, 0, 0, 2, 1]), (-2, [2, 0, 0, 2, 0]), (-3, [2, 0, 2, 0, 2])]
private def qP20 : Poly4 := [(1, [3, 0, 0, 2, 0, 2])]
private def qP21 : Poly4 := [(1, [2, 0, 3, 0, 2, 0]), (1, [2, 0, 3, 2, 0, 2])]
private def qP22 : Poly4 := [(1, [0, 3, 0, 0, 2, 0]), (2, [0, 3, 0, 2, 0, 2])]
private def qP23 : Poly4 := [(2, [1, 2, 0, 0, 2, 1]), (-1, [1, 2, 0, 0, 2, 0]), (11, [0, 0, 2, 0, 2, 1]), (3, [2, 0, 0, 2, 0, 1]), (-2, [2, 0, 0, 2, 0, 2])]
private def qP24 : Poly4 := [(3, [1, 2, 0, 0, 2, 0, 1]), (-2, [1, 2, 0, 0, 2, 0, 2]), (11, [2, 0, 0, 2, 0, 2, 1])]
private def qP25 : Poly4 := [(1, [1, 2, 0, 0, 2, 0, 2, 1])]

private def qGBList : List (ℕ × Poly4) := [
  (2, qP0),
  (2, qP1),
  (2, qP2),
  (2, qP3),
  (2, qP4),
  (2, qP5),
  (3, qP6),
  (3, qP7),
  (3, qP8),
  (3, qP9),
  (4, qP10),
  (4, qP11),
  (4, qP12),
  (4, qP13),
  (4, qP14),
  (4, qP15),
  (5, qP16),
  (5, qP17),
  (5, qP18),
  (5, qP19),
  (6, qP20),
  (6, qP21),
  (6, qP22),
  (6, qP23),
  (7, qP24),
  (8, qP25)
]

private def qComb6 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(1, 2, [0], []), (1, 2, [1], []), (-1, 5, [], [3])]
private def qComb7 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(1, 1, [], [0]), (-1, 3, [], [3]), (-1, 4, [], [3]), (1, 5, [], [0]), (1, 5, [0], []), (1, 5, [1], []), (1, 5, [2], [])]
private def qComb8 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(1, 0, [0], []), (1, 3, [], [2]), (1, 3, [0], []), (1, 3, [1], []), (1, 3, [2], []), (-1, 4, [], [0])]
private def qComb9 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(-1, 0, [], [1]), (-1, 0, [0], []), (1, 3, [], [0]), (-1, 3, [], [1]), (-1, 3, [], [2]), (-1, 4, [], [1]), (1, 4, [0], []), (1, 4, [1], []), (1, 4, [2], [])]
private def qComb10 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(1, 2, [], [0, 0]), (2, 5, [], [0, 3]), (-2, 6, [0], []), (-2, 6, [1], []), (1, 7, [3], [])]
private def qComb11 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(-2, 1, [0, 0], []), (-2, 1, [2, 0], []), (1, 7, [0], []), (-2, 8, [], [3])]
private def qComb12 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(1, 0, [0, 0], []), (1, 0, [2, 0], []), (-1, 8, [], [0]), (1, 8, [], [2]), (1, 8, [0], [])]
private def qComb13 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(4, 1, [0, 0], []), (4, 1, [2, 0], []), (-6, 3, [], [0, 3]), (3, 5, [], [0, 0]), (-2, 7, [0], []), (3, 7, [1], []), (4, 8, [], [3]), (3, 8, [3], [])]
private def qComb14 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(-1, 0, [0], [0]), (1, 0, [0, 0], []), (1, 0, [2, 0], []), (1, 3, [], [0, 0]), (-1, 3, [], [0, 2]), (-1, 3, [], [2, 0]), (-1, 8, [], [0]), (1, 8, [], [2]), (1, 8, [0], []), (-1, 8, [1], [])]
private def qComb15 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(1, 0, [], [0, 0]), (-1, 0, [], [0, 1]), (1, 0, [0], [0]), (2, 0, [0, 0], []), (2, 0, [2, 0], []), (1, 3, [], [0, 0]), (-2, 3, [], [0, 1]), (-1, 3, [], [0, 2]), (1, 3, [], [2, 0]), (-1, 3, [], [2, 1]), (-1, 4, [], [2, 1]), (-2, 8, [], [0]), (-2, 8, [], [1]), (2, 8, [], [2]), (3, 8, [0], []), (1, 8, [2], []), (1, 9, [0], []), (1, 9, [1], []), (1, 9, [2], [])]
private def qComb16 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(3, 0, [0], [0, 3]), (3, 0, [3, 0, 0], []), (3, 0, [3, 2, 0], []), (3, 1, [], [0, 0, 2]), (3, 1, [], [0, 2, 0]), (3, 1, [], [2, 0, 2]), (-5, 1, [0], [0, 0]), (-5, 3, [], [3, 0, 0]), (-3, 4, [], [2, 0, 3]), (3, 5, [], [0, 0, 2]), (3, 5, [], [0, 2, 0]), (3, 5, [], [2, 0, 2]), (-3, 7, [], [0, 0]), (-3, 8, [3], [0]), (3, 8, [3], [2]), (-1, 11, [0], []), (-3, 12, [3], []), (1, 13, [0], []), (1, 13, [1], []), (1, 13, [2], [])]
private def qComb17 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(2, 0, [0], [0, 0]), (-2, 0, [0], [0, 2]), (2, 3, [], [2, 0, 0]), (-3, 3, [], [2, 0, 2]), (-1, 4, [], [2, 0, 2]), (-2, 12, [1], []), (-1, 12, [2], []), (1, 14, [], [0]), (1, 14, [0], []), (1, 14, [1], []), (1, 14, [2], [])]
private def qComb18 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(-1, 0, [], [0, 2, 0]), (3, 0, [0], [0, 0]), (-2, 0, [0], [0, 2]), (3, 3, [], [2, 0, 0]), (-4, 3, [], [2, 0, 2]), (-2, 4, [], [2, 0, 2]), (-3, 12, [1], []), (-1, 12, [2], []), (1, 14, [], [0]), (2, 14, [0], []), (2, 14, [1], []), (2, 14, [2], [])]
private def qComb19 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(-2, 0, [], [0, 0, 1]), (-3, 0, [], [0, 2, 1]), (-1, 0, [0], [0, 0]), (-4, 0, [0], [0, 1]), (4, 0, [0], [0, 2]), (2, 0, [0, 0], [0]), (-4, 0, [0, 0], [1]), (2, 0, [2, 0], [0]), (-4, 0, [2, 0], [1]), (2, 3, [], [0, 2, 0]), (-4, 3, [], [0, 2, 1]), (-5, 3, [], [2, 0, 1]), (3, 3, [], [2, 0, 2]), (1, 4, [], [2, 0, 0]), (-1, 4, [], [2, 0, 1]), (-1, 4, [], [2, 0, 2]), (2, 8, [], [2, 0]), (-4, 8, [], [2, 1]), (-2, 12, [], [1]), (1, 12, [0], []), (-3, 14, [], [1]), (1, 15, [0], []), (1, 15, [1], []), (1, 15, [2], [])]
private def qComb20 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(9, 0, [], [0, 3, 0, 0]), (15, 0, [3], [0, 2, 0]), (-15, 0, [3, 0], [0, 2]), (9, 0, [3, 0, 0], [0]), (-12, 0, [3, 0, 2, 0], []), (9, 0, [3, 2, 0], [0]), (-9, 1, [], [0, 0, 0, 0]), (9, 1, [0], [0, 0, 2]), (9, 1, [0], [0, 2, 0]), (9, 1, [0], [2, 0, 2]), (9, 1, [1], [0, 0, 2]), (9, 1, [1], [0, 2, 0]), (9, 1, [1], [2, 0, 2]), (9, 7, [], [0, 0, 2]), (9, 7, [], [0, 2, 0]), (9, 7, [], [2, 0, 2]), (-15, 7, [0], [0, 0]), (-9, 7, [2], [0, 0]), (-9, 8, [], [2, 0, 3]), (9, 8, [3], [0, 2]), (9, 8, [3], [2, 0]), (-15, 8, [3, 0, 2], []), (-9, 9, [], [2, 0, 3]), (-10, 11, [], [0, 0]), (-6, 11, [0, 2], []), (-3, 11, [2, 0], []), (-6, 12, [3], [2]), (-15, 12, [3, 0], []), (-15, 12, [3, 2], []), (-5, 13, [], [0, 0]), (6, 13, [0, 0], []), (3, 13, [0, 2], []), (3, 13, [1, 2], []), (3, 13, [2, 0], []), (24, 16, [0], []), (-15, 17, [3], []), (9, 18, [3], [])]
private def qComb21 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(-1, 8, [2, 0, 3], []), (1, 16, [], [0]), (-1, 16, [], [2])]
private def qComb22 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(-1, 8, [0, 3], [0]), (-1, 11, [], [0, 0]), (-1, 12, [0, 3], []), (3, 16, [0], [])]
private def qComb23 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(2, 0, [], [0, 0, 2, 0]), (-4, 0, [], [0, 0, 2, 1]), (6, 0, [], [0, 2, 0, 2]), (2, 0, [0], [0, 0, 1]), (3, 0, [0], [0, 2, 0]), (-18, 0, [0], [0, 2, 1]), (-6, 0, [0, 0], [0, 1]), (4, 0, [0, 0], [0, 2]), (4, 0, [0, 2, 0], [0]), (-8, 0, [0, 2, 0], [1]), (-6, 0, [2, 0], [0, 1]), (4, 0, [2, 0], [0, 2]), (-6, 0, [2, 0, 2, 0], []), (-6, 3, [], [0, 2, 0, 1]), (4, 3, [], [0, 2, 0, 2]), (3, 3, [], [2, 0, 2, 0]), (-18, 3, [], [2, 0, 2, 1]), (-2, 4, [], [2, 0, 0, 1]), (-6, 8, [], [2, 0, 1]), (4, 8, [], [2, 0, 2]), (2, 12, [], [2, 0]), (-4, 12, [], [2, 1]), (-2, 12, [0], [1]), (-3, 12, [2], [2]), (3, 14, [], [0, 2]), (1, 17, [], [0]), (-14, 17, [], [1]), (14, 17, [0], []), (-10, 18, [], [1]), (3, 18, [0], []), (1, 19, [0], []), (1, 19, [1], []), (1, 19, [2], [])]
private def qComb24 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(-3, 0, [], [0, 0, 2, 0, 1]), (2, 0, [], [0, 0, 2, 0, 2]), (-1, 0, [0], [0, 0, 2, 0]), (2, 0, [0], [0, 0, 2, 1]), (-11, 0, [0, 0], [0, 2, 1]), (2, 0, [0, 0, 2, 0], [0]), (-4, 0, [0, 0, 2, 0], [1]), (-6, 0, [0, 2, 0], [0, 1]), (4, 0, [0, 2, 0], [0, 2]), (-11, 0, [2, 0], [0, 2, 1]), (-11, 3, [], [0, 2, 0, 2, 1]), (1, 4, [], [2, 0, 0, 2, 0]), (-2, 4, [], [2, 0, 0, 2, 1]), (-11, 8, [], [2, 0, 2, 1]), (-3, 12, [], [2, 0, 1]), (2, 12, [], [2, 0, 2]), (1, 12, [0], [2, 0]), (-2, 12, [0], [2, 1]), (3, 17, [], [0, 1]), (-2, 17, [], [0, 2]), (-1, 17, [0], [0]), (-20, 17, [0], [1]), (1, 23, [0], []), (1, 23, [1], []), (1, 23, [2], [])]
private def qComb25 : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) := [(-11, 0, [], [0, 0, 2, 0, 2, 1]), (3, 0, [0], [0, 0, 2, 0, 1]), (-2, 0, [0], [0, 0, 2, 0, 2]), (-6, 0, [0, 0, 2, 0], [0, 1]), (4, 0, [0, 0, 2, 0], [0, 2]), (-22, 0, [0, 2, 0], [0, 2, 1]), (-3, 4, [], [2, 0, 0, 2, 0, 1]), (2, 4, [], [2, 0, 0, 2, 0, 2]), (-11, 12, [], [2, 0, 2, 1]), (-3, 12, [0], [2, 0, 1]), (2, 12, [0], [2, 0, 2]), (11, 17, [], [0, 2, 1]), (3, 17, [0], [0, 1]), (-2, 17, [0], [0, 2]), (1, 24, [0], []), (1, 24, [1], []), (1, 24, [2], [])]

private lemma qCert_6_ok :
    validComb4 3 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5)] qComb6 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5)] qComb6 .empty = normPoly4 (scalePoly4 1 qP6) := by
  decide
private lemma qCert_7_ok :
    validComb4 3 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6)] qComb7 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6)] qComb7 .empty = normPoly4 (scalePoly4 1 qP7) := by
  decide
private lemma qCert_8_ok :
    validComb4 3 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7)] qComb8 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7)] qComb8 .empty = normPoly4 (scalePoly4 1 qP8) := by
  decide
private lemma qCert_9_ok :
    validComb4 3 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8)] qComb9 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8)] qComb9 .empty = normPoly4 (scalePoly4 1 qP9) := by
  decide
private lemma qCert_10_ok :
    validComb4 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9)] qComb10 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9)] qComb10 .empty = normPoly4 (scalePoly4 1 qP10) := by
  decide
private lemma qCert_11_ok :
    validComb4 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10)] qComb11 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10)] qComb11 .empty = normPoly4 (scalePoly4 1 qP11) := by
  decide
private lemma qCert_12_ok :
    validComb4 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11)] qComb12 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11)] qComb12 .empty = normPoly4 (scalePoly4 1 qP12) := by
  decide
private lemma qCert_13_ok :
    validComb4 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12)] qComb13 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12)] qComb13 .empty = normPoly4 (scalePoly4 1 qP13) := by
  decide
private lemma qCert_14_ok :
    validComb4 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13)] qComb14 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13)] qComb14 .empty = normPoly4 (scalePoly4 1 qP14) := by
  decide
private lemma qCert_15_ok :
    validComb4 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14)] qComb15 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14)] qComb15 .empty = normPoly4 (scalePoly4 1 qP15) := by
  decide
private lemma qCert_16_ok :
    validComb4 5 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15)] qComb16 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15)] qComb16 .empty = normPoly4 (scalePoly4 2 qP16) := by
  decide
private lemma qCert_17_ok :
    validComb4 5 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16)] qComb17 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16)] qComb17 .empty = normPoly4 (scalePoly4 1 qP17) := by
  decide
private lemma qCert_18_ok :
    validComb4 5 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17)] qComb18 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17)] qComb18 .empty = normPoly4 (scalePoly4 1 qP18) := by
  decide
private lemma qCert_19_ok :
    validComb4 5 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18)] qComb19 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18)] qComb19 .empty = normPoly4 (scalePoly4 1 qP19) := by
  decide
private lemma qCert_20_ok :
    validComb4 6 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19)] qComb20 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19)] qComb20 .empty = normPoly4 (scalePoly4 12 qP20) := by
  decide
private lemma qCert_21_ok :
    validComb4 6 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20)] qComb21 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20)] qComb21 .empty = normPoly4 (scalePoly4 1 qP21) := by
  decide
private lemma qCert_22_ok :
    validComb4 6 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21)] qComb22 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21)] qComb22 .empty = normPoly4 (scalePoly4 1 qP22) := by
  decide
private lemma qCert_23_ok :
    validComb4 6 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22)] qComb23 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22)] qComb23 .empty = normPoly4 (scalePoly4 2 qP23) := by
  decide
private lemma qCert_24_ok :
    validComb4 7 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22), (6, qP23)] qComb24 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22), (6, qP23)] qComb24 .empty = normPoly4 (scalePoly4 1 qP24) := by
  decide
private lemma qCert_25_ok :
    validComb4 8 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22), (6, qP23), (7, qP24)] qComb25 = true ∧
    WordTrie4.addComb [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22), (6, qP23), (7, qP24)] qComb25 .empty = normPoly4 (scalePoly4 11 qP25) := by
  decide

private lemma qRules_valid : (qGBList.map Prod.snd).all (isValidRule4 ordQuquart) = true := by
  decide

private def qB_0 : List (List (Fin 4)) := [[]]
private def qB_1 : List (List (Fin 4)) := [[0], [1], [2], [3]]
private def qB_2 : List (List (Fin 4)) := [[0, 0], [0, 1], [0, 2], [0, 3], [1, 2], [2, 0], [2, 1], [3, 0], [3, 1], [3, 2]]
private def qB_3 : List (List (Fin 4)) := [[0, 0, 1], [0, 0, 2], [0, 1, 2], [0, 2, 0], [0, 2, 1], [0, 3, 0], [0, 3, 1], [0, 3, 2], [1, 2, 0], [2, 0, 0], [2, 0, 1], [2, 0, 2], [2, 0, 3], [2, 1, 2], [3, 0, 0], [3, 0, 1], [3, 0, 2], [3, 1, 2], [3, 2, 0], [3, 2, 1]]
private def qB_4 : List (List (Fin 4)) := [[0, 0, 1, 2], [0, 0, 2, 0], [0, 0, 2, 1], [0, 1, 2, 0], [0, 2, 0, 1], [0, 2, 0, 2], [0, 2, 1, 2], [0, 3, 0, 0], [0, 3, 0, 1], [0, 3, 0, 2], [0, 3, 1, 2], [0, 3, 2, 0], [0, 3, 2, 1], [1, 2, 0, 0], [2, 0, 0, 1], [2, 0, 0, 2], [2, 0, 1, 2], [2, 0, 2, 0], [2, 0, 2, 1], [2, 0, 3, 0], [2, 0, 3, 1], [2, 0, 3, 2], [2, 1, 2, 0], [3, 0, 0, 1], [3, 0, 0, 2], [3, 0, 1, 2], [3, 0, 2, 0], [3, 0, 2, 1], [3, 1, 2, 0], [3, 2, 0, 0], [3, 2, 0, 1], [3, 2, 0, 2], [3, 2, 1, 2]]
private def qB_5 : List (List (Fin 4)) := [[0, 0, 1, 2, 0], [0, 0, 2, 0, 1], [0, 0, 2, 0, 2], [0, 0, 2, 1, 2], [0, 1, 2, 0, 0], [0, 2, 0, 1, 2], [0, 2, 0, 2, 1], [0, 2, 1, 2, 0], [0, 3, 0, 0, 1], [0, 3, 0, 0, 2], [0, 3, 0, 1, 2], [0, 3, 0, 2, 0], [0, 3, 0, 2, 1], [0, 3, 1, 2, 0], [0, 3, 2, 0, 0], [0, 3, 2, 0, 1], [0, 3, 2, 0, 2], [0, 3, 2, 1, 2], [1, 2, 0, 0, 2], [2, 0, 0, 1, 2], [2, 0, 0, 2, 0], [2, 0, 0, 2, 1], [2, 0, 1, 2, 0], [2, 0, 2, 0, 1], [2, 0, 2, 1, 2], [2, 0, 3, 0, 1], [2, 0, 3, 0, 2], [2, 0, 3, 1, 2], [2, 0, 3, 2, 0], [2, 0, 3, 2, 1], [2, 1, 2, 0, 0], [3, 0, 0, 1, 2], [3, 0, 0, 2, 0], [3, 0, 0, 2, 1], [3, 0, 1, 2, 0], [3, 0, 2, 0, 1], [3, 0, 2, 0, 2], [3, 0, 2, 1, 2], [3, 1, 2, 0, 0], [3, 2, 0, 0, 1], [3, 2, 0, 0, 2], [3, 2, 0, 1, 2], [3, 2, 0, 2, 0], [3, 2, 0, 2, 1], [3, 2, 1, 2, 0]]
private def qB_6 : List (List (Fin 4)) := [[0, 0, 1, 2, 0, 0], [0, 0, 2, 0, 1, 2], [0, 0, 2, 0, 2, 1], [0, 0, 2, 1, 2, 0], [0, 1, 2, 0, 0, 2], [0, 2, 0, 1, 2, 0], [0, 2, 0, 2, 1, 2], [0, 2, 1, 2, 0, 0], [0, 3, 0, 0, 1, 2], [0, 3, 0, 0, 2, 1], [0, 3, 0, 1, 2, 0], [0, 3, 0, 2, 0, 1], [0, 3, 0, 2, 0, 2], [0, 3, 0, 2, 1, 2], [0, 3, 1, 2, 0, 0], [0, 3, 2, 0, 0, 1], [0, 3, 2, 0, 0, 2], [0, 3, 2, 0, 1, 2], [0, 3, 2, 0, 2, 0], [0, 3, 2, 0, 2, 1], [0, 3, 2, 1, 2, 0], [1, 2, 0, 0, 2, 0], [2, 0, 0, 1, 2, 0], [2, 0, 0, 2, 0, 1], [2, 0, 0, 2, 0, 2], [2, 0, 0, 2, 1, 2], [2, 0, 1, 2, 0, 0], [2, 0, 2, 0, 1, 2], [2, 0, 2, 1, 2, 0], [2, 0, 3, 0, 1, 2], [2, 0, 3, 0, 2, 1], [2, 0, 3, 1, 2, 0], [2, 0, 3, 2, 0, 0], [2, 0, 3, 2, 0, 1], [2, 0, 3, 2, 0, 2], [2, 0, 3, 2, 1, 2], [2, 1, 2, 0, 0, 2], [3, 0, 0, 1, 2, 0], [3, 0, 0, 2, 0, 1], [3, 0, 0, 2, 1, 2], [3, 0, 1, 2, 0, 0], [3, 0, 2, 0, 1, 2], [3, 0, 2, 0, 2, 1], [3, 0, 2, 1, 2, 0], [3, 1, 2, 0, 0, 2], [3, 2, 0, 0, 1, 2], [3, 2, 0, 0, 2, 0], [3, 2, 0, 0, 2, 1], [3, 2, 0, 1, 2, 0], [3, 2, 0, 2, 0, 1], [3, 2, 0, 2, 1, 2], [3, 2, 1, 2, 0, 0]]
private def qB_7 : List (List (Fin 4)) := [[0, 0, 1, 2, 0, 0, 2], [0, 0, 2, 0, 1, 2, 0], [0, 0, 2, 0, 2, 1, 2], [0, 0, 2, 1, 2, 0, 0], [0, 1, 2, 0, 0, 2, 0], [0, 2, 0, 1, 2, 0, 0], [0, 2, 0, 2, 1, 2, 0], [0, 2, 1, 2, 0, 0, 2], [0, 3, 0, 0, 1, 2, 0], [0, 3, 0, 0, 2, 1, 2], [0, 3, 0, 1, 2, 0, 0], [0, 3, 0, 2, 0, 1, 2], [0, 3, 0, 2, 0, 2, 1], [0, 3, 0, 2, 1, 2, 0], [0, 3, 1, 2, 0, 0, 2], [0, 3, 2, 0, 0, 1, 2], [0, 3, 2, 0, 0, 2, 0], [0, 3, 2, 0, 0, 2, 1], [0, 3, 2, 0, 1, 2, 0], [0, 3, 2, 0, 2, 0, 1], [0, 3, 2, 0, 2, 1, 2], [0, 3, 2, 1, 2, 0, 0], [1, 2, 0, 0, 2, 0, 2], [2, 0, 0, 1, 2, 0, 0], [2, 0, 0, 2, 0, 1, 2], [2, 0, 0, 2, 0, 2, 1], [2, 0, 0, 2, 1, 2, 0], [2, 0, 1, 2, 0, 0, 2], [2, 0, 2, 0, 1, 2, 0], [2, 0, 2, 1, 2, 0, 0], [2, 0, 3, 0, 1, 2, 0], [2, 0, 3, 0, 2, 1, 2], [2, 0, 3, 1, 2, 0, 0], [2, 0, 3, 2, 0, 0, 1], [2, 0, 3, 2, 0, 0, 2], [2, 0, 3, 2, 0, 1, 2], [2, 0, 3, 2, 0, 2, 0], [2, 0, 3, 2, 0, 2, 1], [2, 0, 3, 2, 1, 2, 0], [2, 1, 2, 0, 0, 2, 0], [3, 0, 0, 1, 2, 0, 0], [3, 0, 0, 2, 0, 1, 2], [3, 0, 0, 2, 1, 2, 0], [3, 0, 1, 2, 0, 0, 2], [3, 0, 2, 0, 1, 2, 0], [3, 0, 2, 0, 2, 1, 2], [3, 0, 2, 1, 2, 0, 0], [3, 1, 2, 0, 0, 2, 0], [3, 2, 0, 0, 1, 2, 0], [3, 2, 0, 0, 2, 0, 1], [3, 2, 0, 0, 2, 0, 2], [3, 2, 0, 0, 2, 1, 2], [3, 2, 0, 1, 2, 0, 0], [3, 2, 0, 2, 0, 1, 2], [3, 2, 0, 2, 1, 2, 0], [3, 2, 1, 2, 0, 0, 2]]
private def qB_8 : List (List (Fin 4)) := [[0, 0, 1, 2, 0, 0, 2, 0], [0, 0, 2, 0, 1, 2, 0, 0], [0, 0, 2, 0, 2, 1, 2, 0], [0, 0, 2, 1, 2, 0, 0, 2], [0, 1, 2, 0, 0, 2, 0, 2], [0, 2, 0, 1, 2, 0, 0, 2], [0, 2, 0, 2, 1, 2, 0, 0], [0, 2, 1, 2, 0, 0, 2, 0], [0, 3, 0, 0, 1, 2, 0, 0], [0, 3, 0, 0, 2, 1, 2, 0], [0, 3, 0, 1, 2, 0, 0, 2], [0, 3, 0, 2, 0, 1, 2, 0], [0, 3, 0, 2, 0, 2, 1, 2], [0, 3, 0, 2, 1, 2, 0, 0], [0, 3, 1, 2, 0, 0, 2, 0], [0, 3, 2, 0, 0, 1, 2, 0], [0, 3, 2, 0, 0, 2, 0, 1], [0, 3, 2, 0, 0, 2, 0, 2], [0, 3, 2, 0, 0, 2, 1, 2], [0, 3, 2, 0, 1, 2, 0, 0], [0, 3, 2, 0, 2, 0, 1, 2], [0, 3, 2, 0, 2, 1, 2, 0], [0, 3, 2, 1, 2, 0, 0, 2], [2, 0, 0, 1, 2, 0, 0, 2], [2, 0, 0, 2, 0, 1, 2, 0], [2, 0, 0, 2, 0, 2, 1, 2], [2, 0, 0, 2, 1, 2, 0, 0], [2, 0, 1, 2, 0, 0, 2, 0], [2, 0, 2, 0, 1, 2, 0, 0], [2, 0, 2, 1, 2, 0, 0, 2], [2, 0, 3, 0, 1, 2, 0, 0], [2, 0, 3, 0, 2, 1, 2, 0], [2, 0, 3, 1, 2, 0, 0, 2], [2, 0, 3, 2, 0, 0, 1, 2], [2, 0, 3, 2, 0, 0, 2, 0], [2, 0, 3, 2, 0, 0, 2, 1], [2, 0, 3, 2, 0, 1, 2, 0], [2, 0, 3, 2, 0, 2, 0, 1], [2, 0, 3, 2, 0, 2, 1, 2], [2, 0, 3, 2, 1, 2, 0, 0], [2, 1, 2, 0, 0, 2, 0, 2], [3, 0, 0, 1, 2, 0, 0, 2], [3, 0, 0, 2, 0, 1, 2, 0], [3, 0, 0, 2, 1, 2, 0, 0], [3, 0, 1, 2, 0, 0, 2, 0], [3, 0, 2, 0, 1, 2, 0, 0], [3, 0, 2, 0, 2, 1, 2, 0], [3, 0, 2, 1, 2, 0, 0, 2], [3, 1, 2, 0, 0, 2, 0, 2], [3, 2, 0, 0, 1, 2, 0, 0], [3, 2, 0, 0, 2, 0, 1, 2], [3, 2, 0, 0, 2, 0, 2, 1], [3, 2, 0, 0, 2, 1, 2, 0], [3, 2, 0, 1, 2, 0, 0, 2], [3, 2, 0, 2, 0, 1, 2, 0], [3, 2, 0, 2, 1, 2, 0, 0], [3, 2, 1, 2, 0, 0, 2, 0]]
private def qB_9 : List (List (Fin 4)) := [[0, 0, 1, 2, 0, 0, 2, 0, 2], [0, 0, 2, 0, 1, 2, 0, 0, 2], [0, 0, 2, 0, 2, 1, 2, 0, 0], [0, 0, 2, 1, 2, 0, 0, 2, 0], [0, 2, 0, 1, 2, 0, 0, 2, 0], [0, 2, 0, 2, 1, 2, 0, 0, 2], [0, 2, 1, 2, 0, 0, 2, 0, 2], [0, 3, 0, 0, 1, 2, 0, 0, 2], [0, 3, 0, 0, 2, 1, 2, 0, 0], [0, 3, 0, 1, 2, 0, 0, 2, 0], [0, 3, 0, 2, 0, 1, 2, 0, 0], [0, 3, 0, 2, 0, 2, 1, 2, 0], [0, 3, 0, 2, 1, 2, 0, 0, 2], [0, 3, 1, 2, 0, 0, 2, 0, 2], [0, 3, 2, 0, 0, 1, 2, 0, 0], [0, 3, 2, 0, 0, 2, 0, 1, 2], [0, 3, 2, 0, 0, 2, 0, 2, 1], [0, 3, 2, 0, 0, 2, 1, 2, 0], [0, 3, 2, 0, 1, 2, 0, 0, 2], [0, 3, 2, 0, 2, 0, 1, 2, 0], [0, 3, 2, 0, 2, 1, 2, 0, 0], [0, 3, 2, 1, 2, 0, 0, 2, 0], [2, 0, 0, 1, 2, 0, 0, 2, 0], [2, 0, 0, 2, 0, 1, 2, 0, 0], [2, 0, 0, 2, 0, 2, 1, 2, 0], [2, 0, 0, 2, 1, 2, 0, 0, 2], [2, 0, 1, 2, 0, 0, 2, 0, 2], [2, 0, 2, 0, 1, 2, 0, 0, 2], [2, 0, 2, 1, 2, 0, 0, 2, 0], [2, 0, 3, 0, 1, 2, 0, 0, 2], [2, 0, 3, 0, 2, 1, 2, 0, 0], [2, 0, 3, 1, 2, 0, 0, 2, 0], [2, 0, 3, 2, 0, 0, 1, 2, 0], [2, 0, 3, 2, 0, 0, 2, 0, 1], [2, 0, 3, 2, 0, 0, 2, 0, 2], [2, 0, 3, 2, 0, 0, 2, 1, 2], [2, 0, 3, 2, 0, 1, 2, 0, 0], [2, 0, 3, 2, 0, 2, 0, 1, 2], [2, 0, 3, 2, 0, 2, 1, 2, 0], [2, 0, 3, 2, 1, 2, 0, 0, 2], [3, 0, 0, 1, 2, 0, 0, 2, 0], [3, 0, 0, 2, 0, 1, 2, 0, 0], [3, 0, 0, 2, 1, 2, 0, 0, 2], [3, 0, 1, 2, 0, 0, 2, 0, 2], [3, 0, 2, 0, 1, 2, 0, 0, 2], [3, 0, 2, 0, 2, 1, 2, 0, 0], [3, 0, 2, 1, 2, 0, 0, 2, 0], [3, 2, 0, 0, 1, 2, 0, 0, 2], [3, 2, 0, 0, 2, 0, 1, 2, 0], [3, 2, 0, 0, 2, 0, 2, 1, 2], [3, 2, 0, 0, 2, 1, 2, 0, 0], [3, 2, 0, 1, 2, 0, 0, 2, 0], [3, 2, 0, 2, 0, 1, 2, 0, 0], [3, 2, 0, 2, 1, 2, 0, 0, 2], [3, 2, 1, 2, 0, 0, 2, 0, 2]]
private def qB_10 : List (List (Fin 4)) := [[0, 0, 2, 0, 1, 2, 0, 0, 2, 0], [0, 0, 2, 0, 2, 1, 2, 0, 0, 2], [0, 0, 2, 1, 2, 0, 0, 2, 0, 2], [0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [0, 2, 0, 2, 1, 2, 0, 0, 2, 0], [0, 3, 0, 0, 1, 2, 0, 0, 2, 0], [0, 3, 0, 0, 2, 1, 2, 0, 0, 2], [0, 3, 0, 1, 2, 0, 0, 2, 0, 2], [0, 3, 0, 2, 0, 1, 2, 0, 0, 2], [0, 3, 0, 2, 0, 2, 1, 2, 0, 0], [0, 3, 0, 2, 1, 2, 0, 0, 2, 0], [0, 3, 2, 0, 0, 1, 2, 0, 0, 2], [0, 3, 2, 0, 0, 2, 0, 1, 2, 0], [0, 3, 2, 0, 0, 2, 0, 2, 1, 2], [0, 3, 2, 0, 0, 2, 1, 2, 0, 0], [0, 3, 2, 0, 1, 2, 0, 0, 2, 0], [0, 3, 2, 0, 2, 0, 1, 2, 0, 0], [0, 3, 2, 0, 2, 1, 2, 0, 0, 2], [0, 3, 2, 1, 2, 0, 0, 2, 0, 2], [2, 0, 0, 1, 2, 0, 0, 2, 0, 2], [2, 0, 0, 2, 0, 1, 2, 0, 0, 2], [2, 0, 0, 2, 0, 2, 1, 2, 0, 0], [2, 0, 0, 2, 1, 2, 0, 0, 2, 0], [2, 0, 2, 0, 1, 2, 0, 0, 2, 0], [2, 0, 2, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 0, 1, 2, 0, 0, 2, 0], [2, 0, 3, 0, 2, 1, 2, 0, 0, 2], [2, 0, 3, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 2, 0, 0, 1, 2, 0, 0], [2, 0, 3, 2, 0, 0, 2, 0, 1, 2], [2, 0, 3, 2, 0, 0, 2, 0, 2, 1], [2, 0, 3, 2, 0, 0, 2, 1, 2, 0], [2, 0, 3, 2, 0, 1, 2, 0, 0, 2], [2, 0, 3, 2, 0, 2, 0, 1, 2, 0], [2, 0, 3, 2, 0, 2, 1, 2, 0, 0], [2, 0, 3, 2, 1, 2, 0, 0, 2, 0], [3, 0, 0, 1, 2, 0, 0, 2, 0, 2], [3, 0, 0, 2, 0, 1, 2, 0, 0, 2], [3, 0, 0, 2, 1, 2, 0, 0, 2, 0], [3, 0, 2, 0, 1, 2, 0, 0, 2, 0], [3, 0, 2, 0, 2, 1, 2, 0, 0, 2], [3, 0, 2, 1, 2, 0, 0, 2, 0, 2], [3, 2, 0, 0, 1, 2, 0, 0, 2, 0], [3, 2, 0, 0, 2, 0, 1, 2, 0, 0], [3, 2, 0, 0, 2, 0, 2, 1, 2, 0], [3, 2, 0, 0, 2, 1, 2, 0, 0, 2], [3, 2, 0, 1, 2, 0, 0, 2, 0, 2], [3, 2, 0, 2, 0, 1, 2, 0, 0, 2], [3, 2, 0, 2, 1, 2, 0, 0, 2, 0]]
private def qB_11 : List (List (Fin 4)) := [[0, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0], [0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2], [0, 3, 0, 0, 1, 2, 0, 0, 2, 0, 2], [0, 3, 0, 0, 2, 1, 2, 0, 0, 2, 0], [0, 3, 0, 2, 0, 1, 2, 0, 0, 2, 0], [0, 3, 0, 2, 0, 2, 1, 2, 0, 0, 2], [0, 3, 0, 2, 1, 2, 0, 0, 2, 0, 2], [0, 3, 2, 0, 0, 1, 2, 0, 0, 2, 0], [0, 3, 2, 0, 0, 2, 0, 1, 2, 0, 0], [0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0], [0, 3, 2, 0, 0, 2, 1, 2, 0, 0, 2], [0, 3, 2, 0, 1, 2, 0, 0, 2, 0, 2], [0, 3, 2, 0, 2, 0, 1, 2, 0, 0, 2], [0, 3, 2, 0, 2, 1, 2, 0, 0, 2, 0], [2, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0], [2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2], [2, 0, 0, 2, 1, 2, 0, 0, 2, 0, 2], [2, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 0, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 0, 2, 1, 2, 0, 0, 2, 0], [2, 0, 3, 2, 0, 0, 1, 2, 0, 0, 2], [2, 0, 3, 2, 0, 0, 2, 0, 1, 2, 0], [2, 0, 3, 2, 0, 0, 2, 0, 2, 1, 2], [2, 0, 3, 2, 0, 0, 2, 1, 2, 0, 0], [2, 0, 3, 2, 0, 1, 2, 0, 0, 2, 0], [2, 0, 3, 2, 0, 2, 0, 1, 2, 0, 0], [2, 0, 3, 2, 0, 2, 1, 2, 0, 0, 2], [2, 0, 3, 2, 1, 2, 0, 0, 2, 0, 2], [3, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0], [3, 0, 0, 2, 1, 2, 0, 0, 2, 0, 2], [3, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [3, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0], [3, 2, 0, 0, 1, 2, 0, 0, 2, 0, 2], [3, 2, 0, 0, 2, 0, 1, 2, 0, 0, 2], [3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0], [3, 2, 0, 0, 2, 1, 2, 0, 0, 2, 0], [3, 2, 0, 2, 0, 1, 2, 0, 0, 2, 0], [3, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2]]
private def qB_12 : List (List (Fin 4)) := [[0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2], [0, 3, 0, 0, 2, 1, 2, 0, 0, 2, 0, 2], [0, 3, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [0, 3, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0], [0, 3, 2, 0, 0, 1, 2, 0, 0, 2, 0, 2], [0, 3, 2, 0, 0, 2, 0, 1, 2, 0, 0, 2], [0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0], [0, 3, 2, 0, 0, 2, 1, 2, 0, 0, 2, 0], [0, 3, 2, 0, 2, 0, 1, 2, 0, 0, 2, 0], [0, 3, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2], [2, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0], [2, 0, 3, 0, 2, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 2, 0, 0, 1, 2, 0, 0, 2, 0], [2, 0, 3, 2, 0, 0, 2, 0, 1, 2, 0, 0], [2, 0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0], [2, 0, 3, 2, 0, 0, 2, 1, 2, 0, 0, 2], [2, 0, 3, 2, 0, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 2, 0, 2, 0, 1, 2, 0, 0, 2], [2, 0, 3, 2, 0, 2, 1, 2, 0, 0, 2, 0], [3, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [3, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2], [3, 2, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0], [3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2], [3, 2, 0, 0, 2, 1, 2, 0, 0, 2, 0, 2], [3, 2, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2]]
private def qB_13 : List (List (Fin 4)) := [[0, 3, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2], [0, 3, 2, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0], [0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2], [0, 3, 2, 0, 0, 2, 1, 2, 0, 0, 2, 0, 2], [0, 3, 2, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 2, 0, 0, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 2, 0, 0, 2, 0, 1, 2, 0, 0, 2], [2, 0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0], [2, 0, 3, 2, 0, 0, 2, 1, 2, 0, 0, 2, 0], [2, 0, 3, 2, 0, 2, 0, 1, 2, 0, 0, 2, 0], [2, 0, 3, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2], [3, 2, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0]]
private def qB_14 : List (List (Fin 4)) := [[0, 3, 2, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0], [2, 0, 3, 2, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0], [2, 0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2], [2, 0, 3, 2, 0, 0, 2, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 2, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2]]
private def qB_15 : List (List (Fin 4)) := [[0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 2, 0, 0, 2, 0, 1, 2, 0, 0, 2, 0, 2], [2, 0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0]]
private def qB_16 : List (List (Fin 4)) := [[2, 0, 3, 2, 0, 0, 2, 0, 2, 1, 2, 0, 0, 2, 0, 2]]
private def qB_17 : List (List (Fin 4)) := []

private def qB : ℕ → List (List (Fin 4))
  | 0 => qB_0
  | 1 => qB_1
  | 2 => qB_2
  | 3 => qB_3
  | 4 => qB_4
  | 5 => qB_5
  | 6 => qB_6
  | 7 => qB_7
  | 8 => qB_8
  | 9 => qB_9
  | 10 => qB_10
  | 11 => qB_11
  | 12 => qB_12
  | 13 => qB_13
  | 14 => qB_14
  | 15 => qB_15
  | 16 => qB_16
  | 17 => qB_17
  | _ => []

private def qLMs : List (List (Fin 4)) := (qGBList.map Prod.snd).filterMap fun P => P.head?.map Prod.snd

private lemma qB_step_0 : checkPrefixStep4 qLMs qB_0 qB_1 = true := by decide
private lemma qB_step_1 : checkPrefixStep4 qLMs qB_1 qB_2 = true := by decide
private lemma qB_step_2 : checkPrefixStep4 qLMs qB_2 qB_3 = true := by decide
private lemma qB_step_3 : checkPrefixStep4 qLMs qB_3 qB_4 = true := by decide
private lemma qB_step_4 : checkPrefixStep4 qLMs qB_4 qB_5 = true := by decide
private lemma qB_step_5 : checkPrefixStep4 qLMs qB_5 qB_6 = true := by decide
private lemma qB_step_6 : checkPrefixStep4 qLMs qB_6 qB_7 = true := by decide
private lemma qB_step_7 : checkPrefixStep4 qLMs qB_7 qB_8 = true := by decide
private lemma qB_step_8 : checkPrefixStep4 qLMs qB_8 qB_9 = true := by decide
private lemma qB_step_9 : checkPrefixStep4 qLMs qB_9 qB_10 = true := by decide
private lemma qB_step_10 : checkPrefixStep4 qLMs qB_10 qB_11 = true := by decide
private lemma qB_step_11 : checkPrefixStep4 qLMs qB_11 qB_12 = true := by decide
private lemma qB_step_12 : checkPrefixStep4 qLMs qB_12 qB_13 = true := by decide
private lemma qB_step_13 : checkPrefixStep4 qLMs qB_13 qB_14 = true := by decide
private lemma qB_step_14 : checkPrefixStep4 qLMs qB_14 qB_15 = true := by decide
private lemma qB_step_15 : checkPrefixStep4 qLMs qB_15 qB_16 = true := by decide
private lemma qB_step_16 : checkPrefixStep4 qLMs qB_16 qB_17 = true := by decide

private lemma qB_steps : ∀ k < 17, checkPrefixStep4 qLMs (qB k) (qB (k + 1)) = true := by
  intro k hk; interval_cases k
  · exact qB_step_0
  · exact qB_step_1
  · exact qB_step_2
  · exact qB_step_3
  · exact qB_step_4
  · exact qB_step_5
  · exact qB_step_6
  · exact qB_step_7
  · exact qB_step_8
  · exact qB_step_9
  · exact qB_step_10
  · exact qB_step_11
  · exact qB_step_12
  · exact qB_step_13
  · exact qB_step_14
  · exact qB_step_15
  · exact qB_step_16

private lemma patchWord4_two_eq_setTwoQ {L : ℕ} (s : Fin L → Fin 4) (p : ℕ) (hp : p + 2 ≤ L) (a b : Fin 4) :
    patchWord4 s p [a, b] = setTwoQ s ⟨p, by omega⟩ ⟨p + 1, by omega⟩ a b := by
  funext i; simp only [patchWord4, setTwoQ, List.length_cons, List.length_nil]
  by_cases h0 : i = ⟨p, by omega⟩
  · subst h0; simp
  · by_cases h1 : i = ⟨p + 1, by omega⟩
    · subst h1; simp [h0]
    · have hnot : ¬ (p ≤ i.val ∧ i.val < p + 2) := by
        rintro ⟨ha, hb⟩
        have hv : i.val = p ∨ i.val = p + 1 := by omega
        rcases hv with hv | hv
        · exact h0 (Fin.ext hv)
        · exact h1 (Fin.ext hv)
      simp [h0, h1, hnot]

/-- `hQuquartOpen` is frustrated on the open chain of length `L = 17`! -/
theorem not_isFF1DOpenQ_hQuquartOpen_17 : ¬ IsFF1DOpenQ hQuquartOpen 17 := by
  rintro ⟨ψ, hψ_ne, hψ_sat⟩
  have hker : ∀ (p : ℕ) (hp : p + 2 ≤ 17) (s : Fin 17 → Fin 4),
      sliceQ ψ ⟨p, by omega⟩ ⟨p + 1, by omega⟩ s ∈ opKerQ hQuquartOpen := by
    intro p hp s
    have hne : (⟨p, by omega⟩ : Fin 17) ≠ ⟨p + 1, by omega⟩ := by
      intro e; have := congr_arg Fin.val e; simp at this
    exact (applyTwoSiteQ_eq_zero_iff hQuquartOpen hne ψ).mp (hψ_sat ⟨p, by omega⟩ (by dsimp; omega)) s
  have hp0 : SatisfiesPoly4 ψ 2 qP0 := by
    intro p hp s; simp only [qP0, evalPoly4, Int.cast_one, one_mul, add_zero, patchWord4_two_eq_setTwoQ s p hp]
    exact ((mem_opKerQ_hQuquartOpen_iff _).mp (hker p hp s)).1
  have hp1 : SatisfiesPoly4 ψ 2 qP1 := by
    intro p hp s; simp only [qP1, evalPoly4, Int.cast_one, one_mul, add_zero, patchWord4_two_eq_setTwoQ s p hp]
    exact ((mem_opKerQ_hQuquartOpen_iff _).mp (hker p hp s)).2.1
  have hp2 : SatisfiesPoly4 ψ 2 qP2 := by
    intro p hp s; simp only [qP2, evalPoly4, Int.cast_one, one_mul, add_zero, patchWord4_two_eq_setTwoQ s p hp]
    exact ((mem_opKerQ_hQuquartOpen_iff _).mp (hker p hp s)).2.2.1
  have hp3 : SatisfiesPoly4 ψ 2 qP3 := by
    intro p hp s; simp only [qP3, evalPoly4, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero, patchWord4_two_eq_setTwoQ s p hp]
    have h := ((mem_opKerQ_hQuquartOpen_iff _).mp (hker p hp s)).2.2.2.1
    dsimp only [sliceQ] at h; linear_combination h
  have hp4 : SatisfiesPoly4 ψ 2 qP4 := by
    intro p hp s; simp only [qP4, evalPoly4, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero, patchWord4_two_eq_setTwoQ s p hp]
    have h := ((mem_opKerQ_hQuquartOpen_iff _).mp (hker p hp s)).2.2.2.2.1
    dsimp only [sliceQ] at h; linear_combination h
  have hp5 : SatisfiesPoly4 ψ 2 qP5 := by
    intro p hp s; simp only [qP5, evalPoly4, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero, patchWord4_two_eq_setTwoQ s p hp]
    have h := ((mem_opKerQ_hQuquartOpen_iff _).mp (hker p hp s)).2.2.2.2.2
    dsimp only [sliceQ] at h; linear_combination h
  have hp6 : SatisfiesPoly4 ψ 3 qP6 := by
    refine satisfiesPoly4_of_scaled_cert ψ 3 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5)] ?_ qComb6 1 (by decide) qP6 qCert_6_ok.1 qCert_6_ok.2
    intro idx d P hget
    by_cases hlt : idx < 6
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp7 : SatisfiesPoly4 ψ 3 qP7 := by
    refine satisfiesPoly4_of_scaled_cert ψ 3 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6)] ?_ qComb7 1 (by decide) qP7 qCert_7_ok.1 qCert_7_ok.2
    intro idx d P hget
    by_cases hlt : idx < 7
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp8 : SatisfiesPoly4 ψ 3 qP8 := by
    refine satisfiesPoly4_of_scaled_cert ψ 3 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7)] ?_ qComb8 1 (by decide) qP8 qCert_8_ok.1 qCert_8_ok.2
    intro idx d P hget
    by_cases hlt : idx < 8
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp9 : SatisfiesPoly4 ψ 3 qP9 := by
    refine satisfiesPoly4_of_scaled_cert ψ 3 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8)] ?_ qComb9 1 (by decide) qP9 qCert_9_ok.1 qCert_9_ok.2
    intro idx d P hget
    by_cases hlt : idx < 9
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp10 : SatisfiesPoly4 ψ 4 qP10 := by
    refine satisfiesPoly4_of_scaled_cert ψ 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9)] ?_ qComb10 1 (by decide) qP10 qCert_10_ok.1 qCert_10_ok.2
    intro idx d P hget
    by_cases hlt : idx < 10
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp11 : SatisfiesPoly4 ψ 4 qP11 := by
    refine satisfiesPoly4_of_scaled_cert ψ 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10)] ?_ qComb11 1 (by decide) qP11 qCert_11_ok.1 qCert_11_ok.2
    intro idx d P hget
    by_cases hlt : idx < 11
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp12 : SatisfiesPoly4 ψ 4 qP12 := by
    refine satisfiesPoly4_of_scaled_cert ψ 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11)] ?_ qComb12 1 (by decide) qP12 qCert_12_ok.1 qCert_12_ok.2
    intro idx d P hget
    by_cases hlt : idx < 12
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp13 : SatisfiesPoly4 ψ 4 qP13 := by
    refine satisfiesPoly4_of_scaled_cert ψ 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12)] ?_ qComb13 1 (by decide) qP13 qCert_13_ok.1 qCert_13_ok.2
    intro idx d P hget
    by_cases hlt : idx < 13
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp14 : SatisfiesPoly4 ψ 4 qP14 := by
    refine satisfiesPoly4_of_scaled_cert ψ 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13)] ?_ qComb14 1 (by decide) qP14 qCert_14_ok.1 qCert_14_ok.2
    intro idx d P hget
    by_cases hlt : idx < 14
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp15 : SatisfiesPoly4 ψ 4 qP15 := by
    refine satisfiesPoly4_of_scaled_cert ψ 4 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14)] ?_ qComb15 1 (by decide) qP15 qCert_15_ok.1 qCert_15_ok.2
    intro idx d P hget
    by_cases hlt : idx < 15
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp16 : SatisfiesPoly4 ψ 5 qP16 := by
    refine satisfiesPoly4_of_scaled_cert ψ 5 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15)] ?_ qComb16 2 (by decide) qP16 qCert_16_ok.1 qCert_16_ok.2
    intro idx d P hget
    by_cases hlt : idx < 16
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp17 : SatisfiesPoly4 ψ 5 qP17 := by
    refine satisfiesPoly4_of_scaled_cert ψ 5 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16)] ?_ qComb17 1 (by decide) qP17 qCert_17_ok.1 qCert_17_ok.2
    intro idx d P hget
    by_cases hlt : idx < 17
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp18 : SatisfiesPoly4 ψ 5 qP18 := by
    refine satisfiesPoly4_of_scaled_cert ψ 5 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17)] ?_ qComb18 1 (by decide) qP18 qCert_18_ok.1 qCert_18_ok.2
    intro idx d P hget
    by_cases hlt : idx < 18
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp19 : SatisfiesPoly4 ψ 5 qP19 := by
    refine satisfiesPoly4_of_scaled_cert ψ 5 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18)] ?_ qComb19 1 (by decide) qP19 qCert_19_ok.1 qCert_19_ok.2
    intro idx d P hget
    by_cases hlt : idx < 19
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
      · exact hp18
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp20 : SatisfiesPoly4 ψ 6 qP20 := by
    refine satisfiesPoly4_of_scaled_cert ψ 6 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19)] ?_ qComb20 12 (by decide) qP20 qCert_20_ok.1 qCert_20_ok.2
    intro idx d P hget
    by_cases hlt : idx < 20
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
      · exact hp18
      · exact hp19
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp21 : SatisfiesPoly4 ψ 6 qP21 := by
    refine satisfiesPoly4_of_scaled_cert ψ 6 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20)] ?_ qComb21 1 (by decide) qP21 qCert_21_ok.1 qCert_21_ok.2
    intro idx d P hget
    by_cases hlt : idx < 21
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
      · exact hp18
      · exact hp19
      · exact hp20
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp22 : SatisfiesPoly4 ψ 6 qP22 := by
    refine satisfiesPoly4_of_scaled_cert ψ 6 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21)] ?_ qComb22 1 (by decide) qP22 qCert_22_ok.1 qCert_22_ok.2
    intro idx d P hget
    by_cases hlt : idx < 22
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
      · exact hp18
      · exact hp19
      · exact hp20
      · exact hp21
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp23 : SatisfiesPoly4 ψ 6 qP23 := by
    refine satisfiesPoly4_of_scaled_cert ψ 6 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22)] ?_ qComb23 2 (by decide) qP23 qCert_23_ok.1 qCert_23_ok.2
    intro idx d P hget
    by_cases hlt : idx < 23
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
      · exact hp18
      · exact hp19
      · exact hp20
      · exact hp21
      · exact hp22
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp24 : SatisfiesPoly4 ψ 7 qP24 := by
    refine satisfiesPoly4_of_scaled_cert ψ 7 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22), (6, qP23)] ?_ qComb24 1 (by decide) qP24 qCert_24_ok.1 qCert_24_ok.2
    intro idx d P hget
    by_cases hlt : idx < 24
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
      · exact hp18
      · exact hp19
      · exact hp20
      · exact hp21
      · exact hp22
      · exact hp23
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22), (6, qP23)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  have hp25 : SatisfiesPoly4 ψ 8 qP25 := by
    refine satisfiesPoly4_of_scaled_cert ψ 8 [(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22), (6, qP23), (7, qP24)] ?_ qComb25 11 (by decide) qP25 qCert_25_ok.1 qCert_25_ok.2
    intro idx d P hget
    by_cases hlt : idx < 25
    · interval_cases idx <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hget <;> rcases hget with ⟨rfl, rfl⟩
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
      · exact hp4
      · exact hp5
      · exact hp6
      · exact hp7
      · exact hp8
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
      · exact hp18
      · exact hp19
      · exact hp20
      · exact hp21
      · exact hp22
      · exact hp23
      · exact hp24
    · have hlen : ([(2, qP0), (2, qP1), (2, qP2), (2, qP3), (2, qP4), (2, qP5), (3, qP6), (3, qP7), (3, qP8), (3, qP9), (4, qP10), (4, qP11), (4, qP12), (4, qP13), (4, qP14), (4, qP15), (5, qP16), (5, qP17), (5, qP18), (5, qP19), (6, qP20), (6, qP21), (6, qP22), (6, qP23), (7, qP24)] : List (ℕ × Poly4)).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hlen] at hget; cases hget
  apply hψ_ne
  refine state_eq_zero_of_gb_and_basis4 ordQuquart ψ (qGBList.map Prod.snd) ?_ ?_ qB (by decide) qB_steps ?_
  · intro P hP; exact List.all_eq_true.mp qRules_valid P hP
  · intro P hP
    simp only [qGBList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
    · exact hp7
    · exact hp8
    · exact hp9
    · exact hp10
    · exact hp11
    · exact hp12
    · exact hp13
    · exact hp14
    · exact hp15
    · exact hp16
    · exact hp17
    · exact hp18
    · exact hp19
    · exact hp20
    · exact hp21
    · exact hp22
    · exact hp23
    · exact hp24
    · exact hp25
  · intro w hw; simp [qB, qB_17] at hw

/-! ### Part 3: Flagship Ququart (`d = 4`) & Superadditivity (`d = 5, 7`) Theorems -/

/-- **Theorem (Ququart 1D Open Cutoff Lower Bound `L_min^{1D,open}(4) ≥ 17`)**:
    Explicit rank-6 pure `{-1, 0, 1}` PSD two-ququart interaction that is frustration-free at
    `L = 16` and frustrated at `L = 17` (beating Wave-1's `15` and the classical diagonal `5`). -/
theorem ququart_1d_open_lower_17 :
    ∃ h : TwoQuditOp 4, h.PosSemidef ∧ IsFF1DOpenQ h 16 ∧ ¬ IsFF1DOpenQ h 17 :=
  ⟨hQuquartOpen, hQuquartOpen_posSemidef, isFF1DOpenQ_hQuquartOpen_16, not_isFF1DOpenQ_hQuquartOpen_17⟩

/-- **Corollary (Ququart 2D Open Cutoff Lower Bound `L_min^{2D,open}(4) ≥ 17`)**. -/
theorem ququart_2d_open_lower_17 :
    ∃ hH hV : TwoQuditOp 4, hH.PosSemidef ∧ hV.PosSemidef ∧
      IsFF2DOpenQ hH hV 16 ∧ ¬ IsFF2DOpenQ hH hV 17 :=
  ⟨hQuquartOpen, 0, hQuquartOpen_posSemidef, Matrix.PosSemidef.zero,
    (isFF2DOpenQ_zeroV_iff hQuquartOpen (by omega)).mpr isFF1DOpenQ_hQuquartOpen_16,
    fun h => not_isFF1DOpenQ_hQuquartOpen_17 ((isFF2DOpenQ_zeroV_iff hQuquartOpen (by omega)).mp h)⟩

/-- **Corollary (`d = 5` 1D Open Cutoff Lower Bound `L_min^{1D,open}(5) ≥ 18`)**:
    Coupling `hQuquartOpen` (`d = 4, L = 16`) with `padOne_witness` (`d = 1, L = 1`) via
    `superadditivity_1d_open` beats BOTH `QutritBounds` (`17`) and `VarB(5)` (`16`)! -/
theorem qudit_d5_open_lower_18 :
    ∃ h : TwoQuditOp 5, h.PosSemidef ∧ IsFF1DOpenQ h 17 ∧ ¬ IsFF1DOpenQ h 18 :=
  ⟨blockChainOpQ hQuquartOpen (1 : TwoQuditOp 1),
    superadditivity_1d_open hQuquartOpen_posSemidef padOne_witness.1
      isFF1DOpenQ_hQuquartOpen_16 not_isFF1DOpenQ_hQuquartOpen_17
      padOne_witness.2.1 padOne_witness.2.2⟩

/-- **Corollary (`d = 5` 2D Open Cutoff Lower Bound `L_min^{2D,open}(5) ≥ 18`)**. -/
theorem qudit_d5_2d_open_lower_18 :
    ∃ hH hV : TwoQuditOp 5, hH.PosSemidef ∧ hV.PosSemidef ∧
      IsFF2DOpenQ hH hV 17 ∧ ¬ IsFF2DOpenQ hH hV 18 := by
  obtain ⟨h, hpsd, hff, hfr⟩ := qudit_d5_open_lower_18
  exact ⟨h, 0, hpsd, Matrix.PosSemidef.zero,
    (isFF2DOpenQ_zeroV_iff h (by omega)).mpr hff,
    fun h2d => hfr ((isFF2DOpenQ_zeroV_iff h (by omega)).mp h2d)⟩

/-- **Corollary (`d = 7` 1D Open Cutoff Lower Bound `L_min^{1D,open}(7) ≥ 30`)**:
    Coupling `hQuquartOpen` (`d = 4, L = 16`) with `hQutritOpen` (`d = 3, L = 13`) via
    `superadditivity_1d_open` beats BOTH `QutritBounds` (`28`) and `VarB(7)` (`29`)! -/
theorem qudit_d7_open_lower_30 :
    ∃ h : TwoQuditOp 7, h.PosSemidef ∧ IsFF1DOpenQ h 29 ∧ ¬ IsFF1DOpenQ h 30 :=
  ⟨blockChainOpQ hQuquartOpen hQutritOpen,
    superadditivity_1d_open hQuquartOpen_posSemidef hQutritOpen_posSemidef
      isFF1DOpenQ_hQuquartOpen_16 not_isFF1DOpenQ_hQuquartOpen_17
      isFF1DOpenQ_hQutritOpen_13 not_isFF1DOpenQ_hQutritOpen_14⟩

/-- **Corollary (`d = 7` 2D Open Cutoff Lower Bound `L_min^{2D,open}(7) ≥ 30`)**. -/
theorem qudit_d7_2d_open_lower_30 :
    ∃ hH hV : TwoQuditOp 7, hH.PosSemidef ∧ hV.PosSemidef ∧
      IsFF2DOpenQ hH hV 29 ∧ ¬ IsFF2DOpenQ hH hV 30 := by
  obtain ⟨h, hpsd, hff, hfr⟩ := qudit_d7_open_lower_30
  exact ⟨h, 0, hpsd, Matrix.PosSemidef.zero,
    (isFF2DOpenQ_zeroV_iff h (by omega)).mpr hff,
    fun h2d => hfr ((isFF2DOpenQ_zeroV_iff h (by omega)).mp h2d)⟩

end PU2
