module

public import PU2.QutritRank5Complete

@[expose] public section


/-!
# PU2.QutritRank5Branch4: Complete Branch-4A (`g_3 ≥ 5` & `BothSing3`) Closure and Core Tools for Qutrit Rank 5

Provides the core Branch-4 structural machinery and unconditional closure of ALL both-singular
(`BothSing3 h`, including all `g_3 ≥ 5`) cases of Qutrit (`d = 3`) Rank 5 (`dim K = 4`) under
`IsFF1DOpenQ h 5` (and hence both 1D open `L = 6` and 1D periodic `L = 5`):
1. Universal period-3/4 product states, open TI-MPS constructors, local `GL₃(ℂ)` basis-change
   equivalence (`localBasisOp3`), 2D row-support reduction, and universal quotient TI-MPS theorem
   (`quotient_invariant_ti_mps`).
2. Explicit rank-collapse witness obstructions (`k0_not_ff6`, `ks_nf2_g3_ge_four_prodState`).
3. Complete classification of `BothSing3 h` via `x2_tensor_e0_ff`, univariate polynomial Cramer
   classification (`rank1_cramer_classify`), `subspace_S_Y2_dim3_ff`, and
   `qutrit_dimK_four_g3_ge_four_both_sing_ff` (with corollary `qutrit_dimK_four_g3_ge_five_ff`).
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

private lemma range_vec2 {α : Type*} (a b : α) : ({a, b} : Set α) = Set.range ![a, b] := by
  ext x; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma range_vec3 {α : Type*} (a b c : α) : ({a, b, c} : Set α) = Set.range ![a, b, c] := by
  ext x; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma range_vec4 {α : Type*} (a b c d : α) : ({a, b, c, d} : Set α) = Set.range ![a, b, c, d] := by
  ext x; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma poly_coeff_one_mul (p q : Polynomial ℂ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

private lemma poly_X_sq_coeff_zero_one :
    (Polynomial.X ^ 2 : Polynomial ℂ).coeff 0 = 0 ∧ (Polynomial.X ^ 2 : Polynomial ℂ).coeff 1 = 0 := by
  rw [pow_two]; simp [Polynomial.mul_coeff_zero]

lemma rev_mem_gs_b4 {d n : ℕ} {h : TwoQuditOp d}
    {Φ : QState d (Fin n)} (hΦ : Φ ∈ GroundSpace1DOpenQ h n) :
    (fun s : Fin n → Fin d => Φ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ (revOp h) n := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]; intro t
  rw [mem_opKerQ_revOp_iff]
  let j : Fin n := ⟨n - 2 - i.val, by omega⟩
  have hj : j.val + 1 < n := by dsimp [j]; omega
  have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  have hsat := (applyTwoSiteQ_eq_zero_iff h hnej Φ).mp (hΦ j hj) (fun k => t k.rev)
  have heq : (fun p : Fin d × Fin d => sliceQ (fun s => Φ (fun k => s k.rev)) i ⟨i.val + 1, hi⟩ t (p.2, p.1)) =
      sliceQ Φ j ⟨j.val + 1, hj⟩ (fun k => t k.rev) := by
    ext ⟨a, b⟩
    simp only [sliceQ]
    congr 1; funext k
    simp only [setTwoQ]
    have hrev_j : j.rev = ⟨i.val + 1, hi⟩ := by apply Fin.ext; simp [Fin.rev, j]; omega
    have hrev_j1 : (⟨j.val + 1, hj⟩ : Fin n).rev = i := by apply Fin.ext; simp [Fin.rev, j]; omega
    by_cases hkj : k = j
    · subst hkj; rw [hrev_j]; simp [hne.symm]
    · by_cases hkj1 : k = ⟨j.val + 1, hj⟩
      · subst hkj1; rw [hrev_j1]; simp [hkj]
      · have hk1 : k.rev ≠ i := fun e => hkj1 (by rw [← Fin.rev_rev k, e, ← hrev_j1, Fin.rev_rev])
        have hk2 : k.rev ≠ ⟨i.val + 1, hi⟩ := fun e => hkj (by rw [← Fin.rev_rev k, e, ← hrev_j, Fin.rev_rev])
        simp [hkj, hkj1, hk1, hk2]
  rw [heq]; exact hsat

lemma finrank_gs_revOp_b4 {d : ℕ} (h : TwoQuditOp d) (n : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) n) =
      Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
  have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
  let eG : GroundSpace1DOpenQ h n ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) n :=
    { toFun := fun Φ => ⟨fun s => Φ.val (fun i => s i.rev), rev_mem_gs_b4 Φ.2⟩
      invFun := fun Φ => ⟨fun s => Φ.val (fun i => s i.rev), by
        have h1 := rev_mem_gs_b4 Φ.2; rwa [hrr] at h1⟩
      left_inv := fun Φ => by apply Subtype.ext; ext s; simp
      right_inv := fun Φ => by apply Subtype.ext; ext s; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact eG.symm.finrank_eq

lemma finrank_opKerQ_revOp_b4 {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (opKerQ (revOp h)) = Module.finrank ℂ (opKerQ h) := by
  let eK : opKerQ h ≃ₗ[ℂ] opKerQ (revOp h) :=
    { toFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mpr M.2⟩
      invFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mp M.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact eK.symm.finrank_eq

/-! ### Part 4: Complete Branch 4 (`g_3 ≥ 4`) & Flagship Unconditional Qutrit Rank-5 Open Cutoff `= 6` -/

/-! #### Part 4A: Period-3/4 Product States, Bond-Dim-2 TI-MPS, Local `GL₃(ℂ)` Basis Change, and `K₀` Non-FF₆ -/

/-- **Universal Period-3 Product-State Theorem**:
    If `u, v, w ≠ 0` and `u ⊗ v, v ⊗ w, w ⊗ u ∈ opKerQ h`, then `∀ L, IsFF1DOpenQ h L`. -/
lemma period3_prodState_imp_ff {d : ℕ} {h : TwoQuditOp d} {u v w : Qudit d}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : (fun p : Fin d × Fin d => u p.1 * v p.2) ∈ opKerQ h)
    (hvw : (fun p : Fin d × Fin d => v p.1 * w p.2) ∈ opKerQ h)
    (hwu : (fun p : Fin d × Fin d => w p.1 * u p.2) ∈ opKerQ h) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  intro L
  let vec : Fin L → Qudit d := fun i =>
    if i.val % 3 = 0 then u else if i.val % 3 = 1 then v else w
  refine ⟨prodStateQ vec, prodStateQ_ne_zero (fun i => by dsimp [vec]; split_ifs <;> assumption),
    fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
  rw [sliceQ_prodStateQ vec hne t]
  refine (opKerQ h).smul_mem _ ?_
  have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hn : (i.val + 1) % 3 = 1 := by omega
    have hvec : (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) =
        (fun p : Fin d × Fin d => u p.1 * v p.2) := by ext ⟨a, b⟩; simp [vec, h0, hn]
    change (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) ∈ opKerQ h
    rw [hvec]; exact huv
  · have hn : (i.val + 1) % 3 = 2 := by omega
    have hvec : (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) =
        (fun p : Fin d × Fin d => v p.1 * w p.2) := by ext ⟨a, b⟩; simp [vec, h1, hn]
    change (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) ∈ opKerQ h
    rw [hvec]; exact hvw
  · have hn : (i.val + 1) % 3 = 0 := by omega
    have hvec : (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) =
        (fun p : Fin d × Fin d => w p.1 * u p.2) := by ext ⟨a, b⟩; simp [vec, h2, hn]
    change (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) ∈ opKerQ h
    rw [hvec]; exact hwu

/-- **Universal Period-4 Product-State Theorem**:
    If `u, v, w, x ≠ 0` and `u ⊗ v, v ⊗ w, w ⊗ x, x ⊗ u ∈ opKerQ h`, then `∀ L, IsFF1DOpenQ h L`. -/
lemma period4_prodState_imp_ff {d : ℕ} {h : TwoQuditOp d} {u v w x : Qudit d}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hx : x ≠ 0)
    (huv : (fun p : Fin d × Fin d => u p.1 * v p.2) ∈ opKerQ h)
    (hvw : (fun p : Fin d × Fin d => v p.1 * w p.2) ∈ opKerQ h)
    (hwx : (fun p : Fin d × Fin d => w p.1 * x p.2) ∈ opKerQ h)
    (hxu : (fun p : Fin d × Fin d => x p.1 * u p.2) ∈ opKerQ h) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  intro L
  let vec : Fin L → Qudit d := fun i =>
    if i.val % 4 = 0 then u else if i.val % 4 = 1 then v else if i.val % 4 = 2 then w else x
  refine ⟨prodStateQ vec, prodStateQ_ne_zero (fun i => by dsimp [vec]; split_ifs <;> assumption),
    fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
  rw [sliceQ_prodStateQ vec hne t]
  refine (opKerQ h).smul_mem _ ?_
  have hmod : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hn : (i.val + 1) % 4 = 1 := by omega
    have hvec : (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) =
        (fun p : Fin d × Fin d => u p.1 * v p.2) := by ext ⟨a, b⟩; simp [vec, h0, hn]
    change (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) ∈ opKerQ h
    rw [hvec]; exact huv
  · have hn : (i.val + 1) % 4 = 2 := by omega
    have hvec : (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) =
        (fun p : Fin d × Fin d => v p.1 * w p.2) := by ext ⟨a, b⟩; simp [vec, h1, hn]
    change (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) ∈ opKerQ h
    rw [hvec]; exact hvw
  · have hn : (i.val + 1) % 4 = 3 := by omega
    have hvec : (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) =
        (fun p : Fin d × Fin d => w p.1 * x p.2) := by ext ⟨a, b⟩; simp [vec, h2, hn]
    change (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) ∈ opKerQ h
    rw [hvec]; exact hwx
  · have hn : (i.val + 1) % 4 = 0 := by omega
    have hvec : (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) =
        (fun p : Fin d × Fin d => x p.1 * u p.2) := by ext ⟨a, b⟩; simp [vec, h3, hn]
    change (fun p : Fin d × Fin d => vec i p.1 * vec ⟨i.val + 1, hi⟩ p.2) ∈ opKerQ h
    rw [hvec]; exact hxu

/-- **General Open-Boundary TI-MPS Witness**:
    Given bond dimension `D`, site matrices `A : Fin d → Matrix (Fin D) (Fin D) ℂ` such that
    every 2-site matrix entry `(a, b) ↦ (A b * A a) i j` lies in `opKerQ h`, and boundary
    vectors `l, r : Fin D → ℂ` with `∀ L, ∃ s, (l ⬝ᵥ (∏_{k=0}^{L-1} A (s k)) *ᵥ r) ≠ 0`,
    `h` is open frustration-free for EVERY `L : ℕ`! -/
private def mpsProd {d D : ℕ} (A : Fin d → Matrix (Fin D) (Fin D) ℂ) :
    ∀ {L : ℕ}, (Fin L → Fin d) → Matrix (Fin D) (Fin D) ℂ
  | 0, _ => 1
  | _ + 1, s => A (s (Fin.last _)) * mpsProd A (Fin.init s)

private lemma mpsProd_split {d D : ℕ} (A : Fin d → Matrix (Fin D) (Fin D) ℂ) :
    ∀ {L : ℕ} (i : Fin L) (hi : i.val + 1 < L) (s : Fin L → Fin d),
      ∃ (P_L P_R : Matrix (Fin D) (Fin D) ℂ),
        ∀ a b : Fin d, mpsProd A (setTwoQ s i ⟨i.val + 1, hi⟩ a b) = P_L * (A b * A a) * P_R := by
  intro L
  induction L with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i hi s
    by_cases hlast : i.val + 1 = n
    · -- Bond `(n-1, n)` is at the very right end of `Fin (n + 1)`!
      cases n with
      | zero => omega
      | succ m =>
        refine ⟨1, mpsProd A (Fin.init (Fin.init s)), fun a b => ?_⟩
        have h1 : setTwoQ s i ⟨i.val + 1, hi⟩ a b (Fin.last (m + 1)) = b := by
          have heq : (⟨i.val + 1, hi⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext hlast
          have hne : Fin.last (m + 1) ≠ i := by intro e; have := congr_arg Fin.val e; simp at this; omega
          simp [setTwoQ, heq, hne]
        have h2 : Fin.init (setTwoQ s i ⟨i.val + 1, hi⟩ a b) (Fin.last m) = a := by
          have hi_eq : (Fin.last m).castSucc = i := Fin.ext (by simp; omega)
          simp [Fin.init, setTwoQ, hi_eq]
        have h3 : Fin.init (Fin.init (setTwoQ s i ⟨i.val + 1, hi⟩ a b)) = Fin.init (Fin.init s) := by
          funext k
          have hk1 : k.castSucc.castSucc ≠ i := by intro e; have := congr_arg Fin.val e; simp at this; omega
          have hk2 : k.castSucc.castSucc ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this; omega
          simp [Fin.init, setTwoQ, hk1, hk2]
        simp only [mpsProd, h1, h2, h3, Matrix.one_mul, Matrix.mul_assoc]
    · -- Bond `(i, i+1)` lies inside `Fin.init s` (`i.val + 1 < n`)!
      have hi' : i.val + 1 < n := by omega
      let i' : Fin n := ⟨i.val, by omega⟩
      obtain ⟨P_L, P_R, hsplit⟩ := ih i' hi' (Fin.init s)
      refine ⟨A (s (Fin.last n)) * P_L, P_R, fun a b => ?_⟩
      have hlast_ne1 : Fin.last n ≠ i := by intro e; have := congr_arg Fin.val e; simp at this; omega
      have hlast_ne2 : Fin.last n ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this; omega
      have hval_last : setTwoQ s i ⟨i.val + 1, hi⟩ a b (Fin.last n) = s (Fin.last n) := by
        simp [setTwoQ, hlast_ne1, hlast_ne2]
      have hinit_eq : Fin.init (setTwoQ s i ⟨i.val + 1, hi⟩ a b) =
          setTwoQ (Fin.init s) i' ⟨i'.val + 1, hi'⟩ a b := by
        funext k
        change setTwoQ s i ⟨i.val + 1, hi⟩ a b k.castSucc = setTwoQ (Fin.init s) i' ⟨i'.val + 1, hi'⟩ a b k
        simp only [setTwoQ, Fin.init]
        by_cases e1 : k.castSucc = i
        · have e1' : k = i' := Fin.ext (by simpa [i'] using congr_arg Fin.val e1)
          simp only [e1, ↓reduceIte]; simp only [e1', ↓reduceIte]
        · have e1' : k ≠ i' := fun h => e1 (Fin.ext (by simpa [i'] using congr_arg Fin.val h))
          by_cases e2 : k.castSucc = ⟨i.val + 1, hi⟩
          · have e2' : k = ⟨i'.val + 1, hi'⟩ := Fin.ext (by simpa [i'] using congr_arg Fin.val e2)
            simp only [e1, ↓reduceIte]; simp only [e2, ↓reduceIte]
            simp only [e1', ↓reduceIte]; simp only [e2', ↓reduceIte]
          · have e2' : k ≠ ⟨i'.val + 1, hi'⟩ := fun h => e2 (Fin.ext (by simpa [i'] using congr_arg Fin.val h))
            simp only [e1, e2, ↓reduceIte]; simp only [e1', e2', ↓reduceIte]
      simp only [mpsProd, hval_last, hinit_eq, hsplit a b, Matrix.mul_assoc]

private lemma tiMPS_open_ff {d D : ℕ} (h : TwoQuditOp d)
    (A : Fin d → Matrix (Fin D) (Fin D) ℂ)
    (hbond : ∀ i j : Fin D, (fun p : Fin d × Fin d => (A p.2 * A p.1) i j) ∈ opKerQ h)
    (hnz : ∀ L : ℕ, ∃ (l r : Fin D → ℂ) (s : Fin L → Fin d), l ⬝ᵥ (mpsProd A s *ᵥ r) ≠ 0) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  intro L
  obtain ⟨l, r, s₀, hs₀⟩ := hnz L
  let ψ : QState d (Fin L) := fun s => l ⬝ᵥ (mpsProd A s *ᵥ r)
  refine ⟨ψ, fun h0 => hs₀ (congr_fun h0 s₀), fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
  obtain ⟨P_L, P_R, hsplit⟩ := mpsProd_split A i hi t
  have hslice : sliceQ ψ i ⟨i.val + 1, hi⟩ t =
      ∑ p : Fin D, ∑ q : Fin D, ((P_Lᵀ *ᵥ l) p * (P_R *ᵥ r) q) •
        (fun ab : Fin d × Fin d => (A ab.2 * A ab.1) p q) := by
    ext ⟨a, b⟩
    simp only [sliceQ, ψ, hsplit a b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hM : ∀ x y : Fin D, (P_L * (A b * A a) * P_R) x y =
        ∑ q : Fin D, (∑ p : Fin D, P_L x p * (A b * A a) p q) * P_R q y := fun x y => by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun q _ => by rw [Matrix.mul_apply]
    simp_rw [hM]
    calc ∑ x : Fin D, l x * ∑ y : Fin D,
            (∑ q : Fin D, (∑ p : Fin D, P_L x p * (A b * A a) p q) * P_R q y) * r y
        = ∑ x : Fin D, ∑ y : Fin D, ∑ q : Fin D, ∑ p : Fin D,
            l x * (P_L x p * (A b * A a) p q * P_R q y * r y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ p : Fin D, ∑ q : Fin D, ∑ x : Fin D, ∑ y : Fin D,
            (P_L x p * l x) * (P_R q y * r y) * (A b * A a) p q := by
          rw [Finset.sum_comm]
          have h1 : ∀ y, (∑ x, ∑ q, ∑ p, l x * (P_L x p * (A b * A a) p q * P_R q y * r y)) =
              ∑ p, ∑ q, ∑ x, (P_L x p * l x) * (P_R q y * r y) * (A b * A a) p q := fun y => by
            calc (∑ x, ∑ q, ∑ p, l x * (P_L x p * (A b * A a) p q * P_R q y * r y))
                = ∑ q, ∑ x, ∑ p, l x * (P_L x p * (A b * A a) p q * P_R q y * r y) := Finset.sum_comm
              _ = ∑ q, ∑ p, ∑ x, l x * (P_L x p * (A b * A a) p q * P_R q y * r y) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ p, ∑ q, ∑ x, l x * (P_L x p * (A b * A a) p q * P_R q y * r y) := Finset.sum_comm
              _ = ∑ p, ∑ q, ∑ x, (P_L x p * l x) * (P_R q y * r y) * (A b * A a) p q :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ p : Fin D, ∑ q : Fin D, (∑ x : Fin D, P_L x p * l x) * (∑ y : Fin D, P_R q y * r y) * (A b * A a) p q := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  rw [hslice]
  exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => (opKerQ h).smul_mem _ (hbond p q)

/-- **Explicit Bond-Dim-2 TI-MPS for NF1 Hit #2**:
    If `E₀₁, E₁₂, E₀₂, e₁ E₁₁ + h₀ E₂₀ ∈ opKerQ h` (`e₁ ≠ 0`, `h₀ ≠ 0`), then `∀ L, IsFF1DOpenQ h L`! -/
lemma tiMPS_bond2_nf1_c1_ff (h : TwoQuditOp 3) (e₁ h₀ : ℂ) (he₁ : e₁ ≠ 0)
    (h01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ opKerQ h)
    (h12 : (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0) ∈ opKerQ h)
    (h02 : (fun p : Fin 3 × Fin 3 => if p = (0, 2) then (1 : ℂ) else 0) ∈ opKerQ h)
    (h11_20 : (fun p : Fin 3 × Fin 3 => (if p = (1, 1) then e₁ else 0) + (if p = (2, 0) then h₀ else 0)) ∈ opKerQ h) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  -- Pick `s : ℂ` with `s ^ 2 = e₁` (`IsAlgClosed.exists_pow_nat_eq`)!
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq e₁ (by decide : 0 < 2)
  have hs_ne : s ≠ 0 := fun h0 => he₁ (by rw [← hs, h0]; norm_num)
  let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
    | 0 => Matrix.of ![![0, 0], ![1, 0]]
    | 1 => Matrix.of ![![0, 0], ![0, s]]
    | 2 => Matrix.of ![![0, h₀], ![0, 0]]
  refine tiMPS_open_ff h A (fun i j => ?_) (fun L => ?_)
  · fin_cases i <;> fin_cases j <;> dsimp only
    · -- `(0, 0)` entry = `h₀ * E₀₂`
      have heq : (fun p : Fin 3 × Fin 3 => (A p.2 * A p.1) 0 0) =
          h₀ • (fun p : Fin 3 × Fin 3 => if p = (0, 2) then (1 : ℂ) else 0) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      change (fun p : Fin 3 × Fin 3 => (A p.2 * A p.1) 0 0) ∈ opKerQ h
      rw [heq]; exact (opKerQ h).smul_mem h₀ h02
    · -- `(0, 1)` entry = `(s * h₀) * E₁₂`
      have heq : (fun p : Fin 3 × Fin 3 => (A p.2 * A p.1) 0 1) =
          (s * h₀) • (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      change (fun p : Fin 3 × Fin 3 => (A p.2 * A p.1) 0 1) ∈ opKerQ h
      rw [heq]; exact (opKerQ h).smul_mem (s * h₀) h12
    · -- `(1, 0)` entry = `s * E₀₁`
      have heq : (fun p : Fin 3 × Fin 3 => (A p.2 * A p.1) 1 0) =
          s • (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      change (fun p : Fin 3 × Fin 3 => (A p.2 * A p.1) 1 0) ∈ opKerQ h
      rw [heq]; exact (opKerQ h).smul_mem s h01
    · -- `(1, 1)` entry = `s^2 * E₁₁ + h₀ * E₂₀ = e₁ E₁₁ + h₀ E₂₀`!
      have heq : (fun p : Fin 3 × Fin 3 => (A p.2 * A p.1) 1 1) =
          (fun p : Fin 3 × Fin 3 => (if p = (1, 1) then e₁ else 0) + (if p = (2, 0) then h₀ else 0)) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
          simp [A, Matrix.mul_apply, Fin.sum_univ_two, ← hs, pow_two]
      change (fun p : Fin 3 × Fin 3 => (A p.2 * A p.1) 1 1) ∈ opKerQ h
      rw [heq]; exact h11_20
  · refine ⟨Pi.single 1 1, Pi.single 1 1, fun _ => 1, ?_⟩
    have hpow : ∀ n : ℕ, (mpsProd A (fun _ : Fin n => (1 : Fin 3))) 1 1 = s ^ n := by
      intro n; induction n with
      | zero => simp [mpsProd]
      | succ m ih =>
        have h1 : (mpsProd A (fun _ : Fin (m + 1) => (1 : Fin 3))) 1 1 =
            ∑ k : Fin 2, A 1 1 k * (mpsProd A (fun _ : Fin m => (1 : Fin 3))) k 1 := rfl
        rw [h1, Fin.sum_univ_two, ih]; simp [A, pow_succ']
    have hdot : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ⬝ᵥ (mpsProd A (fun _ : Fin L => (1 : Fin 3)) *ᵥ Pi.single 1 1) =
        (mpsProd A (fun _ : Fin L => (1 : Fin 3))) 1 1 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hdot, hpow L]; exact pow_ne_zero L hs_ne

/-- **Local `GL₃(ℂ)` Basis-Change Operator**:
    For an invertible `E : Matrix (Fin 3) (Fin 3) ℂ` (`hE : IsUnit E.det`), `localBasisOp3 h E`
    has kernel `{ M : (E ⊗ E) *ᵥ M ∈ opKerQ h }`, preserving `finrank (opKerQ h)`,
    `finrank (GroundSpace1DOpenQ h L)`, `IsFF1DOpenQ h L`, and `cFirst` / `cLast` singularity! -/
noncomputable def localBasisE2 (E : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q => E p.1 q.1 * E p.2 q.2

noncomputable def localBasisOp3 (h : TwoQuditOp 3) (E : Matrix (Fin 3) (Fin 3) ℂ) : TwoQuditOp 3 :=
  opOfSubspace ((opKerQ h).comap (localBasisE2 E).mulVecLin)

lemma mem_opKerQ_localBasisOp3_iff (h : TwoQuditOp 3) (E : Matrix (Fin 3) (Fin 3) ℂ)
    (M : TwoQudit 3) :
    M ∈ opKerQ (localBasisOp3 h E) ↔ localBasisE2 E *ᵥ M ∈ opKerQ h := by
  simp only [localBasisOp3, opKerQ_opOfSubspace, Submodule.mem_comap, Matrix.mulVecLin_apply]

private lemma localBasisE2_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    localBasisE2 A * localBasisE2 B = localBasisE2 (A * B) := by
  ext ⟨a, b⟩ ⟨i, j⟩
  simp only [Matrix.mul_apply, localBasisE2, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring

private lemma localBasisE2_one : localBasisE2 (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨i, j⟩
  simp only [localBasisE2, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases e1 : a = i <;> by_cases e2 : b = j <;> simp [e1, e2]

lemma localBasisE2_inv_mul (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det) :
    localBasisE2 E⁻¹ * localBasisE2 E = 1 := by
  rw [localBasisE2_mul, Matrix.nonsing_inv_mul _ hE, localBasisE2_one]

private lemma localBasisE2_mul_inv (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det) :
    localBasisE2 E * localBasisE2 E⁻¹ = 1 := by
  rw [localBasisE2_mul, Matrix.mul_nonsing_inv _ hE, localBasisE2_one]

private lemma localBasisE2_tensorVec (E : Matrix (Fin 3) (Fin 3) ℂ) (u v : Qudit 3) :
    localBasisE2 E *ᵥ tensorVecQ u v = tensorVecQ (E *ᵥ u) (E *ᵥ v) := by
  ext ⟨a, b⟩
  simp only [tensorVecQ, Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

private noncomputable def localBasisLiftL (E : Matrix (Fin 3) (Fin 3) ℂ) (L : ℕ) :
    QState 3 (Fin L) →ₗ[ℂ] QState 3 (Fin L) where
  toFun φ s := ∑ t : Fin L → Fin 3, (∏ k : Fin L, E (s k) (t k)) * φ t
  map_add' _ _ := by ext s; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring

private lemma localBasisLiftL_comp (A B : Matrix (Fin 3) (Fin 3) ℂ) (L : ℕ) (φ : QState 3 (Fin L)) :
    localBasisLiftL A L (localBasisLiftL B L φ) = localBasisLiftL (A * B) L φ := by
  ext s
  simp only [localBasisLiftL, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : (∑ t : Fin L → Fin 3, (∏ k : Fin L, A (s k) (t k)) * ((∏ k : Fin L, B (t k) (u k)) * φ u)) =
      (∑ t : Fin L → Fin 3, ∏ k : Fin L, A (s k) (t k) * B (t k) (u k)) * φ u := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [h1, ← Fintype.prod_sum (fun (k : Fin L) (a : Fin 3) => A (s k) a * B a (u k))]
  rfl

private lemma localBasisLiftL_one (L : ℕ) (φ : QState 3 (Fin L)) :
    localBasisLiftL 1 L φ = φ := by
  ext s
  simp only [localBasisLiftL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    have hex : ∃ k : Fin L, s k ≠ t k := by by_contra hall; push Not at hall; exact ht (funext hall).symm
    rcases hex with ⟨k, hk⟩
    have hp : (∏ j : Fin L, (1 : Matrix (Fin 3) (Fin 3) ℂ) (s j) (t j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [hp, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma sum_split_two_c {L m : ℕ} {u w : Fin L} (huw : u ≠ w)
    (F : (Fin L → Fin m) → ℂ) :
    (∑ t : Fin L → Fin m, F t) =
      ∑ bg : { k : Fin L // k ≠ u ∧ k ≠ w } → Fin m,
        ∑ p : Fin m × Fin m,
          F (fun k => if h1 : k = u then p.1 else if h2 : k = w then p.2 else bg ⟨k, h1, h2⟩) := by
  classical
  let e : ({ k : Fin L // k ≠ u ∧ k ≠ w } → Fin m) × (Fin m × Fin m) ≃ (Fin L → Fin m) :=
    { toFun := fun ⟨bg, ⟨a, b⟩⟩ k =>
        if h1 : k = u then a else if h2 : k = w then b else bg ⟨k, h1, h2⟩
      invFun := fun t => (fun k => t k.val, (t u, t w))
      left_inv := fun ⟨bg, ⟨a, b⟩⟩ => by
        ext k
        · simp [k.2.1, k.2.2]
        · simp
        · simp [huw.symm]
      right_inv := fun t => by
        funext k; dsimp only; split_ifs with h1 h2
        · rw [h1]
        · rw [h2]
        · rfl }
  symm
  exact (Fintype.sum_prod_type _).symm.trans (Fintype.sum_equiv e _ _ (fun _ => rfl))

private lemma localBasisLiftL_mem_gs (h : TwoQuditOp 3) (E : Matrix (Fin 3) (Fin 3) ℂ)
    (L : ℕ) (φ : QState 3 (Fin L)) (hφ : φ ∈ GroundSpace1DOpenQ (localBasisOp3 h E) L) :
    localBasisLiftL E L φ ∈ GroundSpace1DOpenQ h L := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]; intro s
  have hsat := (applyTwoSiteQ_eq_zero_iff (localBasisOp3 h E) hne φ).mp (hφ i hi)
  let extendBg (bg : { k : Fin L // k ≠ i ∧ k ≠ ⟨i.val + 1, hi⟩ } → Fin 3) : Fin L → Fin 3 :=
    fun k => if h1 : k = i then 0 else if h2 : k = ⟨i.val + 1, hi⟩ then 0 else bg ⟨k, h1, h2⟩
  have hslice : sliceQ (localBasisLiftL E L φ) i ⟨i.val + 1, hi⟩ s =
      ∑ bg : { k : Fin L // k ≠ i ∧ k ≠ ⟨i.val + 1, hi⟩ } → Fin 3,
        (∏ k : { k : Fin L // k ≠ i ∧ k ≠ ⟨i.val + 1, hi⟩ }, E (s k.val) (bg k)) •
          (localBasisE2 E *ᵥ sliceQ φ i ⟨i.val + 1, hi⟩ (extendBg bg)) := by
    ext ⟨a, b⟩
    simp only [sliceQ, localBasisLiftL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply]
    rw [sum_split_two_c hne]
    refine Finset.sum_congr rfl fun bg _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨p1, p2⟩ _ => ?_
    let t' : Fin L → Fin 3 := fun k =>
      if h1 : k = i then p1 else if h2 : k = ⟨i.val + 1, hi⟩ then p2 else bg ⟨k, h1, h2⟩
    have ht'_eq : t' = setTwoQ (extendBg bg) i ⟨i.val + 1, hi⟩ p1 p2 := by
      funext k; simp only [t', setTwoQ, extendBg]; split_ifs <;> rfl
    have hprod_split :
        (∏ k : Fin L, E (setTwoQ s i ⟨i.val + 1, hi⟩ a b k) (t' k)) =
          (∏ k : { k : Fin L // k ≠ i ∧ k ≠ ⟨i.val + 1, hi⟩ }, E (s k.val) (bg k)) * (E a p1 * E b p2) := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin L)) := Finset.mem_univ i
      have hj_mem : (⟨i.val + 1, hi⟩ : Fin L) ∈ (Finset.univ : Finset (Fin L)).erase i :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      have hti : E (setTwoQ s i ⟨i.val + 1, hi⟩ a b i) (t' i) = E a p1 := by simp [t', setTwoQ]
      have htj : E (setTwoQ s i ⟨i.val + 1, hi⟩ a b ⟨i.val + 1, hi⟩) (t' ⟨i.val + 1, hi⟩) = E b p2 := by
        simp [t', setTwoQ, hne.symm]
      rw [hti, htj]
      have hrest : (∏ k ∈ (Finset.univ.erase i).erase ⟨i.val + 1, hi⟩,
            E (setTwoQ s i ⟨i.val + 1, hi⟩ a b k) (t' k)) =
          ∏ k : { k : Fin L // k ≠ i ∧ k ≠ ⟨i.val + 1, hi⟩ }, E (s k.val) (bg k) := by
        symm
        refine Finset.prod_bij (fun k _ => k.val)
          (fun k _ => Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ he => Subtype.ext he)
          (fun k hk => ⟨⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩,
            Finset.mem_univ _, rfl⟩)
          (fun k _ => by simp [setTwoQ, t', k.2.1, k.2.2])
      rw [hrest]; ring
    dsimp only
    change (∏ k : Fin L, E (setTwoQ s i ⟨i.val + 1, hi⟩ a b k) (t' k)) * φ t' =
      (∏ k : { k : Fin L // k ≠ i ∧ k ≠ ⟨i.val + 1, hi⟩ }, E (s k.val) (bg k)) *
        (E a p1 * E b p2 * φ (setTwoQ (extendBg bg) i ⟨i.val + 1, hi⟩ p1 p2))
    rw [hprod_split, ht'_eq]; ring
  rw [hslice]
  exact Submodule.sum_mem _ fun bg _ =>
    (opKerQ h).smul_mem _ ((mem_opKerQ_localBasisOp3_iff h E _).mp (hsat (extendBg bg)))

private noncomputable def localBasisGsEquiv (h : TwoQuditOp 3) (E : Matrix (Fin 3) (Fin 3) ℂ)
    (hE : IsUnit E.det) (L : ℕ) :
    GroundSpace1DOpenQ (localBasisOp3 h E) L ≃ₗ[ℂ] GroundSpace1DOpenQ h L where
  toFun φ := ⟨localBasisLiftL E L φ.val, localBasisLiftL_mem_gs h E L φ.val φ.2⟩
  invFun ψ := ⟨localBasisLiftL E⁻¹ L ψ.val, by
    have hker_eq : opKerQ (localBasisOp3 (localBasisOp3 h E) E⁻¹) = opKerQ h := by
      ext M
      rw [mem_opKerQ_localBasisOp3_iff, mem_opKerQ_localBasisOp3_iff,
        Matrix.mulVec_mulVec, localBasisE2_mul_inv E hE, Matrix.one_mulVec]
    have hmem' : ψ.val ∈ GroundSpace1DOpenQ (localBasisOp3 (localBasisOp3 h E) E⁻¹) L := by
      intro i hi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff _ hne, hker_eq]
      exact (applyTwoSiteQ_eq_zero_iff h hne ψ.val).mp (ψ.2 i hi)
    exact localBasisLiftL_mem_gs (localBasisOp3 h E) E⁻¹ L ψ.val hmem'⟩
  left_inv φ := Subtype.ext (by
    change localBasisLiftL E⁻¹ L (localBasisLiftL E L φ.val) = φ.val
    rw [localBasisLiftL_comp, Matrix.nonsing_inv_mul _ hE, localBasisLiftL_one])
  right_inv ψ := Subtype.ext (by
    change localBasisLiftL E L (localBasisLiftL E⁻¹ L ψ.val) = ψ.val
    rw [localBasisLiftL_comp, Matrix.mul_nonsing_inv _ hE, localBasisLiftL_one])
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

lemma finrank_opKerQ_localBasisOp3 (h : TwoQuditOp 3) (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det) :
    Module.finrank ℂ (opKerQ (localBasisOp3 h E)) = Module.finrank ℂ (opKerQ h) := by
  let eK : opKerQ (localBasisOp3 h E) ≃ₗ[ℂ] opKerQ h :=
    { toFun := fun M => ⟨localBasisE2 E *ᵥ M.val, (mem_opKerQ_localBasisOp3_iff h E M.val).mp M.2⟩
      invFun := fun N => ⟨localBasisE2 E⁻¹ *ᵥ N.val, (mem_opKerQ_localBasisOp3_iff h E _).mpr (by
        rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv E hE, Matrix.one_mulVec]; exact N.2)⟩
      left_inv := fun M => Subtype.ext (by
        change localBasisE2 E⁻¹ *ᵥ (localBasisE2 E *ᵥ M.val) = M.val
        rw [Matrix.mulVec_mulVec, localBasisE2_inv_mul E hE, Matrix.one_mulVec])
      right_inv := fun N => Subtype.ext (by
        change localBasisE2 E *ᵥ (localBasisE2 E⁻¹ *ᵥ N.val) = N.val
        rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv E hE, Matrix.one_mulVec])
      map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun _ _ => Subtype.ext (by simp [Matrix.mulVec_smul]) }
  exact eK.finrank_eq

lemma finrank_gs_localBasisOp3 (h : TwoQuditOp 3) (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det) (L : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ (localBasisOp3 h E) L) = Module.finrank ℂ (GroundSpace1DOpenQ h L) :=
  (localBasisGsEquiv h E hE L).finrank_eq

lemma isFF1DOpenQ_localBasisOp3_iff (h : TwoQuditOp 3) (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det) (L : ℕ) :
    IsFF1DOpenQ (localBasisOp3 h E) L ↔ IsFF1DOpenQ h L := by
  rw [isFF1DOpenQ_iff_finrank_pos, isFF1DOpenQ_iff_finrank_pos, finrank_gs_localBasisOp3 h E hE L]

/-- **2D Row-Support Reduction**:
    If `dim S = 2`, `opKerQ h ≤ tensorSubspace S ⊤`, and `IsFF1DOpenQ h 5`, then `∀ L, IsFF1DOpenQ h L`! -/
private lemma subspace_row_supp_le_two_ff (h : TwoQuditOp 3)
    (S : Submodule ℂ (Qudit 3)) (hdimS : Module.finrank ℂ S = 2)
    (hsub : opKerQ h ≤ tensorSubspace S ⊤) (h5 : IsFF1DOpenQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  have hL3_le : sliceSpanL3 h ≤ opKerQ h ⊓ tensorSubspace S S := by
    rw [sliceSpanL3, Submodule.span_le]; rintro _ ⟨Φ, hΦ, c, rfl⟩
    refine ⟨sliceSpanL3_le_opKerQ h (Submodule.subset_span ⟨Φ, hΦ, c, rfl⟩), ?_⟩
    change (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) ∈ tensorSubspace S S
    rw [mem_tensorSubspace_iff_slices]
    refine ⟨fun b => ?_, fun a => ?_⟩
    · have hmemK := sliceSpanL3_le_opKerQ h (Submodule.subset_span ⟨Φ, hΦ, c, rfl⟩)
      exact ((mem_tensorSubspace_iff_slices S ⊤ _).mp (hsub hmemK)).1 b
    · have hmemK : (fun p : Fin 3 × Fin 3 => Φ ![a, p.1, p.2]) ∈ opKerQ h :=
        sliceSpanR3_le_opKerQ h (Submodule.subset_span ⟨Φ, hΦ, a, rfl⟩)
      exact ((mem_tensorSubspace_iff_slices S ⊤ _).mp (hsub hmemK)).1 c
  by_cases h3 : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S)
  · exact (qubit_subspace_dimK_ge_three_imp_prodState h S hdimS h3).2
  · exact sliceSpanL3_dim_le_two_imp_ff h ((Submodule.finrank_mono hL3_le).trans (by omega)) h5

/-- **Universal Quotient TI-MPS Theorem**:
    Suppose `L_z := algMulL (rowSpaceQ h) 2 z : A_2 → A_3` is bijective (`eL : A_2 ≃ₗ A_3`),
    let `ρ a := eL.symm ∘ₗ algMulR (rowSpaceQ h) 2 (Pi.single a 1) : A_2 →ₗ A_2`,
    and suppose `W < ⊤` is a PROPER `ρ`-invariant subspace of `A_2` containing
    `ker(algMulL (rowSpaceQ h) 3 z ∘ₗ algMulL (rowSpaceQ h) 2 z)`.
    Then `∀ L, IsFF1DOpenQ h L`! -/
lemma quotient_invariant_ti_mps (h : TwoQuditOp 3) (z : Qudit 3)
    (eL : QuadAlg (rowSpaceQ h) 2 ≃ₗ[ℂ] QuadAlg (rowSpaceQ h) 3)
    (heL : ∀ u : QuadAlg (rowSpaceQ h) 2, eL u = algMulL (rowSpaceQ h) 2 z u)
    (W : Submodule ℂ (QuadAlg (rowSpaceQ h) 2))
    (hW_ne_top : W ≠ ⊤)
    (hW_inv : ∀ a : Fin 3, ∀ u ∈ W, eL.symm (algMulR (rowSpaceQ h) 2 (Pi.single a 1) u) ∈ W)
    (hW_ker : LinearMap.ker ((algMulL (rowSpaceQ h) 3 z).comp (algMulL (rowSpaceQ h) 2 z)) ≤ W) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let R := rowSpaceQ h
  let ρ (a : Fin 3) : QuadAlg R 2 →ₗ[ℂ] QuadAlg R 2 :=
    eL.symm.toLinearMap.comp (algMulR R 2 (Pi.single a 1))
  -- Quotient `Q := A_2 / W` has dimension `D := finrank Q ≥ 1`!
  let Q := QuadAlg R 2 ⧸ W
  have hQ_pos : 0 < Module.finrank ℂ Q := by
    rw [Module.finrank_pos_iff]
    have hex : ∃ u : QuadAlg R 2, u ∉ W := by
      by_contra hall; push Not at hall; exact hW_ne_top (eq_top_iff.mpr fun u _ => hall u)
    rcases hex with ⟨u, hu⟩
    exact ⟨⟨W.mkQ u, 0, fun e => hu ((Submodule.Quotient.mk_eq_zero W).mp e)⟩⟩
  let D := Module.finrank ℂ Q
  let bQ : Module.Basis (Fin D) ℂ Q := Module.finBasis ℂ Q
  -- Induced maps `ρ̄ a : Q →ₗ Q`
  let ρbar (a : Fin 3) : Q →ₗ[ℂ] Q :=
    W.liftQ (W.mkQ.comp (ρ a)) (fun u hu => by
      change W.mkQ (ρ a u) = 0; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hW_inv a u hu)
  have hρbar_mk : ∀ (a : Fin 3) (u : QuadAlg R 2), ρbar a (W.mkQ u) = W.mkQ (ρ a u) := fun a u => rfl
  -- Matrices `A a : Matrix (Fin D) (Fin D) ℂ` representing `ρbar a` in basis `bQ`:
  let A (a : Fin 3) : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j => bQ.repr (ρbar a (bQ j)) i
  have hA_mulVec : ∀ (a : Fin 3) (q : Q),
      A a *ᵥ (fun j => bQ.repr q j) = fun i => bQ.repr (ρbar a q) i := by
    intro a q; ext i
    have hq := (bQ.sum_repr q).symm
    conv_rhs => rw [hq, map_sum, map_sum]
    have hfs : ∀ (S : Finset (Fin D)) (f : Fin D → Fin D →₀ ℂ),
        (∑ j ∈ S, f j) i = ∑ j ∈ S, f j i := by
      intro S f; induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hfs]
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- Step 1: Verify the bond condition: for every `r ∈ R`, `∑ a b, r (a, b) • (ρbar b ∘ ρbar a) = 0`!
  have hrel_kill : ∀ (r : TwoQudit 3), r ∈ R → ∀ (q : Q),
      ∑ a : Fin 3, ∑ b : Fin 3, r (a, b) • ρbar b (ρbar a q) = 0 := by
    intro r hr q
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective W q
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) u
    -- Show `∑ a b, r (a, b) • ρ b (ρ a [v]) ∈ ker(L_z ∘ L_z) ≤ W`!
    have hmemW : ∑ a : Fin 3, ∑ b : Fin 3, r (a, b) • ρ b (ρ a ((QuadIdeal R 2).mkQ v)) ∈ W := by
      apply hW_ker
      rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sum, map_sum]
      -- For each `a, b`, `L_z (L_z (ρ b (ρ a [v]))) = [v ⊗ e_a ⊗ e_b]` in `A_4`!
      have hstep : ∀ a b : Fin 3,
          algMulL R 3 z (algMulL R 2 z (ρ b (ρ a ((QuadIdeal R 2).mkQ v)))) =
            (QuadIdeal R 4).mkQ (mulRQ (Pi.single b 1) (mulRQ (Pi.single a 1) v)) := fun a b => by
        have h1 : algMulL R 2 z (ρ b (ρ a ((QuadIdeal R 2).mkQ v))) =
            algMulR R 2 (Pi.single b 1) (ρ a ((QuadIdeal R 2).mkQ v)) := by
          rw [← heL]; exact eL.apply_symm_apply _
        rw [h1, algMul_assoc_all R z (Pi.single b 1)]
        have h2 : algMulL R 2 z (ρ a ((QuadIdeal R 2).mkQ v)) =
            algMulR R 2 (Pi.single a 1) ((QuadIdeal R 2).mkQ v) := by
          rw [← heL]; exact eL.apply_symm_apply _
        rw [h2, algMulR_mkQ, algMulR_mkQ]
      have hsum_eq : ∑ a : Fin 3, algMulL R 3 z (algMulL R 2 z (∑ b : Fin 3, r (a, b) • ρ b (ρ a ((QuadIdeal R 2).mkQ v)))) =
          (QuadIdeal R 4).mkQ (∑ a : Fin 3, ∑ b : Fin 3, r (a, b) • mulRQ (Pi.single b 1) (mulRQ (Pi.single a 1) v)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, map_smul, map_smul, hstep a b]
      rw [hsum_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      -- The sum `∑ a b, r (a, b) • (v ⊗ e_a ⊗ e_b)` lies in `QuadIdeal R 4` (bond `(2, 3)`)!
      have heq_s : (∑ a : Fin 3, ∑ b : Fin 3, r (a, b) • mulRQ (Pi.single b 1) (mulRQ (Pi.single a 1) v)) =
          ∑ t : Fin 2 → Fin 3, v t • embedRelQ (L := 4) ⟨2, by decide⟩ (by decide)
            (fun k => if h0 : k.val < 2 then t ⟨k.val, h0⟩ else 0) r := by
        ext s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulRQ, LinearMap.coe_mk, AddHom.coe_mk, embedRelQ]
        have hinit3 : Fin.init (Fin.init s) = ![s 0, s 1] := by funext k; fin_cases k <;> rfl
        have hlast3 : Fin.init s (Fin.last 2) = s 2 := rfl
        have hlast4 : s (Fin.last 3) = s 3 := rfl
        rw [Finset.sum_eq_single (s 2)]
        · rw [Finset.sum_eq_single (s 3)]
          · rw [Finset.sum_eq_single ![s 0, s 1]]
            · rw [hinit3, hlast3, hlast4, Pi.single_eq_same, Pi.single_eq_same]
              split_ifs with hif
              · change r (s 2, s 3) * (v ![s 0, s 1] * 1 * 1) = v ![s 0, s 1] * r (s 2, s 3); ring
              · exfalso; apply hif; intro k hk2 hk3
                fin_cases k <;> simp_all
            · intro t _ ht
              have hnot : ¬ ∀ k : Fin 4, k ≠ ⟨2, by decide⟩ → k ≠ ⟨3, by decide⟩ →
                  s k = (if h0 : k.val < 2 then t ⟨k.val, h0⟩ else 0) := by
                intro hall; apply ht; funext k; fin_cases k
                · exact (hall 0 (by decide) (by decide)).symm
                · exact (hall 1 (by decide) (by decide)).symm
              simp only [hnot, ↓reduceIte, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro b _ hb; rw [hlast4, Pi.single_eq_of_ne hb.symm]; ring
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_
          rw [hlast3, Pi.single_eq_of_ne ha.symm]; ring
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [heq_s]
      exact Submodule.sum_mem _ fun t _ => (QuadIdeal R 4).smul_mem _
        (Submodule.subset_span ⟨⟨2, by decide⟩, by decide, _, r, hr, rfl⟩)
    have hq_eq : ∑ a : Fin 3, ∑ b : Fin 3, r (a, b) • ρbar b (ρbar a (W.mkQ ((QuadIdeal R 2).mkQ v))) =
        W.mkQ (∑ a : Fin 3, ∑ b : Fin 3, r (a, b) • ρ b (ρ a ((QuadIdeal R 2).mkQ v))) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun b _ => by rw [map_smul, hρbar_mk, hρbar_mk]
    rw [hq_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hmemW
  -- Step 2: Surjectivity `⨆ a, range (ρbar a) = ⊤` implies `∀ L, ∃ s, mpsProd A s ≠ 0`!
  have hsurj_ρbar : (⨆ a : Fin 3, LinearMap.range (ρbar a)) = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective W q
    have hu3 : eL u ∈ ⨆ a : Fin 3, LinearMap.range (algMulR R 2 (Pi.single a 1)) := by
      rw [algMulR_iSup_range_eq_top]; trivial
    have hmap := Submodule.mem_map_of_mem (f := W.mkQ.comp eL.symm.toLinearMap) hu3
    rw [Submodule.map_iSup] at hmap
    have hle : (⨆ a : Fin 3, (LinearMap.range (algMulR R 2 (Pi.single a 1))).map (W.mkQ.comp eL.symm.toLinearMap)) ≤
        ⨆ a : Fin 3, LinearMap.range (ρbar a) := by
      refine iSup_le fun a => ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem a ⟨W.mkQ x, rfl⟩
    have hval : (W.mkQ.comp eL.symm.toLinearMap) (eL u) = W.mkQ u := by
      change W.mkQ (eL.symm (eL u)) = W.mkQ u; rw [eL.symm_apply_apply]
    rw [hval] at hmap; exact hle hmap
  have hmps_top : ∀ L : ℕ, (⨆ s : Fin L → Fin 3, LinearMap.range (mpsProd A s).mulVecLin) = ⊤ := by
    intro L; induction L with
    | zero =>
      rw [eq_top_iff]; intro y _
      refine Submodule.mem_iSup_of_mem Fin.elim0 ⟨y, by simp [mpsProd]⟩
    | succ n ih =>
      -- Since `⨆ a, range (A a) = ⊤` and `⨆ t, range (mpsProd A t) = ⊤`, their composition spans `⊤`!
      have hA_top : (⨆ a : Fin 3, LinearMap.range (A a).mulVecLin) = ⊤ := by
        rw [eq_top_iff]; intro y _
        let q : Q := ∑ j : Fin D, y j • bQ j
        have hq_mem : q ∈ ⨆ a : Fin 3, LinearMap.range (ρbar a) := by rw [hsurj_ρbar]; trivial
        let toCoord : Q →ₗ[ℂ] (Fin D → ℂ) := (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin D)).toLinearMap.comp bQ.repr.toLinearMap
        have hmap := Submodule.mem_map_of_mem (f := toCoord) hq_mem
        rw [Submodule.map_iSup] at hmap
        have hq_y : toCoord q = y := by
          ext i; simp only [toCoord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            q, map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hq_y] at hmap
        have hle_a : (⨆ a : Fin 3, (LinearMap.range (ρbar a)).map toCoord) ≤
            ⨆ a : Fin 3, LinearMap.range (A a).mulVecLin := by
          refine iSup_le fun a => ?_
          rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          exact Submodule.mem_iSup_of_mem a ⟨fun j => bQ.repr x j, hA_mulVec a x⟩
        exact hle_a hmap
      rw [eq_top_iff]; intro y _
      have hy : y ∈ ⨆ a : Fin 3, LinearMap.range (A a).mulVecLin := by rw [hA_top]; trivial
      have hle : (⨆ a : Fin 3, LinearMap.range (A a).mulVecLin) ≤
          ⨆ s : Fin (n + 1) → Fin 3, LinearMap.range (mpsProd A s).mulVecLin := by
        refine iSup_le fun a => ?_
        rintro _ ⟨v, rfl⟩
        have hv : v ∈ ⨆ t : Fin n → Fin 3, LinearMap.range (mpsProd A t).mulVecLin := by rw [ih]; trivial
        have hmap := Submodule.mem_map_of_mem (f := (A a).mulVecLin) hv
        rw [Submodule.map_iSup] at hmap
        have hle_t : (⨆ t : Fin n → Fin 3, (LinearMap.range (mpsProd A t).mulVecLin).map (A a).mulVecLin) ≤
            ⨆ s : Fin (n + 1) → Fin 3, LinearMap.range (mpsProd A s).mulVecLin := by
          refine iSup_le fun t => ?_
          rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          refine Submodule.mem_iSup_of_mem (Fin.snoc t a) ⟨x, ?_⟩
          simp only [Matrix.mulVecLin_apply, mpsProd, Fin.snoc_last, Fin.init_snoc, Matrix.mulVec_mulVec]
        exact hle_t hmap
      exact hle hy
  -- Apply `tiMPS_open_ff`!
  refine tiMPS_open_ff h A (fun i j => ?_) (fun L => ?_)
  · -- Bond condition: `(a, b) ↦ (A b * A a) i j` is orthogonal to every `r ∈ rowSpaceQ h`!
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr
    have hq := hrel_kill r hr (bQ j)
    have hcoord := congr_arg (fun x : Q => bQ.repr x i) hq
    rw [map_zero, map_sum] at hcoord
    have hfs1 : (∑ a : Fin 3, bQ.repr (∑ b : Fin 3, r (a, b) • ρbar b (ρbar a (bQ j)))) i =
        ∑ a : Fin 3, ∑ b : Fin 3, r (a, b) * (A b * A a) i j := by
      have hfs_sum : ∀ (S : Finset (Fin 3)) (f : Fin 3 → Fin D →₀ ℂ),
          (∑ k ∈ S, f k) i = ∑ k ∈ S, f k i := by
        intro S f; induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hfs_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, hfs_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hba : (A b * A a) i j = bQ.repr (ρbar b (ρbar a (bQ j))) i := by
        have h1' := congr_fun (hA_mulVec b (ρbar a (bQ j))) i
        rw [← h1', Matrix.mulVec, dotProduct, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [A, Matrix.of_apply]
      rw [hba]
    rw [hfs1] at hcoord
    simpa [dotProduct, Fintype.sum_prod_type] using hcoord
  · -- Nonzero witness at length `L`: since `⨆ s, range (mpsProd A s) = ⊤` and `D > 0`, `∃ s, mpsProd A s ≠ 0`!
    have hex : ∃ s : Fin L → Fin 3, mpsProd A s ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : (⨆ s : Fin L → Fin 3, LinearMap.range (mpsProd A s).mulVecLin) = ⊥ := by
        rw [eq_bot_iff]; exact iSup_le fun s => by rw [hall s, Matrix.mulVecLin_zero, LinearMap.range_zero]
      rw [hmps_top L] at hbot
      have : Module.finrank ℂ (Fin D → ℂ) = 0 := by rw [← finrank_top, hbot, finrank_bot]
      simp [D] at this; omega
    rcases hex with ⟨s, hs⟩
    have hex_ij : ∃ i j : Fin D, mpsProd A s i j ≠ 0 := by
      by_contra hall; push Not at hall; exact hs (by ext i j; exact hall i j)
    rcases hex_ij with ⟨i, j, hij⟩
    refine ⟨Pi.single i 1, Pi.single j 1, s, ?_⟩
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hij


/-! #### Part 4B: `K₀` Non-FF₆, `KS_NF2` Elimination, Univariate Cramer Rank-1 Classification, and `X₂ ⊗ v₀` Closure -/

/-- **Extremal `K₀` Frustration at `L = 6`**:
    If every `M ∈ opKerQ h` satisfies the 5 defining relations of
    `K₀ = span{E₀₁, E₁₂, (e₀+e₁)⊗e₀, (e₀+e₂)⊗(e₀+e₁)}`, namely
    `M(0,2) = M(2,2) = M(1,1) = 0`, `M(2,0) = M(2,1)`, and `M(0,0) = M(1,0) + M(2,0)`,
    then `¬ IsFF1DOpenQ h 6`! -/
lemma k0_not_ff6 (h : TwoQuditOp 3)
    (hrules : ∀ M ∈ opKerQ h,
      M (0, 2) = 0 ∧ M (2, 2) = 0 ∧ M (1, 1) = 0 ∧
      M (2, 0) = M (2, 1) ∧ M (0, 0) = M (1, 0) + M (2, 0)) :
    ¬ IsFF1DOpenQ h 6 := by
  -- Helper: adjacent-pair rule on any `L`-site ground state
  have hadj : ∀ {L : ℕ} {ψ : QState 3 (Fin L)}, ψ ∈ GroundSpace1DOpenQ h L →
      ∀ (i : Fin L) (hi : i.val + 1 < L) (s : Fin L → Fin 3),
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 0 2) = 0 ∧
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 2 2) = 0 ∧
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 1 1) = 0 ∧
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 2 0) = ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 2 1) ∧
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 0 0) =
          ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 1 0) + ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 2 0) := by
    intro L ψ hψ i hi s
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    exact hrules _ (((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ i hi)) s)
  -- Step 1 (`L = 3`): For any `Φ ∈ G_3`, `Φ ![2, 0, 1] = 0`, `Φ ![2, 1, 2] = 0`, and `Φ ![2, b, c] = 0` for `c ≠ 0`!
  have hG3 : ∀ (Φ : QState 3 (Fin 3)), Φ ∈ GroundSpace1DOpenQ h 3 →
      Φ ![2, 0, 1] = 0 ∧ Φ ![2, 1, 2] = 0 ∧ Φ ![2, 0, 2] = 0 ∧ Φ ![2, 1, 1] = 0 := by
    intro Φ hΦ
    have h01 := fun c => hadj hΦ 0 (by decide) ![0, 0, c]
    have h12 := fun a => hadj hΦ 1 (by decide) ![a, 0, 0]
    have hs01 : ∀ a b c : Fin 3, setTwoQ ![0, 0, c] 0 ⟨(0 : Fin 3).val + 1, by decide⟩ a b = ![a, b, c] := fun a b c => by
      funext k; fin_cases k <;> simp [setTwoQ]
    have hs12 : ∀ a b c : Fin 3, setTwoQ ![a, 0, 0] 1 ⟨(1 : Fin 3).val + 1, by decide⟩ b c = ![a, b, c] := fun a b c => by
      funext k; fin_cases k <;> simp [setTwoQ]
    simp_rw [hs01] at h01; simp_rw [hs12] at h12
    exact ⟨(h01 1).2.2.2.1.trans (h12 2).2.2.1,
           (h01 2).2.2.2.1.symm.trans (h12 2).1,
           (h12 2).1, (h12 2).2.2.1⟩
  -- Step 2 (`L = 4`): Exact 3-parameter characterization of every `Ψ ∈ G_4`!
  -- Every `Ψ ∈ G_4` has `Ψ ![a, b, c, d]` uniquely determined by:
  --   `c0 := Ψ ![0, 0, 1, 2]`, `c1 := Ψ ![1, 0, 0, 0]`, `c2 := Ψ ![2, 0, 0, 1]`!
  have hG4_rules : ∀ (Ψ : QState 3 (Fin 4)), Ψ ∈ GroundSpace1DOpenQ h 4 →
      (Ψ ![2, 0, 0, 0] = 0 ∧ Ψ ![2, 1, 0, 0] = 0 ∧ Ψ ![1, 2, 0, 1] = 0 ∧
       Ψ ![0, 0, 1, 0] = Ψ ![1, 0, 0, 0] ∧ Ψ ![0, 1, 2, 0] = Ψ ![1, 0, 0, 0] ∧
       Ψ ![0, 1, 2, 1] = Ψ ![1, 0, 0, 0] ∧ Ψ ![1, 2, 1, 0] = Ψ ![1, 0, 0, 0] ∧
       Ψ ![0, 1, 0, 0] = Ψ ![1, 0, 0, 0]) ∧
      (∀ a b c d : Fin 3, Ψ ![a, b, c, d] = 0 ∨
        Ψ ![a, b, c, d] = Ψ ![0, 0, 1, 2] ∨
        Ψ ![a, b, c, d] = Ψ ![1, 0, 0, 0] ∨
        (d = 1 ∧ Ψ ![a, b, c, d] = Ψ ![2, 0, 0, 1])) := by
    intro Ψ hΨ
    -- Extract the 3 adjacent-pair rule families and the 2 length-3 slice families:
    have r01 : ∀ c d : Fin 3,
        Ψ ![0, 2, c, d] = 0 ∧ Ψ ![2, 2, c, d] = 0 ∧ Ψ ![1, 1, c, d] = 0 ∧
        Ψ ![2, 0, c, d] = Ψ ![2, 1, c, d] ∧ Ψ ![0, 0, c, d] = Ψ ![1, 0, c, d] + Ψ ![2, 0, c, d] := fun c d => by
      have h' := hadj hΨ 0 (by decide) ![0, 0, c, d]
      have hs : ∀ a b : Fin 3, setTwoQ ![0, 0, c, d] 0 ⟨(0 : Fin 4).val + 1, by decide⟩ a b = ![a, b, c, d] := fun a b => by
        funext k; fin_cases k <;> simp [setTwoQ]
      simpa only [hs] using h'
    have r12 : ∀ a d : Fin 3,
        Ψ ![a, 0, 2, d] = 0 ∧ Ψ ![a, 2, 2, d] = 0 ∧ Ψ ![a, 1, 1, d] = 0 ∧
        Ψ ![a, 2, 0, d] = Ψ ![a, 2, 1, d] ∧ Ψ ![a, 0, 0, d] = Ψ ![a, 1, 0, d] + Ψ ![a, 2, 0, d] := fun a d => by
      have h' := hadj hΨ 1 (by decide) ![a, 0, 0, d]
      have hs : ∀ b c : Fin 3, setTwoQ ![a, 0, 0, d] 1 ⟨(1 : Fin 4).val + 1, by decide⟩ b c = ![a, b, c, d] := fun b c => by
        funext k; fin_cases k <;> simp [setTwoQ]
      simpa only [hs] using h'
    have r23 : ∀ a b : Fin 3,
        Ψ ![a, b, 0, 2] = 0 ∧ Ψ ![a, b, 2, 2] = 0 ∧ Ψ ![a, b, 1, 1] = 0 ∧
        Ψ ![a, b, 2, 0] = Ψ ![a, b, 2, 1] ∧ Ψ ![a, b, 0, 0] = Ψ ![a, b, 1, 0] + Ψ ![a, b, 2, 0] := fun a b => by
      have h' := hadj hΨ 2 (by decide) ![a, b, 0, 0]
      have hs : ∀ c d : Fin 3, setTwoQ ![a, b, 0, 0] 2 ⟨(2 : Fin 4).val + 1, by decide⟩ c d = ![a, b, c, d] := fun c d => by
        funext k; fin_cases k <;> simp [setTwoQ]
      simpa only [hs] using h'
    have g3L : ∀ d : Fin 3, Ψ ![2, 0, 1, d] = 0 ∧ Ψ ![2, 1, 2, d] = 0 := fun d => by
      have hsn : (fun t : Fin 3 → Fin 3 => Ψ ![t 0, t 1, t 2, d]) ∈ GroundSpace1DOpenQ h 3 := by
        convert snoc_mem_groundSpace1DOpenQ hΨ d using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
      have h3 := hG3 _ hsn; exact ⟨h3.1, h3.2.1⟩
    have g3R : ∀ a : Fin 3, Ψ ![a, 2, 0, 1] = 0 ∧ Ψ ![a, 2, 1, 2] = 0 := fun a => by
      have hcn : (fun t : Fin 3 → Fin 3 => Ψ ![a, t 0, t 1, t 2]) ∈ GroundSpace1DOpenQ h 3 := by
        convert cons_mem_groundSpace1DOpenQ hΨ a using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
      have h3 := hG3 _ hcn; exact ⟨h3.1, h3.2.1⟩
    -- Core `L = 4` identities:
    have z2000 : Ψ ![2, 0, 0, 0] = 0 := by
      rw [(r23 2 0).2.2.2.2, (g3L 0).1, (r12 2 0).1, add_zero]
    have z2100 : Ψ ![2, 1, 0, 0] = 0 := (r01 0 0).2.2.2.1.symm.trans z2000
    have z1201 : Ψ ![1, 2, 0, 1] = 0 := (g3R 1).1
    have z1001 : Ψ ![1, 0, 0, 1] = 0 := by rw [(r12 1 1).2.2.2.2, (r01 0 1).2.2.1, z1201, add_zero]
    have e1200 : Ψ ![1, 2, 0, 0] = Ψ ![1, 0, 0, 0] := by
      have h1 := (r12 1 0).2.2.2.2; rw [(r01 0 0).2.2.1, zero_add] at h1; exact h1.symm
    have e1210 : Ψ ![1, 2, 1, 0] = Ψ ![1, 0, 0, 0] := (r12 1 0).2.2.2.1.symm.trans e1200
    have e1010 : Ψ ![1, 0, 1, 0] = Ψ ![1, 0, 0, 0] := by
      have h1 := (r23 1 0).2.2.2.2; rw [(r12 1 0).1, add_zero] at h1; exact h1.symm
    have e0000 : Ψ ![0, 0, 0, 0] = Ψ ![1, 0, 0, 0] := by rw [(r01 0 0).2.2.2.2, z2000, add_zero]
    have e0010 : Ψ ![0, 0, 1, 0] = Ψ ![1, 0, 0, 0] := by
      have h1 := (r23 0 0).2.2.2.2; rw [(r12 0 0).1, add_zero] at h1; exact h1.symm.trans e0000
    have e0100 : Ψ ![0, 1, 0, 0] = Ψ ![1, 0, 0, 0] := by
      have h1 := (r12 0 0).2.2.2.2; rw [(r01 0 0).1, add_zero] at h1; exact h1.symm.trans e0000
    have e0120 : Ψ ![0, 1, 2, 0] = Ψ ![1, 0, 0, 0] := by
      have h1 := (r23 0 1).2.2.2.2; rw [(r12 0 0).2.2.1, zero_add] at h1; exact h1.symm.trans e0100
    have e0121 : Ψ ![0, 1, 2, 1] = Ψ ![1, 0, 0, 0] := (r23 0 1).2.2.2.1.symm.trans e0120
    have e1012 : Ψ ![1, 0, 1, 2] = Ψ ![0, 0, 1, 2] := by
      have h1 := (r01 1 2).2.2.2.2; rw [(g3L 2).1, add_zero] at h1; exact h1.symm
    have e0001 : Ψ ![0, 0, 0, 1] = Ψ ![2, 0, 0, 1] := by rw [(r01 0 1).2.2.2.2, z1001, zero_add]
    have e0101 : Ψ ![0, 1, 0, 1] = Ψ ![2, 0, 0, 1] := by
      have h1 := (r12 0 1).2.2.2.2; rw [(r01 0 1).1, add_zero] at h1; exact h1.symm.trans e0001
    have e2101 : Ψ ![2, 1, 0, 1] = Ψ ![2, 0, 0, 1] := (r01 0 1).2.2.2.1.symm
    refine ⟨⟨z2000, z2100, z1201, e0010, e0120, e0121, e1210, e0100⟩, fun a b c d => ?_⟩
    fin_cases a <;> fin_cases b
    · fin_cases c <;> fin_cases d
      · exact Or.inr (Or.inr (Or.inl e0000))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, e0001⟩))
      · exact Or.inl (r23 0 0).1
      · exact Or.inr (Or.inr (Or.inl e0010))
      · exact Or.inl (r23 0 0).2.2.1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (r12 0 0).1
      · exact Or.inl (r12 0 1).1
      · exact Or.inl (r12 0 2).1
    · fin_cases c <;> fin_cases d
      · exact Or.inr (Or.inr (Or.inl e0100))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, e0101⟩))
      · exact Or.inl (r23 0 1).1
      · exact Or.inl (r12 0 0).2.2.1
      · exact Or.inl (r12 0 1).2.2.1
      · exact Or.inl (r12 0 2).2.2.1
      · exact Or.inr (Or.inr (Or.inl e0120))
      · exact Or.inr (Or.inr (Or.inl e0121))
      · exact Or.inl (r23 0 1).2.1
    · exact Or.inl (r01 c d).1
    · fin_cases c <;> fin_cases d
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl z1001
      · exact Or.inl (r23 1 0).1
      · exact Or.inr (Or.inr (Or.inl e1010))
      · exact Or.inl (r23 1 0).2.2.1
      · exact Or.inr (Or.inl e1012)
      · exact Or.inl (r12 1 0).1
      · exact Or.inl (r12 1 1).1
      · exact Or.inl (r12 1 2).1
    · exact Or.inl (r01 c d).2.2.1
    · fin_cases c <;> fin_cases d
      · exact Or.inr (Or.inr (Or.inl e1200))
      · exact Or.inl z1201
      · exact Or.inl (r23 1 2).1
      · exact Or.inr (Or.inr (Or.inl e1210))
      · exact Or.inl (r23 1 2).2.2.1
      · exact Or.inl (g3R 1).2
      · exact Or.inl (r12 1 0).2.1
      · exact Or.inl (r12 1 1).2.1
      · exact Or.inl (r12 1 2).2.1
    · fin_cases c <;> fin_cases d
      · exact Or.inl z2000
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inl (r23 2 0).1
      · exact Or.inl (g3L 0).1
      · exact Or.inl (g3L 1).1
      · exact Or.inl (g3L 2).1
      · exact Or.inl (r12 2 0).1
      · exact Or.inl (r12 2 1).1
      · exact Or.inl (r12 2 2).1
    · fin_cases c <;> fin_cases d
      · exact Or.inl z2100
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, e2101⟩))
      · exact Or.inl (r23 2 1).1
      · exact Or.inl (r12 2 0).2.2.1
      · exact Or.inl (r12 2 1).2.2.1
      · exact Or.inl (r12 2 2).2.2.1
      · exact Or.inl ((r01 2 0).2.2.2.1.symm.trans (r12 2 0).1)
      · exact Or.inl ((r01 2 1).2.2.2.1.symm.trans (r12 2 1).1)
      · exact Or.inl (r23 2 1).2.1
    · exact Or.inl (r01 c d).2.1
  -- Step 3 (`L = 5`): Every `Ψ ∈ G_5` vanishes whenever `s 4 ≠ 2 ∨ s 3 ≠ 1`!
  have hG5 : ∀ (Ψ : QState 3 (Fin 5)), Ψ ∈ GroundSpace1DOpenQ h 5 →
      ∀ s : Fin 5 → Fin 3, (s 4 ≠ 2 ∨ s 3 ≠ 1) → Ψ s = 0 := by
    intro Ψ hΨ s hs
    have hL : ∀ e : Fin 3, (fun t : Fin 4 → Fin 3 => Ψ ![t 0, t 1, t 2, t 3, e]) ∈ GroundSpace1DOpenQ h 4 := fun e => by
      convert snoc_mem_groundSpace1DOpenQ hΨ e using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
    have hR : ∀ a : Fin 3, (fun t : Fin 4 → Fin 3 => Ψ ![a, t 0, t 1, t 2, t 3]) ∈ GroundSpace1DOpenQ h 4 := fun a => by
      convert cons_mem_groundSpace1DOpenQ hΨ a using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
    have r34 : ∀ a b c : Fin 3,
        Ψ ![a, b, c, 0, 2] = 0 ∧ Ψ ![a, b, c, 2, 2] = 0 ∧ Ψ ![a, b, c, 1, 1] = 0 := fun a b c => by
      have h' := hadj hΨ 3 (by decide) ![a, b, c, 0, 0]
      have hs' : ∀ d e : Fin 3, setTwoQ ![a, b, c, 0, 0] 3 ⟨(3 : Fin 5).val + 1, by decide⟩ d e = ![a, b, c, d, e] := fun d e => by
        funext k; fin_cases k <;> simp [setTwoQ]
      exact ⟨by simpa only [hs'] using h'.1, by simpa only [hs'] using h'.2.1, by simpa only [hs'] using h'.2.2.1⟩
    have hc1_L0 : Ψ ![1, 0, 0, 0, 0] = 0 :=
      (hG4_rules _ (hL 0)).1.2.2.2.2.2.2.1.symm.trans (hG4_rules _ (hR 1)).1.2.1
    have hc1_R0 : Ψ ![0, 1, 0, 0, 0] = 0 :=
      (hG4_rules _ (hL 0)).1.2.2.2.2.2.2.2.trans hc1_L0
    have hc0_L0 : Ψ ![0, 0, 1, 2, 0] = 0 :=
      (hG4_rules _ (hR 0)).1.2.2.2.2.1.trans hc1_R0
    have hc2_L0 : Ψ ![2, 0, 0, 1, 0] = 0 :=
      (hG4_rules _ (hR 2)).1.2.2.2.1.trans (hG4_rules _ (hL 0)).1.2.1
    have hc0_L1 : Ψ ![0, 0, 1, 2, 1] = 0 :=
      (hG4_rules _ (hR 0)).1.2.2.2.2.2.1.trans hc1_R0
    have hc1_L1 : Ψ ![1, 0, 0, 0, 1] = 0 :=
      (hG4_rules _ (hL 1)).1.2.2.2.2.1.symm.trans (hG4_rules _ (hR 0)).1.2.2.1
    have hc2_L1 : Ψ ![2, 0, 0, 1, 1] = 0 := (r34 2 0 0).2.2
    have hc0_L2 : Ψ ![0, 0, 1, 2, 2] = 0 := (r34 0 0 1).2.1
    have hc1_L2 : Ψ ![1, 0, 0, 0, 2] = 0 := (r34 1 0 0).1
    have hs_eq : ![s 0, s 1, s 2, s 3, s 4] = s := by funext k; fin_cases k <;> rfl
    rw [← hs_eq]
    have hcase := (hG4_rules _ (hL (s 4))).2 (s 0) (s 1) (s 2) (s 3)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at hcase
    rcases hcase with h0 | heq0 | heq1 | ⟨h3, heq2⟩
    · exact h0
    · rw [heq0]; rcases (show s 4 = 0 ∨ s 4 = 1 ∨ s 4 = 2 by omega) with h4 | h4 | h4 <;> rw [h4]
      · exact hc0_L0
      · exact hc0_L1
      · exact hc0_L2
    · rw [heq1]; rcases (show s 4 = 0 ∨ s 4 = 1 ∨ s 4 = 2 by omega) with h4 | h4 | h4 <;> rw [h4]
      · exact hc1_L0
      · exact hc1_L1
      · exact hc1_L2
    · rw [heq2]
      have h4ne : s 4 ≠ 2 := hs.resolve_right (by rw [h3]; decide)
      rcases (show s 4 = 0 ∨ s 4 = 1 by omega) with h4 | h4 <;> rw [h4]
      · exact hc2_L0
      · exact hc2_L1
  -- Step 4 (`L = 6`): Contradiction!
  rintro ⟨Ω, hΩ_ne, hΩ_mem⟩
  apply hΩ_ne; ext s
  by_cases h4 : s 4 = 2
  · have hcn : (fun t : Fin 5 → Fin 3 => Ω ![s 0, t 0, t 1, t 2, t 3, t 4]) ∈ GroundSpace1DOpenQ h 5 := by
      convert cons_mem_groundSpace1DOpenQ hΩ_mem (s 0) using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
    have h0 := hG5 _ hcn ![s 1, s 2, s 3, s 4, s 5] (Or.inr (by simp [h4]))
    have hs_eq : ![s 0, s 1, s 2, s 3, s 4, s 5] = s := by funext k; fin_cases k <;> rfl
    simpa [hs_eq] using h0
  · have hsn : (fun t : Fin 5 → Fin 3 => Ω ![t 0, t 1, t 2, t 3, t 4, s 5]) ∈ GroundSpace1DOpenQ h 5 := by
      convert snoc_mem_groundSpace1DOpenQ hΩ_mem (s 5) using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
    have h0 := hG5 _ hsn ![s 0, s 1, s 2, s 3, s 4] (Or.inl (by simp [h4]))
    have hs_eq : ![s 0, s 1, s 2, s 3, s 4, s 5] = s := by funext k; fin_cases k <;> rfl
    simpa [hs_eq] using h0

/-- **`KS_NF2` Product-State Theorem (`K = span{E₀₁, E₁₂, E₀₂+E₁₁, M}`, `g₃ ≥ 4`)**:
    If `opKerQ h = span{E₀₁, E₁₂, E₀₂+E₁₁, M}` with `M ≠ 0`, `M(0,1) = M(1,2) = M(0,2) = 0`,
    and `4 ≤ finrank (GroundSpace1DOpenQ h 3)`, then `M` is a scalar multiple of `E₀₀`, `E₁₁`,
    or `E₂₂`, giving an unconditional product state and `∀ L, IsFF1DOpenQ h L`! -/
lemma ks_nf2_g3_ge_four_prodState (h : TwoQuditOp 3) (M : TwoQudit 3)
    (hM_ne : M ≠ 0) (hM01 : M (0, 1) = 0) (hM12 : M (1, 2) = 0) (hM02 : M (0, 2) = 0)
    (hK_eq : opKerQ h = Submodule.span ℂ
      ({ (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0),
         (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0),
         (fun p : Fin 3 × Fin 3 => (if p = (0, 2) then (1 : ℂ) else 0) + (if p = (1, 1) then 1 else 0)),
         M } : Set (TwoQudit 3)))
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let m00 := M (0, 0); let m10 := M (1, 0); let m11 := M (1, 1)
  let m20 := M (2, 0); let m21 := M (2, 1); let m22 := M (2, 2)
  have hM_nz : m00 ≠ 0 ∨ m10 ≠ 0 ∨ m11 ≠ 0 ∨ m20 ≠ 0 ∨ m21 ≠ 0 ∨ m22 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h00, h10, h11, h20, h21, h22⟩
    apply hM_ne; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> assumption
  -- Every `X ∈ opKerQ h` decomposes uniquely as `X = a E01 + b E12 + d (E02+E11) + e M`!
  have hdecomp : ∀ X ∈ opKerQ h, ∃ e : ℂ,
      X (0, 0) = e * m00 ∧ X (1, 0) = e * m10 ∧ X (2, 0) = e * m20 ∧
      X (2, 1) = e * m21 ∧ X (2, 2) = e * m22 ∧ X (1, 1) - X (0, 2) = e * m11 := by
    intro X hX; rw [hK_eq] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, by simp, by simp, by simp, by simp, by simp⟩
      · exact ⟨0, by simp, by simp, by simp, by simp, by simp, by simp⟩
      · exact ⟨0, by simp, by simp, by simp, by simp, by simp, by norm_num⟩
      · exact ⟨1, by simp [m00], by simp [m10], by simp [m20], by simp [m21], by simp [m22],
          by simp [m11, hM02]⟩
    · exact ⟨0, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · rintro _ _ _ _ ⟨e₁, h1⟩ ⟨e₂, h2⟩
      refine ⟨e₁ + e₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Pi.add_apply]; linear_combination h1.1 + h2.1
      · simp only [Pi.add_apply]; linear_combination h1.2.1 + h2.2.1
      · simp only [Pi.add_apply]; linear_combination h1.2.2.1 + h2.2.2.1
      · simp only [Pi.add_apply]; linear_combination h1.2.2.2.1 + h2.2.2.2.1
      · simp only [Pi.add_apply]; linear_combination h1.2.2.2.2.1 + h2.2.2.2.2.1
      · simp only [Pi.add_apply]; linear_combination h1.2.2.2.2.2 + h2.2.2.2.2.2
    · rintro α _ _ ⟨e, h1⟩
      refine ⟨α * e, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1.2.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.2.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.2.2.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.2.2.2
  -- Extract a linear functional `coeffM : TwoQudit 3 →ₗ ℂ` with `coeffM M = 1` on `opKerQ h`!
  -- Simply pick one nonzero entry among `{m00, m10, m11, m20, m21, m22}`!
  have hex_cM : ∃ cM : TwoQudit 3 →ₗ[ℂ] ℂ, ∀ X ∈ opKerQ h,
      X (0, 0) = cM X * m00 ∧ X (1, 0) = cM X * m10 ∧ X (2, 0) = cM X * m20 ∧
      X (2, 1) = cM X * m21 ∧ X (2, 2) = cM X * m22 ∧ X (1, 1) - X (0, 2) = cM X * m11 := by
    rcases hM_nz with h0 | h0 | h0 | h0 | h0 | h0
    · refine ⟨{ toFun := fun X => m00⁻¹ * X (0, 0),
                map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hdecomp X hX
      have he : m00⁻¹ * X (0, 0) = e := by rw [h1]; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, he]; exact ⟨h1, h2, h3, h4, h5, h6⟩
    · refine ⟨{ toFun := fun X => m10⁻¹ * X (1, 0),
                map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hdecomp X hX
      have he : m10⁻¹ * X (1, 0) = e := by rw [h2]; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, he]; exact ⟨h1, h2, h3, h4, h5, h6⟩
    · refine ⟨{ toFun := fun X => m11⁻¹ * (X (1, 1) - X (0, 2)),
                map_add' := fun _ _ => by simp; ring, map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hdecomp X hX
      have he : m11⁻¹ * (X (1, 1) - X (0, 2)) = e := by rw [h6]; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, he]; exact ⟨h1, h2, h3, h4, h5, h6⟩
    · refine ⟨{ toFun := fun X => m20⁻¹ * X (2, 0),
                map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hdecomp X hX
      have he : m20⁻¹ * X (2, 0) = e := by rw [h3]; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, he]; exact ⟨h1, h2, h3, h4, h5, h6⟩
    · refine ⟨{ toFun := fun X => m21⁻¹ * X (2, 1),
                map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hdecomp X hX
      have he : m21⁻¹ * X (2, 1) = e := by rw [h4]; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, he]; exact ⟨h1, h2, h3, h4, h5, h6⟩
    · refine ⟨{ toFun := fun X => m22⁻¹ * X (2, 2),
                map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hdecomp X hX
      have he : m22⁻¹ * X (2, 2) = e := by rw [h5]; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, he]; exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨cM, hcM⟩ := hex_cM
  -- For any `Φ ∈ G_3`, extract the 7 linear coordinates `(a2, e0, e1, e2, lam0, lam1, lam2)` and the 10 equations!
  let sliceL (Φ : GroundSpace1DOpenQ h 3) (c : Fin 3) : TwoQudit 3 := fun p => Φ.val ![p.1, p.2, c]
  let sliceR (Φ : GroundSpace1DOpenQ h 3) (a : Fin 3) : TwoQudit 3 := fun p => Φ.val ![a, p.1, p.2]
  have hSL_mem : ∀ Φ c, sliceL Φ c ∈ opKerQ h := fun Φ c =>
    sliceSpanL3_le_opKerQ h (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩)
  have hSR_mem : ∀ Φ a, sliceR Φ a ∈ opKerQ h := fun Φ a =>
    sliceSpanR3_le_opKerQ h (Submodule.subset_span ⟨Φ.val, Φ.2, a, rfl⟩)
  have hSL_add : ∀ Φ₁ Φ₂ c, sliceL (Φ₁ + Φ₂) c = sliceL Φ₁ c + sliceL Φ₂ c := fun _ _ _ => rfl
  have hSR_add : ∀ Φ₁ Φ₂ a, sliceR (Φ₁ + Φ₂) a = sliceR Φ₁ a + sliceR Φ₂ a := fun _ _ _ => rfl
  have hSL_smul : ∀ (α : ℂ) Φ c, sliceL (α • Φ) c = α • sliceL Φ c := fun _ _ _ => rfl
  have hSR_smul : ∀ (α : ℂ) Φ a, sliceR (α • Φ) a = α • sliceR Φ a := fun _ _ _ => rfl
  let ev7 : GroundSpace1DOpenQ h 3 →ₗ[ℂ] (Fin 7 → ℂ) :=
    { toFun := fun Φ => ![Φ.val ![0, 1, 2],
        cM (sliceL Φ 0), cM (sliceL Φ 1), cM (sliceL Φ 2),
        cM (sliceR Φ 0), cM (sliceR Φ 1), cM (sliceR Φ 2)]
      map_add' := fun Φ₁ Φ₂ => by
        ext i; fin_cases i
        · rfl
        · exact (congr_arg cM (hSL_add Φ₁ Φ₂ 0)).trans (map_add cM _ _)
        · exact (congr_arg cM (hSL_add Φ₁ Φ₂ 1)).trans (map_add cM _ _)
        · exact (congr_arg cM (hSL_add Φ₁ Φ₂ 2)).trans (map_add cM _ _)
        · exact (congr_arg cM (hSR_add Φ₁ Φ₂ 0)).trans (map_add cM _ _)
        · exact (congr_arg cM (hSR_add Φ₁ Φ₂ 1)).trans (map_add cM _ _)
        · exact (congr_arg cM (hSR_add Φ₁ Φ₂ 2)).trans (map_add cM _ _)
      map_smul' := fun α Φ => by
        ext i; fin_cases i
        · simp
        · exact (congr_arg cM (hSL_smul α Φ 0)).trans (map_smul cM _ _)
        · exact (congr_arg cM (hSL_smul α Φ 1)).trans (map_smul cM _ _)
        · exact (congr_arg cM (hSL_smul α Φ 2)).trans (map_smul cM _ _)
        · exact (congr_arg cM (hSR_smul α Φ 0)).trans (map_smul cM _ _)
        · exact (congr_arg cM (hSR_smul α Φ 1)).trans (map_smul cM _ _)
        · exact (congr_arg cM (hSR_smul α Φ 2)).trans (map_smul cM _ _) }
  -- Every `Φ ∈ G_3` has all 27 entries determined by `ev7 Φ`, AND `(e0,e1,e2,lam0,lam1,lam2)` satisfy the 10 M10 equations!
  have hM10_eqs : ∀ Φ : GroundSpace1DOpenQ h 3,
      let e0 := cM (sliceL Φ 0); let e1 := cM (sliceL Φ 1); let e2 := cM (sliceL Φ 2)
      let l0 := cM (sliceR Φ 0); let l1 := cM (sliceR Φ 1); let l2 := cM (sliceR Φ 2)
      (m00 * e0 - m00 * l0 = 0) ∧
      (m10 * e0 - m00 * l1 = 0) ∧
      (m11 * e0 + m20 * l0 - m10 * l1 = 0) ∧
      (m11 * e1 - m10 * e2 + m21 * l0 - m11 * l1 = 0) ∧
      (m20 * e0 - m00 * l2 = 0) ∧
      (m21 * e0 - m10 * l2 = 0) ∧
      (m22 * e0 - m20 * l2 = 0) ∧
      (m22 * e1 - m21 * l2 = 0) ∧
      (m22 * e2 - m22 * l2 = 0) ∧
      (m21 * e1 - m20 * e2 - m11 * l2 = 0) := by
    intro Φ
    have hL := fun c => hcM (sliceL Φ c) (hSL_mem Φ c)
    have hR := fun a => hcM (sliceR Φ a) (hSR_mem Φ a)
    dsimp only [sliceL, sliceR] at hL hR
    -- Extract the 10 equations directly from `hL` and `hR`!
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (hL 0).1.symm + (hR 0).1
    · linear_combination (hL 0).2.1.symm + (hR 1).1
    · linear_combination -(hL 0).2.2.2.2.2 - (hR 0).2.2.1 + (hR 1).2.1
    · linear_combination -(hL 1).2.2.2.2.2 + (hL 2).2.1 - (hR 0).2.2.2.1 + (hR 1).2.2.2.2.2
    · linear_combination (hL 0).2.2.1.symm + (hR 2).1
    · linear_combination (hL 0).2.2.2.1.symm + (hR 2).2.1
    · linear_combination (hL 0).2.2.2.2.1.symm + (hR 2).2.2.1
    · linear_combination (hL 1).2.2.2.2.1.symm + (hR 2).2.2.2.1
    · linear_combination (hL 2).2.2.2.2.1.symm + (hR 2).2.2.2.2.1
    · linear_combination (hL 1).2.2.2.1.symm - (hL 2).2.2.1.symm + (hR 2).2.2.2.2.2
  -- Show `ev7` is INJECTIVE (if `ev7 Φ = 0`, then `Φ = 0`)!
  have hev7_inj : Function.Injective ev7 := by
    rw [injective_iff_map_eq_zero]; intro Φ hΦ
    have ha2 : Φ.val ![0, 1, 2] = 0 := congr_fun hΦ 0
    have he0 : cM (sliceL Φ 0) = 0 := congr_fun hΦ 1
    have he1 : cM (sliceL Φ 1) = 0 := congr_fun hΦ 2
    have he2 : cM (sliceL Φ 2) = 0 := congr_fun hΦ 3
    have hl0 : cM (sliceR Φ 0) = 0 := congr_fun hΦ 4
    have hl1 : cM (sliceR Φ 1) = 0 := congr_fun hΦ 5
    have hl2 : cM (sliceR Φ 2) = 0 := congr_fun hΦ 6
    have hL := fun c => hcM (sliceL Φ c) (hSL_mem Φ c)
    have hR := fun a => hcM (sliceR Φ a) (hSR_mem Φ a)
    dsimp only [sliceL, sliceR] at hL hR he0 he1 he2 hl0 hl1 hl2
    have h0L := hL 0; have h1L := hL 1; have h2L := hL 2
    have h0R := hR 0; have h1R := hR 1; have h2R := hR 2
    simp only [he0, he1, he2, hl0, hl1, hl2, zero_mul] at h0L h1L h2L h0R h1R h2R
    apply Subtype.ext; ext s
    have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
    rw [← hs]; change Φ.val ![s 0, s 1, s 2] = 0
    rcases (show s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 by omega) with h0 | h0 | h0 <;>
    rcases (show s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 by omega) with h1 | h1 | h1 <;>
    rcases (show s 2 = 0 ∨ s 2 = 1 ∨ s 2 = 2 by omega) with h2 | h2 | h2 <;>
    rw [h0, h1, h2]
    · exact h0L.1
    · exact h1L.1
    · exact h2L.1
    · exact h0R.2.1
    · linear_combination h0R.2.2.2.2.2 + h2L.1
    · exact ha2
    · exact h0R.2.2.1
    · exact h0R.2.2.2.1
    · exact h0R.2.2.2.2.1
    · exact h0L.2.1
    · exact h1L.2.1
    · exact h2L.2.1
    · exact h1R.2.1
    · linear_combination h1L.2.2.2.2.2 + h0R.2.2.2.1
    · linear_combination h2L.2.2.2.2.2 + h0R.2.2.2.2.1
    · exact h1R.2.2.1
    · exact h1R.2.2.2.1
    · exact h1R.2.2.2.2.1
    · exact h0L.2.2.1
    · exact h1L.2.2.1
    · exact h2L.2.2.1
    · exact h0L.2.2.2.1
    · exact h1L.2.2.2.1
    · exact h2L.2.2.2.1
    · exact h0L.2.2.2.2.1
    · exact h1L.2.2.2.2.1
    · exact h2L.2.2.2.2.1
  -- Helper: if a projection `π : (Fin 7 → ℂ) →ₗ (Fin 3 → ℂ)` is injective on `range ev7`, contradiction (`4 ≤ 3`)!
  have hno_inj3 : ∀ π : (Fin 7 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ),
      (∀ Φ : GroundSpace1DOpenQ h 3, π (ev7 Φ) = 0 → ev7 Φ = 0) → False := by
    intro π hπ
    have hinj : Function.Injective (π.comp ev7) := by
      rw [injective_iff_map_eq_zero]; intro Φ h0; exact hev7_inj ((hπ Φ h0).trans (map_zero ev7).symm)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle; omega
  have hev7_eq_zero : ∀ Φ : GroundSpace1DOpenQ h 3,
      Φ.val ![0, 1, 2] = 0 →
      cM (sliceL Φ 0) = 0 → cM (sliceL Φ 1) = 0 → cM (sliceL Φ 2) = 0 →
      cM (sliceR Φ 0) = 0 → cM (sliceR Φ 1) = 0 → cM (sliceR Φ 2) = 0 →
      ev7 Φ = 0 := by
    intro Φ hv0 he0 he1 he2 hl0 hl1 hl2
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv0
    · exact he0
    · exact he1
    · exact he2
    · exact hl0
    · exact hl1
    · exact hl2
  let proj3 (i j k : Fin 7) : (Fin 7 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun v => ![v i, v j, v k]
      map_add' := fun _ _ => by ext t; fin_cases t <;> simp
      map_smul' := fun _ _ => by ext t; fin_cases t <;> simp }
  let proj2 (i j : Fin 7) : (Fin 7 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun v => ![v i, v j, 0]
      map_add' := fun _ _ => by ext t; fin_cases t <;> simp
      map_smul' := fun _ _ => by ext t; fin_cases t <;> simp }
  -- Helper for building an instant product state `e_i ⊗ e_i ∈ opKerQ h`!
  have hprod_diag : ∀ k : Fin 3, (∀ a b : Fin 3, (a, b) ≠ (k, k) → M (a, b) = 0) → M (k, k) ≠ 0 →
      ∀ L : ℕ, IsFF1DOpenQ h L := by
    intro k hzero hk_ne
    have hM_mem : M ∈ opKerQ h := by rw [hK_eq]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
    have hkk : tensorVecQ (Pi.single k (1 : ℂ)) (Pi.single k 1) ∈ opKerQ h := by
      have heq : tensorVecQ (Pi.single k (1 : ℂ)) (Pi.single k 1) = (M (k, k))⁻¹ • M := by
        ext ⟨a, b⟩; by_cases h1 : (a, b) = (k, k)
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [tensorVecQ, inv_mul_cancel₀ hk_ne]
        · rw [Pi.smul_apply, smul_eq_mul, hzero a b h1, mul_zero]
          simp only [tensorVecQ, Pi.single_apply]
          by_cases ha : a = k
          · have hb : b ≠ k := fun hb => h1 (Prod.ext ha hb); simp [hb]
          · simp [ha]
      rw [heq]; exact (opKerQ h).smul_mem _ hM_mem
    exact (prodStateQ_ff_all_geometries h ⟨Pi.single k 1, fun h0 => by have := congr_fun h0 k; simp at this, hkk⟩).1
  -- Now run the 4-case pivot proof on `m22, m21, m20, m10, m00, m11`!
  by_cases hm22 : m22 ≠ 0
  · -- Case 1: `m22 ≠ 0` → `m00 = m10 = m11 = m20 = m21 = 0` → `M = m22 E₂₂`!
    have hm00 : m00 = 0 := by
      by_contra hne
      refine hno_inj3 (proj3 0 5 6) fun Φ h0 => ?_
      have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
      have hl1 : cM (sliceR Φ 1) = 0 := congr_fun h0 1
      have hl2 : cM (sliceR Φ 2) = 0 := congr_fun h0 2
      have hq := hM10_eqs Φ; dsimp only at hq
      have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.2.2.2.2.2.1 + m20 * hl2)).resolve_left hm22
      have he1 : cM (sliceL Φ 1) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 1) = 0 by linear_combination hq.2.2.2.2.2.2.2.1 + m21 * hl2)).resolve_left hm22
      have he2 : cM (sliceL Φ 2) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 2) = 0 by linear_combination hq.2.2.2.2.2.2.2.2.1 + m22 * hl2)).resolve_left hm22
      have hl0 : cM (sliceR Φ 0) = 0 := (mul_eq_zero.mp (show m00 * cM (sliceR Φ 0) = 0 by linear_combination -hq.1 + m00 * he0)).resolve_left hne
      exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
    have hm20 : m20 = 0 := by
      by_contra hne
      refine hno_inj3 (proj3 0 5 6) fun Φ h0 => ?_
      have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
      have hl1 : cM (sliceR Φ 1) = 0 := congr_fun h0 1
      have hl2 : cM (sliceR Φ 2) = 0 := congr_fun h0 2
      have hq := hM10_eqs Φ; dsimp only at hq
      have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.2.2.2.2.2.1 + m20 * hl2)).resolve_left hm22
      have he1 : cM (sliceL Φ 1) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 1) = 0 by linear_combination hq.2.2.2.2.2.2.2.1 + m21 * hl2)).resolve_left hm22
      have he2 : cM (sliceL Φ 2) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 2) = 0 by linear_combination hq.2.2.2.2.2.2.2.2.1 + m22 * hl2)).resolve_left hm22
      have hl0 : cM (sliceR Φ 0) = 0 := (mul_eq_zero.mp (show m20 * cM (sliceR Φ 0) = 0 by linear_combination hq.2.2.1 - m11 * he0 + m10 * hl1)).resolve_left hne
      exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
    have hm10 : m10 = 0 := by
      by_contra hne
      refine hno_inj3 (proj3 0 4 6) fun Φ h0 => ?_
      have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
      have hl0 : cM (sliceR Φ 0) = 0 := congr_fun h0 1
      have hl2 : cM (sliceR Φ 2) = 0 := congr_fun h0 2
      have hq := hM10_eqs Φ; dsimp only at hq
      have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.2.2.2.2.2.1 + m20 * hl2)).resolve_left hm22
      have he1 : cM (sliceL Φ 1) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 1) = 0 by linear_combination hq.2.2.2.2.2.2.2.1 + m21 * hl2)).resolve_left hm22
      have he2 : cM (sliceL Φ 2) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 2) = 0 by linear_combination hq.2.2.2.2.2.2.2.2.1 + m22 * hl2)).resolve_left hm22
      have hl1 : cM (sliceR Φ 1) = 0 := (mul_eq_zero.mp (show m10 * cM (sliceR Φ 1) = 0 by linear_combination -hq.2.2.1 + m11 * he0 + m20 * hl0)).resolve_left hne
      exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
    have hm21 : m21 = 0 := by
      by_contra hne
      refine hno_inj3 (proj3 0 5 6) fun Φ h0 => ?_
      have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
      have hl1 : cM (sliceR Φ 1) = 0 := congr_fun h0 1
      have hl2 : cM (sliceR Φ 2) = 0 := congr_fun h0 2
      have hq := hM10_eqs Φ; dsimp only at hq
      have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.2.2.2.2.2.1 + m20 * hl2)).resolve_left hm22
      have he1 : cM (sliceL Φ 1) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 1) = 0 by linear_combination hq.2.2.2.2.2.2.2.1 + m21 * hl2)).resolve_left hm22
      have he2 : cM (sliceL Φ 2) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 2) = 0 by linear_combination hq.2.2.2.2.2.2.2.2.1 + m22 * hl2)).resolve_left hm22
      have hl0 : cM (sliceR Φ 0) = 0 := (mul_eq_zero.mp (show m21 * cM (sliceR Φ 0) = 0 by linear_combination hq.2.2.2.1 - m11 * he1 + m10 * he2 + m11 * hl1)).resolve_left hne
      exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
    have hm11 : m11 = 0 := by
      by_contra hne
      refine hno_inj3 (proj3 0 4 6) fun Φ h0 => ?_
      have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
      have hl0 : cM (sliceR Φ 0) = 0 := congr_fun h0 1
      have hl2 : cM (sliceR Φ 2) = 0 := congr_fun h0 2
      have hq := hM10_eqs Φ; dsimp only at hq
      have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.2.2.2.2.2.1 + m20 * hl2)).resolve_left hm22
      have he1 : cM (sliceL Φ 1) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 1) = 0 by linear_combination hq.2.2.2.2.2.2.2.1 + m21 * hl2)).resolve_left hm22
      have he2 : cM (sliceL Φ 2) = 0 := (mul_eq_zero.mp (show m22 * cM (sliceL Φ 2) = 0 by linear_combination hq.2.2.2.2.2.2.2.2.1 + m22 * hl2)).resolve_left hm22
      have hl1 : cM (sliceR Φ 1) = 0 := (mul_eq_zero.mp (show m11 * cM (sliceR Φ 1) = 0 by linear_combination -hq.2.2.2.1 + m11 * he1 - m10 * he2 + m21 * hl0)).resolve_left hne
      exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
    exact hprod_diag 2 (fun a b hab => by
      fin_cases a <;> fin_cases b
      · exact hm00
      · exact hM01
      · exact hM02
      · exact hm10
      · exact hm11
      · exact hM12
      · exact hm20
      · exact hm21
      · exact absurd rfl hab) hm22
  · push Not at hm22
    by_cases hm21 : m21 ≠ 0
    · -- Case 2 (`m22 = 0, m21 ≠ 0`): project onto `(a2, e2, l1)` → injective (`4 ≤ 3`)!
      exfalso
      refine hno_inj3 (proj3 0 3 5) fun Φ h0 => ?_
      have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
      have he2 : cM (sliceL Φ 2) = 0 := congr_fun h0 1
      have hl1 : cM (sliceR Φ 1) = 0 := congr_fun h0 2
      have hq := hM10_eqs Φ; dsimp only at hq
      have hl2 : cM (sliceR Φ 2) = 0 := (mul_eq_zero.mp (show m21 * cM (sliceR Φ 2) = 0 by linear_combination -hq.2.2.2.2.2.2.2.1 + cM (sliceL Φ 1) * hm22)).resolve_left hm21
      have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m21 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.2.2.2.2.1 + m10 * hl2)).resolve_left hm21
      have he1 : cM (sliceL Φ 1) = 0 := (mul_eq_zero.mp (show m21 * cM (sliceL Φ 1) = 0 by linear_combination hq.2.2.2.2.2.2.2.2.2 + m20 * he2 + m11 * hl2)).resolve_left hm21
      have hl0 : cM (sliceR Φ 0) = 0 := (mul_eq_zero.mp (show m21 * cM (sliceR Φ 0) = 0 by linear_combination hq.2.2.2.1 - m11 * he1 + m10 * he2 + m11 * hl1)).resolve_left hm21
      exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
    · push Not at hm21
      by_cases hm20 : m20 ≠ 0
      · -- Case 3 (`m22 = m21 = 0, m20 ≠ 0`): project onto `(a2, e1, l1)` → injective (`4 ≤ 3`)!
        exfalso
        refine hno_inj3 (proj3 0 2 5) fun Φ h0 => ?_
        have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
        have he1 : cM (sliceL Φ 1) = 0 := congr_fun h0 1
        have hl1 : cM (sliceR Φ 1) = 0 := congr_fun h0 2
        have hq := hM10_eqs Φ; dsimp only at hq
        have hl2 : cM (sliceR Φ 2) = 0 := (mul_eq_zero.mp (show m20 * cM (sliceR Φ 2) = 0 by linear_combination -hq.2.2.2.2.2.2.1 + cM (sliceL Φ 0) * hm22)).resolve_left hm20
        have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m20 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.2.2.2.1 + m00 * hl2)).resolve_left hm20
        have he2 : cM (sliceL Φ 2) = 0 := (mul_eq_zero.mp (show m20 * cM (sliceL Φ 2) = 0 by linear_combination -hq.2.2.2.2.2.2.2.2.2 + cM (sliceL Φ 1) * hm21 - m11 * hl2)).resolve_left hm20
        have hl0 : cM (sliceR Φ 0) = 0 := (mul_eq_zero.mp (show m20 * cM (sliceR Φ 0) = 0 by linear_combination hq.2.2.1 - m11 * he0 + m10 * hl1)).resolve_left hm20
        exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
      · push Not at hm20
        -- Case 4 (`m22 = m21 = m20 = 0`): `(m00, m10, m11) ≠ 0`, so `l2 = 0` ALWAYS!
        have hl2_all : ∀ Φ : GroundSpace1DOpenQ h 3, cM (sliceR Φ 2) = 0 := fun Φ => by
          have hq := hM10_eqs Φ; dsimp only at hq
          rcases hM_nz with h0 | h0 | h0 | h0 | h0 | h0
          · exact (mul_eq_zero.mp (show m00 * cM (sliceR Φ 2) = 0 by linear_combination -hq.2.2.2.2.1 + cM (sliceL Φ 0) * hm20)).resolve_left h0
          · exact (mul_eq_zero.mp (show m10 * cM (sliceR Φ 2) = 0 by linear_combination -hq.2.2.2.2.2.1 + cM (sliceL Φ 0) * hm21)).resolve_left h0
          · exact (mul_eq_zero.mp (show m11 * cM (sliceR Φ 2) = 0 by linear_combination -hq.2.2.2.2.2.2.2.2.2 + cM (sliceL Φ 1) * hm21 - cM (sliceL Φ 2) * hm20)).resolve_left h0
          · exact absurd hm20 h0
          · exact absurd hm21 h0
          · exact absurd hm22 h0
        by_cases hm10 : m10 ≠ 0
        · exfalso
          by_cases hm00 : m00 ≠ 0
          · -- Project onto `(a2, e1, l1)`: `l2=0`, `e0=(m00/m10)l1=0`, `l0=e0=0`, `e2=(m11/m10)(e1-l1)=0`!
            refine hno_inj3 (proj3 0 2 5) fun Φ h0 => ?_
            have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
            have he1 : cM (sliceL Φ 1) = 0 := congr_fun h0 1
            have hl1 : cM (sliceR Φ 1) = 0 := congr_fun h0 2
            have hl2 := hl2_all Φ
            have hq := hM10_eqs Φ; dsimp only at hq
            have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m10 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.1 + m00 * hl1)).resolve_left hm10
            have hl0 : cM (sliceR Φ 0) = 0 := (mul_eq_zero.mp (show m00 * cM (sliceR Φ 0) = 0 by linear_combination -hq.1 + m00 * he0)).resolve_left hm00
            have he2 : cM (sliceL Φ 2) = 0 := (mul_eq_zero.mp (show m10 * cM (sliceL Φ 2) = 0 by linear_combination -hq.2.2.2.1 + m11 * he1 + cM (sliceR Φ 0) * hm21 - m11 * hl1)).resolve_left hm10
            exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
          · push Not at hm00
            -- `m00 = 0, m10 ≠ 0`: project onto `(a2, e1, l0)` → `l2=0`, `e0=0`, `l1=0`, `e2=0`!
            refine hno_inj3 (proj3 0 2 4) fun Φ h0 => ?_
            have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
            have he1 : cM (sliceL Φ 1) = 0 := congr_fun h0 1
            have hl0 : cM (sliceR Φ 0) = 0 := congr_fun h0 2
            have hl2 := hl2_all Φ
            have hq := hM10_eqs Φ; dsimp only at hq
            have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m10 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.1 + cM (sliceR Φ 1) * hm00)).resolve_left hm10
            have hl1 : cM (sliceR Φ 1) = 0 := (mul_eq_zero.mp (show m10 * cM (sliceR Φ 1) = 0 by linear_combination -hq.2.2.1 + m11 * he0 + cM (sliceR Φ 0) * hm20)).resolve_left hm10
            have he2 : cM (sliceL Φ 2) = 0 := (mul_eq_zero.mp (show m10 * cM (sliceL Φ 2) = 0 by linear_combination -hq.2.2.2.1 + m11 * he1 + cM (sliceR Φ 0) * hm21 - m11 * hl1)).resolve_left hm10
            exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
        · push Not at hm10
          by_cases hm00 : m00 ≠ 0
          · by_cases hm11 : m11 ≠ 0
            · -- Both `m00 ≠ 0, m11 ≠ 0` (and `m10=m20=m21=m22=0`): project onto `(a2, e2, 0)` → `e0=l0=l1=e1=l2=0`!
              exfalso
              refine hno_inj3 (proj2 0 3) fun Φ h0 => ?_
              have hv0 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 0
              have he2 : cM (sliceL Φ 2) = 0 := congr_fun h0 1
              have hl2 := hl2_all Φ
              have hq := hM10_eqs Φ; dsimp only at hq
              have hl1 : cM (sliceR Φ 1) = 0 := (mul_eq_zero.mp (show m00 * cM (sliceR Φ 1) = 0 by linear_combination -hq.2.1 + cM (sliceL Φ 0) * hm10)).resolve_left hm00
              have he0 : cM (sliceL Φ 0) = 0 := (mul_eq_zero.mp (show m11 * cM (sliceL Φ 0) = 0 by linear_combination hq.2.2.1 - cM (sliceR Φ 0) * hm20 + cM (sliceR Φ 1) * hm10)).resolve_left hm11
              have hl0 : cM (sliceR Φ 0) = 0 := (mul_eq_zero.mp (show m00 * cM (sliceR Φ 0) = 0 by linear_combination -hq.1 + m00 * he0)).resolve_left hm00
              have he1 : cM (sliceL Φ 1) = 0 := (mul_eq_zero.mp (show m11 * cM (sliceL Φ 1) = 0 by linear_combination hq.2.2.2.1 + cM (sliceL Φ 2) * hm10 - cM (sliceR Φ 0) * hm21 + m11 * hl1)).resolve_left hm11
              exact hev7_eq_zero Φ hv0 he0 he1 he2 hl0 hl1 hl2
            · push Not at hm11
              exact hprod_diag 0 (fun a b hab => by
                fin_cases a <;> fin_cases b
                · exact absurd rfl hab
                · exact hM01
                · exact hM02
                · exact hm10
                · exact hm11
                · exact hM12
                · exact hm20
                · exact hm21
                · exact hm22) hm00
          · push Not at hm00
            have hm11 : m11 ≠ 0 := by
              rcases hM_nz with h0 | h0 | h0 | h0 | h0 | h0
              · exact absurd hm00 h0
              · exact absurd hm10 h0
              · exact h0
              · exact absurd hm20 h0
              · exact absurd hm21 h0
              · exact absurd hm22 h0
            exact hprod_diag 1 (fun a b hab => by
              fin_cases a <;> fin_cases b
              · exact hm00
              · exact hM01
              · exact hM02
              · exact hm10
              · exact absurd rfl hab
              · exact hM12
              · exact hm20
              · exact hm21
              · exact hm22) hm11


/-! #### Part 4B (continued): `BothSing3`, `x2_tensor_e0_ff`, `rank1_cramer_classify`, `subspace_S_Y2_dim3_ff`, and `qutrit_dimK_four_g3_ge_four_both_sing_ff` -/

def BothSing3 (h : TwoQuditOp 3) : Prop :=
  (∀ z : Qudit 3, ∃ Φ ∈ GroundSpace1DOpenQ h 3, Φ ≠ 0 ∧
    (fun p : Fin 3 × Fin 3 => ∑ a : Fin 3, z a * Φ ![a, p.1, p.2]) = 0) ∧
  (∀ z : Qudit 3, ∃ Φ ∈ GroundSpace1DOpenQ h 3, Φ ≠ 0 ∧
    (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ ![p.1, p.2, c]) = 0)

lemma bothSing3_of_finrank_ge_five (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hge5 : 5 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    BothSing3 h := by
  constructor
  · intro z
    let cF : GroundSpace1DOpenQ h 3 →ₗ[ℂ] opKerQ h :=
      { toFun := fun Φ => ⟨fun p => ∑ a : Fin 3, z a * Φ.val ![a, p.1, p.2], by
          have heq : (fun p : Fin 3 × Fin 3 => ∑ a : Fin 3, z a * Φ.val ![a, p.1, p.2]) =
              ∑ a : Fin 3, z a • (fun p : Fin 3 × Fin 3 => Φ.val ![a, p.1, p.2]) := by
            ext p; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [heq]
          exact Submodule.sum_mem _ fun a _ => (opKerQ h).smul_mem _
            (sliceSpanR3_le_opKerQ h (Submodule.subset_span ⟨Φ.val, Φ.2, a, rfl⟩))⟩
        map_add' := fun _ _ => Subtype.ext (by ext p; simp [mul_add, Finset.sum_add_distrib])
        map_smul' := fun α _ => Subtype.ext (by ext p; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring) }
    have hnot_inj : ¬ Function.Injective cF := fun hinj => by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨Φ, hΦ0, hΦne⟩
    exact ⟨Φ.val, Φ.2, fun h0 => hΦne (Subtype.ext h0), congr_arg Subtype.val hΦ0⟩
  · intro z
    let cL : GroundSpace1DOpenQ h 3 →ₗ[ℂ] opKerQ h :=
      { toFun := fun Φ => ⟨fun p => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c], by
          have heq : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c]) =
              ∑ c : Fin 3, z c • (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) := by
            ext p; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [heq]
          exact Submodule.sum_mem _ fun c _ => (opKerQ h).smul_mem _
            (sliceSpanL3_le_opKerQ h (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩))⟩
        map_add' := fun _ _ => Subtype.ext (by ext p; simp [mul_add, Finset.sum_add_distrib])
        map_smul' := fun α _ => Subtype.ext (by ext p; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring) }
    have hnot_inj : ¬ Function.Injective cL := fun hinj => by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨Φ, hΦ0, hΦne⟩
    exact ⟨Φ.val, Φ.2, fun h0 => hΦne (Subtype.ext h0), congr_arg Subtype.val hΦ0⟩

private lemma bothSing3_revOp {h : TwoQuditOp 3} (hb : BothSing3 h) : BothSing3 (revOp h) := by
  constructor
  · intro z
    obtain ⟨Φ, hΦ, hΦne, hzero⟩ := hb.2 z
    refine ⟨fun s => Φ (fun i => s i.rev), rev_mem_gs_b4 hΦ, fun h0 => hΦne (by
      ext s; have := congr_fun h0 (fun i => s i.rev); simpa using this), ?_⟩
    ext ⟨b, c⟩
    have h1 := congr_fun hzero (c, b)
    have hidx : ∀ a : Fin 3, (fun i : Fin 3 => (![a, b, c] : Fin 3 → Fin 3) i.rev) = ![c, b, a] := fun a => by
      funext k; fin_cases k <;> rfl
    simpa [hidx] using h1
  · intro z
    obtain ⟨Φ, hΦ, hΦne, hzero⟩ := hb.1 z
    refine ⟨fun s => Φ (fun i => s i.rev), rev_mem_gs_b4 hΦ, fun h0 => hΦne (by
      ext s; have := congr_fun h0 (fun i => s i.rev); simpa using this), ?_⟩
    ext ⟨a, b⟩
    have h1 := congr_fun hzero (b, a)
    have hidx : ∀ c : Fin 3, (fun i : Fin 3 => (![a, b, c] : Fin 3 → Fin 3) i.rev) = ![c, b, a] := fun c => by
      funext k; fin_cases k <;> rfl
    simpa [hidx] using h1

private lemma bothSing3_localBasisOp3 {h : TwoQuditOp 3} (E : Matrix (Fin 3) (Fin 3) ℂ)
    (hE : IsUnit E.det) (hb : BothSing3 h) : BothSing3 (localBasisOp3 h E) := by
  let eG := localBasisGsEquiv h E hE 3
  constructor
  · intro z
    obtain ⟨Φ, hΦ, hΦne, hzero⟩ := hb.1 (E⁻¹ᵀ *ᵥ z)
    let Ψ := eG.symm ⟨Φ, hΦ⟩
    refine ⟨Ψ.val, Ψ.2, fun h0 => hΦne (by
      have h1 : (eG Ψ).val = Φ := congr_arg Subtype.val (eG.apply_symm_apply ⟨Φ, hΦ⟩)
      have hΨ0 : Ψ = 0 := Subtype.ext h0
      rw [hΨ0, map_zero] at h1; exact h1.symm), ?_⟩
    ext ⟨b, c⟩
    change ∑ a : Fin 3, z a * localBasisLiftL E⁻¹ 3 Φ ![a, b, c] = 0
    simp only [localBasisLiftL, LinearMap.coe_mk, AddHom.coe_mk]
    let e3 : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
      { toFun := fun t => (t 0, t 1, t 2), invFun := fun p => ![p.1, p.2.1, p.2.2],
        left_inv := fun t => by funext k; fin_cases k <;> rfl,
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hsum : ∀ a : Fin 3, (∑ t : Fin 3 → Fin 3, (∏ k : Fin 3, E⁻¹ (![a, b, c] k) (t k)) * Φ t) =
        ∑ t0 : Fin 3, ∑ t1 : Fin 3, ∑ t2 : Fin 3,
          E⁻¹ a t0 * E⁻¹ b t1 * E⁻¹ c t2 * Φ ![t0, t1, t2] := fun a => by
      rw [Fintype.sum_equiv e3 _ (fun p => E⁻¹ a p.1 * E⁻¹ b p.2.1 * E⁻¹ c p.2.2 * Φ ![p.1, p.2.1, p.2.2])
        (fun t => by
          have ht : ![t 0, t 1, t 2] = t := by funext k; fin_cases k <;> rfl
          have h0 : (![a, b, c] : Fin 3 → Fin 3) 0 = a := rfl
          have h1 : (![a, b, c] : Fin 3 → Fin 3) 1 = b := rfl
          have h2 : (![a, b, c] : Fin 3 → Fin 3) 2 = c := rfl
          simp only [e3, Equiv.coe_fn_mk, Fin.prod_univ_three, h0, h1, h2, ht])]
      simp only [Fintype.sum_prod_type]
    simp_rw [hsum]
    calc ∑ a : Fin 3, z a * ∑ t0 : Fin 3, ∑ t1 : Fin 3, ∑ t2 : Fin 3,
            E⁻¹ a t0 * E⁻¹ b t1 * E⁻¹ c t2 * Φ ![t0, t1, t2]
        = ∑ t1 : Fin 3, ∑ t2 : Fin 3, E⁻¹ b t1 * E⁻¹ c t2 *
            (∑ t0 : Fin 3, (E⁻¹ᵀ *ᵥ z) t0 * Φ ![t0, t1, t2]) := by
          simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          simp only [Fin.sum_univ_three]; ring
      _ = 0 := Finset.sum_eq_zero fun t1 _ => Finset.sum_eq_zero fun t2 _ => by
          have h0 : (∑ t0 : Fin 3, (E⁻¹ᵀ *ᵥ z) t0 * Φ ![t0, t1, t2]) = 0 := congr_fun hzero (t1, t2)
          rw [h0, mul_zero]
  · intro z
    obtain ⟨Φ, hΦ, hΦne, hzero⟩ := hb.2 (E⁻¹ᵀ *ᵥ z)
    let Ψ := eG.symm ⟨Φ, hΦ⟩
    refine ⟨Ψ.val, Ψ.2, fun h0 => hΦne (by
      have h1 : (eG Ψ).val = Φ := congr_arg Subtype.val (eG.apply_symm_apply ⟨Φ, hΦ⟩)
      have hΨ0 : Ψ = 0 := Subtype.ext h0
      rw [hΨ0, map_zero] at h1; exact h1.symm), ?_⟩
    ext ⟨a, b⟩
    change ∑ c : Fin 3, z c * localBasisLiftL E⁻¹ 3 Φ ![a, b, c] = 0
    simp only [localBasisLiftL, LinearMap.coe_mk, AddHom.coe_mk]
    let e3 : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
      { toFun := fun t => (t 0, t 1, t 2), invFun := fun p => ![p.1, p.2.1, p.2.2],
        left_inv := fun t => by funext k; fin_cases k <;> rfl,
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hsum : ∀ c : Fin 3, (∑ t : Fin 3 → Fin 3, (∏ k : Fin 3, E⁻¹ (![a, b, c] k) (t k)) * Φ t) =
        ∑ t0 : Fin 3, ∑ t1 : Fin 3, ∑ t2 : Fin 3,
          E⁻¹ a t0 * E⁻¹ b t1 * E⁻¹ c t2 * Φ ![t0, t1, t2] := fun c => by
      rw [Fintype.sum_equiv e3 _ (fun p => E⁻¹ a p.1 * E⁻¹ b p.2.1 * E⁻¹ c p.2.2 * Φ ![p.1, p.2.1, p.2.2])
        (fun t => by
          have ht : ![t 0, t 1, t 2] = t := by funext k; fin_cases k <;> rfl
          have h0 : (![a, b, c] : Fin 3 → Fin 3) 0 = a := rfl
          have h1 : (![a, b, c] : Fin 3 → Fin 3) 1 = b := rfl
          have h2 : (![a, b, c] : Fin 3 → Fin 3) 2 = c := rfl
          simp only [e3, Equiv.coe_fn_mk, Fin.prod_univ_three, h0, h1, h2, ht])]
      simp only [Fintype.sum_prod_type]
    simp_rw [hsum]
    calc ∑ c : Fin 3, z c * ∑ t0 : Fin 3, ∑ t1 : Fin 3, ∑ t2 : Fin 3,
            E⁻¹ a t0 * E⁻¹ b t1 * E⁻¹ c t2 * Φ ![t0, t1, t2]
        = ∑ t0 : Fin 3, ∑ t1 : Fin 3, E⁻¹ a t0 * E⁻¹ b t1 *
            (∑ t2 : Fin 3, (E⁻¹ᵀ *ᵥ z) t2 * Φ ![t0, t1, t2]) := by
          simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          simp only [Fin.sum_univ_three]; ring
      _ = 0 := Finset.sum_eq_zero fun t0 _ => Finset.sum_eq_zero fun t1 _ => by
          have h0 : (∑ t2 : Fin 3, (E⁻¹ᵀ *ᵥ z) t2 * Φ ![t0, t1, t2]) = 0 := congr_fun hzero (t0, t1)
          rw [h0, mul_zero]

/-- Helper: build an invertible `3 × 3` matrix whose columns are `v₀, v₁, v₂` whenever they are linearly independent. -/
lemma isUnit_det_of_cols_li (v₀ v₁ v₂ : Qudit 3)
    (hli : LinearIndependent ℂ ![v₀, v₁, v₂]) :
    IsUnit (Matrix.of fun i j : Fin 3 => (![v₀, v₁, v₂] j) i).det := by
  let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![v₀, v₁, v₂] j) i
  rw [isUnit_iff_ne_zero]
  intro hdet0
  have hker : ∃ c : Fin 3 → ℂ, c ≠ 0 ∧ E *ᵥ c = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  rcases hker with ⟨c, hc_ne, hEc⟩
  have hsum : ∑ j : Fin 3, c j • (![v₀, v₁, v₂] j) = 0 := by
    ext i
    have hi := congr_fun hEc i
    simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    convert hi using 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc0 := Fintype.linearIndependent_iff.mp hli c hsum
  exact hc_ne (funext hc0)

/-- Helper (extracted from `x2_tensor_e0_ff`): `dim W₀ = 1` closure after basis normalization `E10, E20, E00+E01 ∈ K₂`. -/
private lemma x2_tensor_e0_w1_ff (h2 : TwoQuditOp 3)
    (hdimK2 : Module.finrank ℂ (opKerQ h2) = 4)
    (hdim3_2 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h2 3))
    (hboth2 : BothSing3 h2)
    (h10_2 : (fun p : Fin 3 × Fin 3 => if p = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ h2)
    (h20_2 : (fun p : Fin 3 × Fin 3 => if p = (2, 0) then (1 : ℂ) else 0) ∈ opKerQ h2)
    (h00_01_2 : (fun p : Fin 3 × Fin 3 => (if p = (0, 0) then (1 : ℂ) else 0) + (if p = (0, 1) then 1 else 0)) ∈ opKerQ h2)
    (hW0_2 : ∀ y : Qudit 3, tensorVecQ (Pi.single 0 1) y ∈ opKerQ h2 → y 0 = y 1 ∧ y 2 = 0) :
    ∀ L : ℕ, IsFF1DOpenQ h2 L := by
  classical
  let E10 : TwoQudit 3 := fun p => if p = (1, 0) then 1 else 0
  let E20 : TwoQudit 3 := fun p => if p = (2, 0) then 1 else 0
  let E00_01 : TwoQudit 3 := fun p => (if p = (0, 0) then 1 else 0) + (if p = (0, 1) then 1 else 0)
  -- Pick 4th basis element `M ∈ opKerQ h2` with `M(1,0) = M(2,0) = M(0,0) = 0`!
  have hli3 : LinearIndependent ℂ ![E10, E20, E00_01] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    fin_cases i
    · simpa [Fin.sum_univ_three, E10, E20, E00_01] using congr_fun hc (1, 0)
    · simpa [Fin.sum_univ_three, E10, E20, E00_01] using congr_fun hc (2, 0)
    · simpa [Fin.sum_univ_three, E10, E20, E00_01] using congr_fun hc (0, 0)
  let K3 : Submodule ℂ (TwoQudit 3) := Submodule.span ℂ {E10, E20, E00_01}
  have hK3_le : K3 ≤ opKerQ h2 := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
  have hdimK3 : Module.finrank ℂ K3 = 3 := by
    have hsp : K3 = Submodule.span ℂ (Set.range ![E10, E20, E00_01]) := by
      dsimp only [K3]; congr 1; exact range_vec3 _ _ _
    rw [hsp, finrank_span_eq_card hli3]; simp
  have hexM : ∃ M₀ ∈ opKerQ h2, M₀ ∉ K3 := by
    by_contra hall; push Not at hall
    have hle : opKerQ h2 ≤ K3 := fun x hx => hall x hx
    have := Submodule.finrank_mono hle; omega
  rcases hexM with ⟨M₀, hM₀_mem, hM₀_not⟩
  let M : TwoQudit 3 := M₀ - M₀ (1, 0) • E10 - M₀ (2, 0) • E20 - M₀ (0, 0) • E00_01
  have hM_mem : M ∈ opKerQ h2 :=
    (opKerQ h2).sub_mem ((opKerQ h2).sub_mem ((opKerQ h2).sub_mem hM₀_mem
      ((opKerQ h2).smul_mem _ h10_2)) ((opKerQ h2).smul_mem _ h20_2)) ((opKerQ h2).smul_mem _ h00_01_2)
  have hM_not : M ∉ K3 := fun hMK => hM₀_not (by
    have : M₀ = M + M₀ (1, 0) • E10 + M₀ (2, 0) • E20 + M₀ (0, 0) • E00_01 := by ext p; simp [M]; ring
    rw [this]
    exact K3.add_mem (K3.add_mem (K3.add_mem hMK
      (K3.smul_mem _ (Submodule.subset_span (Or.inl rfl))))
      (K3.smul_mem _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
      (K3.smul_mem _ (Submodule.subset_span (Or.inr (Or.inr rfl)))))
  have hM10 : M (1, 0) = 0 := by simp [M, E10, E20, E00_01]
  have hM20 : M (2, 0) = 0 := by simp [M, E10, E20, E00_01]
  have hM00 : M (0, 0) = 0 := by simp [M, E10, E20, E00_01]
  -- `opKerQ h2 = span {E10, E20, E00_01, M}`!
  have hK2_eq : opKerQ h2 = Submodule.span ℂ {E10, E20, E00_01, M} := by
    have hle : Submodule.span ℂ {E10, E20, E00_01, M} ≤ opKerQ h2 := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hli4 : LinearIndependent ℂ ![E10, E20, E00_01, M] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc3 : c 3 = 0 := by
        by_contra hne
        apply hM_not
        have hMeq : M = (-(c 3)⁻¹ * c 0) • E10 + (-(c 3)⁻¹ * c 1) • E20 + (-(c 3)⁻¹ * c 2) • E00_01 := by
          ext p; have hp := congr_fun hc p
          have hv0 : (![E10, E20, E00_01, M] : Fin 4 → TwoQudit 3) 0 = E10 := rfl
          have hv1 : (![E10, E20, E00_01, M] : Fin 4 → TwoQudit 3) 1 = E20 := rfl
          have hv2 : (![E10, E20, E00_01, M] : Fin 4 → TwoQudit 3) 2 = E00_01 := rfl
          have hv3 : (![E10, E20, E00_01, M] : Fin 4 → TwoQudit 3) 3 = M := rfl
          simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            hv0, hv1, hv2, hv3] at hp ⊢
          apply mul_left_cancel₀ hne
          calc c 3 * M p = -(c 0 * E10 p + c 1 * E20 p + c 2 * E00_01 p) := by linear_combination hp
            _ = c 3 * (-(c 3)⁻¹ * c 0 * E10 p + -(c 3)⁻¹ * c 1 * E20 p + -(c 3)⁻¹ * c 2 * E00_01 p) := by
                rw [mul_add (c 3), mul_add (c 3)]; simp only [← mul_assoc, mul_neg, mul_inv_cancel₀ hne]; ring
        rw [hMeq]
        exact K3.add_mem (K3.add_mem (K3.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
          (K3.smul_mem _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
          (K3.smul_mem _ (Submodule.subset_span (Or.inr (Or.inr rfl))))
      have h012 : ∀ j : Fin 3, (![c 0, c 1, c 2] j) = 0 :=
        Fintype.linearIndependent_iff.mp hli3 ![c 0, c 1, c 2] (by
          ext p; have hp := congr_fun hc p
          simpa [Fin.sum_univ_four, Fin.sum_univ_three, hc3] using hp)
      intro i; fin_cases i
      · exact h012 0
      · exact h012 1
      · exact h012 2
      · exact hc3
    have hsp : Submodule.span ℂ {E10, E20, E00_01, M} =
        Submodule.span ℂ (Set.range ![E10, E20, E00_01, M]) := by
      congr 1; exact range_vec4 _ _ _ _
    rw [hsp, finrank_span_eq_card hli4, hdimK2]; simp
  -- Bottom-right `2 × 2` block `B = ![![m11, m12], ![m21, m22]]` must be NONZERO (else `M ∈ W₀` ⇒ contradiction)!
  let m01 := M (0, 1); let m02 := M (0, 2)
  let m11 := M (1, 1); let m12 := M (1, 2); let m21 := M (2, 1); let m22 := M (2, 2)
  have hB_nz : m11 ≠ 0 ∨ m12 ≠ 0 ∨ m21 ≠ 0 ∨ m22 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h11, h12, h21, h22⟩
    dsimp only [m11, m12, m21, m22] at h11 h12 h21 h22
    have hM_ten : M = tensorVecQ (Pi.single 0 1) ![0, m01, m02] := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [tensorVecQ, hM00, hM10, hM20, h11, h12, h21, h22, m01, m02]
    have hy := hW0_2 ![0, m01, m02] (hM_ten ▸ hM_mem)
    have hm01_0 : M (0, 1) = 0 := hy.1.symm
    have hm02_0 : M (0, 2) = 0 := hy.2
    have hM0 : M = 0 := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [hM00, hM10, hM20, h11, h12, h21, h22, hm01_0, hm02_0]
    exact hM_not (hM0 ▸ K3.zero_mem)
  -- Extract unique `M`-coefficient functional `cM : TwoQudit 3 →ₗ ℂ` on `opKerQ h2`!
  have hdecomp : ∀ X ∈ opKerQ h2, ∃ d : ℂ,
      X (0, 1) - X (0, 0) = d * m01 ∧ X (0, 2) = d * m02 ∧
      X (1, 1) = d * m11 ∧ X (1, 2) = d * m12 ∧ X (2, 1) = d * m21 ∧ X (2, 2) = d * m22 := by
    intro X hX; rw [hK2_eq] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp [E10], by simp [E10], by simp [E10], by simp [E10], by simp [E10], by simp [E10]⟩
      · exact ⟨0, by simp [E20], by simp [E20], by simp [E20], by simp [E20], by simp [E20], by simp [E20]⟩
      · exact ⟨0, by simp [E00_01], by simp [E00_01], by simp [E00_01], by simp [E00_01], by simp [E00_01], by simp [E00_01]⟩
      · exact ⟨1, by simp [hM00, m01], by simp [m02], by simp [m11], by simp [m12], by simp [m21], by simp [m22]⟩
    · exact ⟨0, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · rintro _ _ _ _ ⟨d₁, h1'⟩ ⟨d₂, h2'⟩
      refine ⟨d₁ + d₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Pi.add_apply]; linear_combination h1'.1 + h2'.1
      · simp only [Pi.add_apply]; linear_combination h1'.2.1 + h2'.2.1
      · simp only [Pi.add_apply]; linear_combination h1'.2.2.1 + h2'.2.2.1
      · simp only [Pi.add_apply]; linear_combination h1'.2.2.2.1 + h2'.2.2.2.1
      · simp only [Pi.add_apply]; linear_combination h1'.2.2.2.2.1 + h2'.2.2.2.2.1
      · simp only [Pi.add_apply]; linear_combination h1'.2.2.2.2.2 + h2'.2.2.2.2.2
    · rintro α _ _ ⟨d, h1'⟩
      refine ⟨α * d, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1'.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1'.2.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1'.2.2.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1'.2.2.2.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1'.2.2.2.2.1
      · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * h1'.2.2.2.2.2
  have hex_cM : ∃ cM : TwoQudit 3 →ₗ[ℂ] ℂ, ∀ X ∈ opKerQ h2,
      X (0, 1) - X (0, 0) = cM X * m01 ∧ X (0, 2) = cM X * m02 ∧
      X (1, 1) = cM X * m11 ∧ X (1, 2) = cM X * m12 ∧ X (2, 1) = cM X * m21 ∧ X (2, 2) = cM X * m22 := by
    rcases hB_nz with h0 | h0 | h0 | h0
    · refine ⟨{ toFun := fun X => m11⁻¹ * X (1, 1),
                map_add' := fun _ _ => by simp [mul_add],
                map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨d, h1', h2', h3', h4', h5', h6'⟩ := hdecomp X hX
      have hd : m11⁻¹ * X (1, 1) = d := by rw [h3']; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hd]; exact ⟨h1', h2', h3', h4', h5', h6'⟩
    · refine ⟨{ toFun := fun X => m12⁻¹ * X (1, 2),
                map_add' := fun _ _ => by simp [mul_add],
                map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨d, h1', h2', h3', h4', h5', h6'⟩ := hdecomp X hX
      have hd : m12⁻¹ * X (1, 2) = d := by rw [h4']; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hd]; exact ⟨h1', h2', h3', h4', h5', h6'⟩
    · refine ⟨{ toFun := fun X => m21⁻¹ * X (2, 1),
                map_add' := fun _ _ => by simp [mul_add],
                map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨d, h1', h2', h3', h4', h5', h6'⟩ := hdecomp X hX
      have hd : m21⁻¹ * X (2, 1) = d := by rw [h5']; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hd]; exact ⟨h1', h2', h3', h4', h5', h6'⟩
    · refine ⟨{ toFun := fun X => m22⁻¹ * X (2, 2),
                map_add' := fun _ _ => by simp [mul_add],
                map_smul' := fun _ _ => by simp; ring }, fun X hX => ?_⟩
      obtain ⟨d, h1', h2', h3', h4', h5', h6'⟩ := hdecomp X hX
      have hd : m22⁻¹ * X (2, 2) = d := by rw [h6']; field_simp [h0]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hd]; exact ⟨h1', h2', h3', h4', h5', h6'⟩
  obtain ⟨cM, hcM⟩ := hex_cM
  -- Slice notation for `Φ ∈ G_3(h2)`:
  let sL (Φ : GroundSpace1DOpenQ h2 3) (c : Fin 3) : TwoQudit 3 := fun p => Φ.val ![p.1, p.2, c]
  let sR (Φ : GroundSpace1DOpenQ h2 3) (a : Fin 3) : TwoQudit 3 := fun p => Φ.val ![a, p.1, p.2]
  have hsL : ∀ Φ c, sL Φ c ∈ opKerQ h2 := fun Φ c =>
    sliceSpanL3_le_opKerQ h2 (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩)
  have hsR : ∀ Φ a, sR Φ a ∈ opKerQ h2 := fun Φ a =>
    sliceSpanR3_le_opKerQ h2 (Submodule.subset_span ⟨Φ.val, Φ.2, a, rfl⟩)
  have hcM_L : ∀ Φ c,
      Φ.val ![0, 1, c] - Φ.val ![0, 0, c] = cM (sL Φ c) * m01 ∧
      Φ.val ![0, 2, c] = cM (sL Φ c) * m02 ∧
      Φ.val ![1, 1, c] = cM (sL Φ c) * m11 ∧
      Φ.val ![1, 2, c] = cM (sL Φ c) * m12 ∧
      Φ.val ![2, 1, c] = cM (sL Φ c) * m21 ∧
      Φ.val ![2, 2, c] = cM (sL Φ c) * m22 := fun Φ c => hcM (sL Φ c) (hsL Φ c)
  have hcM_R : ∀ Φ a,
      Φ.val ![a, 0, 1] - Φ.val ![a, 0, 0] = cM (sR Φ a) * m01 ∧
      Φ.val ![a, 0, 2] = cM (sR Φ a) * m02 ∧
      Φ.val ![a, 1, 1] = cM (sR Φ a) * m11 ∧
      Φ.val ![a, 1, 2] = cM (sR Φ a) * m12 ∧
      Φ.val ![a, 2, 1] = cM (sR Φ a) * m21 ∧
      Φ.val ![a, 2, 2] = cM (sR Φ a) * m22 := fun Φ a => hcM (sR Φ a) (hsR Φ a)
  -- Helper: `Φ ∈ G_3(h2)` is uniquely determined by `(Φ(1,0,0), Φ(2,0,0), cM(sL 0), cM(sL 1), cM(sL 2), cM(sR 0), cM(sR 1), cM(sR 2), Φ(0,0,0))`!
  have hzero_of_coords : ∀ Φ : GroundSpace1DOpenQ h2 3,
      Φ.val ![1, 0, 0] = 0 → Φ.val ![2, 0, 0] = 0 → Φ.val ![0, 0, 0] = 0 →
      cM (sL Φ 0) = 0 → cM (sL Φ 1) = 0 → cM (sL Φ 2) = 0 →
      cM (sR Φ 0) = 0 → cM (sR Φ 1) = 0 → cM (sR Φ 2) = 0 → Φ = 0 := by
    intro Φ h100 h200 h000 hd0 hd1 hd2 hδ0 hδ1 hδ2
    have hL0 := hcM_L Φ 0; have hL1 := hcM_L Φ 1; have hL2 := hcM_L Φ 2
    have hR0 := hcM_R Φ 0; have hR1 := hcM_R Φ 1; have hR2 := hcM_R Φ 2
    simp only [hd0, hd1, hd2, hδ0, hδ1, hδ2, zero_mul] at hL0 hL1 hL2 hR0 hR1 hR2
    have h001 : Φ.val ![0, 0, 1] = 0 := by linear_combination hR0.1 + h000
    have h101 : Φ.val ![1, 0, 1] = 0 := by linear_combination hR1.1 + h100
    have h201 : Φ.val ![2, 0, 1] = 0 := by linear_combination hR2.1 + h200
    apply Subtype.ext; ext s
    have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
    rw [← hs]; change Φ.val ![s 0, s 1, s 2] = 0
    rcases (show s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 by omega) with h0 | h0 | h0 <;>
    rcases (show s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 by omega) with h1 | h1 | h1 <;>
    rcases (show s 2 = 0 ∨ s 2 = 1 ∨ s 2 = 2 by omega) with h2 | h2 | h2 <;>
    rw [h0, h1, h2]
    · exact h000
    · exact h001
    · exact hR0.2.1
    · linear_combination hL0.1 + h000
    · linear_combination hL1.1 + h001
    · linear_combination hL2.1 + hR0.2.1
    · exact hL0.2.1
    · exact hL1.2.1
    · exact hL2.2.1
    · exact h100
    · exact h101
    · exact hR1.2.1
    · exact hL0.2.2.1
    · exact hL1.2.2.1
    · exact hL2.2.2.1
    · exact hL0.2.2.2.1
    · exact hL1.2.2.2.1
    · exact hL2.2.2.2.1
    · exact h200
    · exact h201
    · exact hR2.2.1
    · exact hL0.2.2.2.2.1
    · exact hL1.2.2.2.2.1
    · exact hL2.2.2.2.2.1
    · exact hL0.2.2.2.2.2
    · exact hL1.2.2.2.2.2
    · exact hL2.2.2.2.2.2
  -- Helper: `d₁=d₂=δ₀=δ₁=δ₂=0` and `Φ(0,0,0)=0` contradicts `4 ≤ dim G_3`!
  have hno_dim3 : (∀ Φ : GroundSpace1DOpenQ h2 3,
      Φ.val ![0, 0, 0] = 0 ∧ cM (sL Φ 1) = 0 ∧ cM (sL Φ 2) = 0 ∧
      cM (sR Φ 0) = 0 ∧ cM (sR Φ 1) = 0 ∧ cM (sR Φ 2) = 0) → False := by
    intro hall
    have hsL_add : ∀ Φ₁ Φ₂, sL (Φ₁ + Φ₂) 0 = sL Φ₁ 0 + sL Φ₂ 0 := fun _ _ => rfl
    have hsL_smul : ∀ (α : ℂ) Φ, sL (α • Φ) 0 = α • sL Φ 0 := fun _ _ => rfl
    let π3 : GroundSpace1DOpenQ h2 3 →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun Φ => ![Φ.val ![1, 0, 0], Φ.val ![2, 0, 0], cM (sL Φ 0)]
        map_add' := fun Φ₁ Φ₂ => by
          ext i; fin_cases i
          · rfl
          · rfl
          · exact (congr_arg cM (hsL_add Φ₁ Φ₂)).trans (map_add cM _ _)
        map_smul' := fun α Φ => by
          ext i; fin_cases i
          · simp
          · simp
          · exact (congr_arg cM (hsL_smul α Φ)).trans (map_smul cM _ _) }
    have hinj : Function.Injective π3 := by
      rw [injective_iff_map_eq_zero]; intro Φ h0
      obtain ⟨h000, hd1, hd2, hδ0, hδ1, hδ2⟩ := hall Φ
      exact hzero_of_coords Φ (congr_fun h0 0) (congr_fun h0 1) h000 (congr_fun h0 2) hd1 hd2 hδ0 hδ1 hδ2
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle; omega
  -- Split on `det B = m11*m22 - m12*m21`!
  by_cases hdetB : m11 * m22 - m12 * m21 ≠ 0
  · -- `rank B = 2` → `d₁ = d₂ = δ₀ = δ₁ = δ₂ = Φ(0,0,0) = 0` → `dim G_3 ≤ 3` contradiction!
    exfalso; refine hno_dim3 fun Φ => ?_
    have hL1 := hcM_L Φ 1; have hL2 := hcM_L Φ 2
    have hR0 := hcM_R Φ 0; have hR1 := hcM_R Φ 1; have hR2 := hcM_R Φ 2
    -- For `a ∈ {1, 2}`: `cM(sR a) * B` equals rank-≤1 matrix `(b, c) ↦ cM(sL c) * M(a, b)`, so `det = 0` ⇒ `δ_a = 0`!
    have hδ1 : cM (sR Φ 1) = 0 := by
      have hdet0 : (cM (sR Φ 1)) ^ 2 * (m11 * m22 - m12 * m21) = 0 := by
        have e11 : cM (sR Φ 1) * m11 = cM (sL Φ 1) * m11 := hR1.2.2.1.symm.trans hL1.2.2.1
        have e12 : cM (sR Φ 1) * m12 = cM (sL Φ 2) * m11 := hR1.2.2.2.1.symm.trans hL2.2.2.1
        have e21 : cM (sR Φ 1) * m21 = cM (sL Φ 1) * m12 := hR1.2.2.2.2.1.symm.trans hL1.2.2.2.1
        have e22 : cM (sR Φ 1) * m22 = cM (sL Φ 2) * m12 := hR1.2.2.2.2.2.symm.trans hL2.2.2.2.1
        calc (cM (sR Φ 1)) ^ 2 * (m11 * m22 - m12 * m21)
            = (cM (sR Φ 1) * m11) * (cM (sR Φ 1) * m22) - (cM (sR Φ 1) * m12) * (cM (sR Φ 1) * m21) := by ring
          _ = (cM (sL Φ 1) * m11) * (cM (sL Φ 2) * m12) - (cM (sL Φ 2) * m11) * (cM (sL Φ 1) * m12) := by rw [e11, e12, e21, e22]
          _ = 0 := by ring
      have hsq : cM (sR Φ 1) * cM (sR Φ 1) = 0 := by
        have := (mul_eq_zero.mp hdet0).resolve_right hdetB; rwa [pow_two] at this
      exact (mul_eq_zero.mp hsq).elim id id
    have hδ2 : cM (sR Φ 2) = 0 := by
      have hdet0 : (cM (sR Φ 2)) ^ 2 * (m11 * m22 - m12 * m21) = 0 := by
        have e11 : cM (sR Φ 2) * m11 = cM (sL Φ 1) * m21 := hR2.2.2.1.symm.trans hL1.2.2.2.2.1
        have e12 : cM (sR Φ 2) * m12 = cM (sL Φ 2) * m21 := hR2.2.2.2.1.symm.trans hL2.2.2.2.2.1
        have e21 : cM (sR Φ 2) * m21 = cM (sL Φ 1) * m22 := hR2.2.2.2.2.1.symm.trans hL1.2.2.2.2.2
        have e22 : cM (sR Φ 2) * m22 = cM (sL Φ 2) * m22 := hR2.2.2.2.2.2.symm.trans hL2.2.2.2.2.2
        calc (cM (sR Φ 2)) ^ 2 * (m11 * m22 - m12 * m21)
            = (cM (sR Φ 2) * m11) * (cM (sR Φ 2) * m22) - (cM (sR Φ 2) * m12) * (cM (sR Φ 2) * m21) := by ring
          _ = (cM (sL Φ 1) * m21) * (cM (sL Φ 2) * m22) - (cM (sL Φ 2) * m21) * (cM (sL Φ 1) * m22) := by rw [e11, e12, e21, e22]
          _ = 0 := by ring
      have hsq : cM (sR Φ 2) * cM (sR Φ 2) = 0 := by
        have := (mul_eq_zero.mp hdet0).resolve_right hdetB; rwa [pow_two] at this
      exact (mul_eq_zero.mp hsq).elim id id
    have hd1 : cM (sL Φ 1) = 0 := by
      have h1 : cM (sL Φ 1) * m11 = 0 := by rw [← hL1.2.2.1, hR1.2.2.1, hδ1, zero_mul]
      have h3 : cM (sL Φ 1) * m12 = 0 := by rw [← hL1.2.2.2.1, hR1.2.2.2.2.1, hδ1, zero_mul]
      exact (mul_eq_zero.mp (show cM (sL Φ 1) * (m11 * m22 - m12 * m21) = 0 by
        linear_combination m22 * h1 - m21 * h3)).resolve_right hdetB
    have hd2 : cM (sL Φ 2) = 0 := by
      have h1 : cM (sL Φ 2) * m11 = 0 := by rw [← hL2.2.2.1, hR1.2.2.2.1, hδ1, zero_mul]
      have h3 : cM (sL Φ 2) * m12 = 0 := by rw [← hL2.2.2.2.1, hR1.2.2.2.2.2, hδ1, zero_mul]
      exact (mul_eq_zero.mp (show cM (sL Φ 2) * (m11 * m22 - m12 * m21) = 0 by
        linear_combination m22 * h1 - m21 * h3)).resolve_right hdetB
    have hδ0 : cM (sR Φ 0) = 0 := by
      have h1 : cM (sR Φ 0) * m21 = 0 := by rw [← hR0.2.2.2.2.1, hL1.2.1, hd1, zero_mul]
      have h2 : cM (sR Φ 0) * m22 = 0 := by rw [← hR0.2.2.2.2.2, hL2.2.1, hd2, zero_mul]
      exact (mul_eq_zero.mp (show cM (sR Φ 0) * (m11 * m22 - m12 * m21) = 0 by
        linear_combination m11 * h2 - m12 * h1)).resolve_right hdetB
    have h000 : Φ.val ![0, 0, 0] = 0 := by
      have h011 : Φ.val ![0, 1, 1] = 0 := by rw [hR0.2.2.1, hδ0, zero_mul]
      have h001 : Φ.val ![0, 0, 1] = 0 := by linear_combination -hL1.1 + h011 - m01 * hd1
      linear_combination -hR0.1 + h001 - m01 * hδ0
    exact ⟨h000, hd1, hd2, hδ0, hδ1, hδ2⟩
  · -- `det B = 0` (`rank B = 1`): factor `B = p ⊗ q` (`p, q ≠ 0`)!
    push Not at hdetB
    have hfac : ∃ (p1 p2 q1 q2 : ℂ), (p1 ≠ 0 ∨ p2 ≠ 0) ∧ (q1 ≠ 0 ∨ q2 ≠ 0) ∧
        m11 = p1 * q1 ∧ m12 = p1 * q2 ∧ m21 = p2 * q1 ∧ m22 = p2 * q2 := by
      by_cases h11 : m11 ≠ 0
      · exact ⟨1, m21 * m11⁻¹, m11, m12, Or.inl one_ne_zero, Or.inl h11,
          by ring, by ring, by field_simp [h11],
          by apply mul_left_cancel₀ h11; field_simp [h11]; linear_combination hdetB⟩
      · push Not at h11
        by_cases h12 : m12 ≠ 0
        · have h21 : m21 = 0 := by
            have : m12 * m21 = 0 := by linear_combination -hdetB + m22 * h11
            exact (mul_eq_zero.mp this).resolve_left h12
          exact ⟨m12, m22, 0, 1, Or.inl h12, Or.inr one_ne_zero,
            by simp [h11], by ring, by simp [h21], by ring⟩
        · push Not at h12
          exact ⟨0, 1, m21, m22, Or.inr one_ne_zero,
            by rcases hB_nz with h | h | h | h
               · exact absurd h11 h
               · exact absurd h12 h
               · exact Or.inl h
               · exact Or.inr h,
            by simp [h11], by simp [h12], by ring, by ring⟩
    rcases hfac with ⟨p1, p2, q1, q2, hp_nz, hq_nz, hm11, hm12, hm21, hm22⟩
    by_cases hpq : p1 * q2 - p2 * q1 ≠ 0
    · -- `p ∦ q`: forces `d₁ = d₂ = δ₁ = δ₂ = 0`!
      have hdδ : ∀ Φ : GroundSpace1DOpenQ h2 3,
          cM (sL Φ 1) = 0 ∧ cM (sL Φ 2) = 0 ∧ cM (sR Φ 1) = 0 ∧ cM (sR Φ 2) = 0 := fun Φ => by
        have hL1 := hcM_L Φ 1; have hL2 := hcM_L Φ 2
        have hR1 := hcM_R Φ 1; have hR2 := hcM_R Φ 2
        have e1 : ∀ (a b c : Fin 2),
            (if c = 0 then cM (sL Φ 1) else cM (sL Φ 2)) * (if a = 0 then p1 else p2) * (if b = 0 then q1 else q2) =
            (if a = 0 then cM (sR Φ 1) else cM (sR Φ 2)) * (if b = 0 then p1 else p2) * (if c = 0 then q1 else q2) := by
          intro a b c
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
          rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
          simp only [Fin.reduceEq, ↓reduceIte]
          · linear_combination hL1.2.2.1.symm - hR1.2.2.1.symm - cM (sL Φ 1) * hm11 + cM (sR Φ 1) * hm11
          · linear_combination hL2.2.2.1.symm - hR1.2.2.2.1.symm - cM (sL Φ 2) * hm11 + cM (sR Φ 1) * hm12
          · linear_combination hL1.2.2.2.1.symm - hR1.2.2.2.2.1.symm - cM (sL Φ 1) * hm12 + cM (sR Φ 1) * hm21
          · linear_combination hL2.2.2.2.1.symm - hR1.2.2.2.2.2.symm - cM (sL Φ 2) * hm12 + cM (sR Φ 1) * hm22
          · linear_combination hL1.2.2.2.2.1.symm - hR2.2.2.1.symm - cM (sL Φ 1) * hm21 + cM (sR Φ 2) * hm11
          · linear_combination hL2.2.2.2.2.1.symm - hR2.2.2.2.1.symm - cM (sL Φ 2) * hm21 + cM (sR Φ 2) * hm12
          · linear_combination hL1.2.2.2.2.2.symm - hR2.2.2.2.2.1.symm - cM (sL Φ 1) * hm22 + cM (sR Φ 2) * hm21
          · linear_combination hL2.2.2.2.2.2.symm - hR2.2.2.2.2.2.symm - cM (sL Φ 2) * hm22 + cM (sR Φ 2) * hm22
        -- Multiply `b=0` by `p2` and `b=1` by `-p1` to eliminate `δ_a`, getting `d_c * p_a * (p2*q1 - p1*q2) = 0`!
        have hkill_d : ∀ c : Fin 2, (if c = 0 then cM (sL Φ 1) else cM (sL Φ 2)) = 0 := fun c => by
          have hpa : ∀ a : Fin 2, (if c = 0 then cM (sL Φ 1) else cM (sL Φ 2)) * (if a = 0 then p1 else p2) * (p1 * q2 - p2 * q1) = 0 := fun a => by
            have h0 := e1 a 0 c; have h1 := e1 a 1 c
            simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0 h1
            linear_combination p1 * h1 - p2 * h0
          have hp1 : (if c = 0 then cM (sL Φ 1) else cM (sL Φ 2)) * p1 = 0 :=
            (mul_eq_zero.mp (hpa 0)).resolve_right hpq
          have hp2 : (if c = 0 then cM (sL Φ 1) else cM (sL Φ 2)) * p2 = 0 :=
            (mul_eq_zero.mp (hpa 1)).resolve_right hpq
          rcases hp_nz with h | h
          · exact (mul_eq_zero.mp hp1).resolve_right h
          · exact (mul_eq_zero.mp hp2).resolve_right h
        have hd1 : cM (sL Φ 1) = 0 := hkill_d 0
        have hd2 : cM (sL Φ 2) = 0 := hkill_d 1
        have hkill_δ : ∀ a : Fin 2, (if a = 0 then cM (sR Φ 1) else cM (sR Φ 2)) = 0 := fun a => by
          have hpb : ∀ b c : Fin 2, (if a = 0 then cM (sR Φ 1) else cM (sR Φ 2)) *
              (if b = 0 then p1 else p2) * (if c = 0 then q1 else q2) = 0 := fun b c => by
            have h := e1 a b c; have hdc := hkill_d c; rw [hdc, zero_mul, zero_mul] at h; exact h.symm
          rcases hp_nz with hp | hp <;> rcases hq_nz with hq | hq
          · exact (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa using hpb 0 0)).resolve_right hq)).resolve_right hp
          · exact (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa using hpb 0 1)).resolve_right hq)).resolve_right hp
          · exact (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa using hpb 1 0)).resolve_right hq)).resolve_right hp
          · exact (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa using hpb 1 1)).resolve_right hq)).resolve_right hp
        exact ⟨hd1, hd2, hkill_δ 0, hkill_δ 1⟩
      by_cases hp2 : p2 ≠ 0
      · exfalso; refine hno_dim3 fun Φ => ?_
        obtain ⟨hd1, hd2, hδ1, hδ2⟩ := hdδ Φ
        have hL1 := hcM_L Φ 1; have hL2 := hcM_L Φ 2; have hR0 := hcM_R Φ 0
        have hq1 : cM (sR Φ 0) * p2 * q1 = 0 := by linear_combination -hR0.2.2.2.2.1 + hL1.2.1 + m02 * hd1 - cM (sR Φ 0) * hm21
        have hq2 : cM (sR Φ 0) * p2 * q2 = 0 := by linear_combination -hR0.2.2.2.2.2 + hL2.2.1 + m02 * hd2 - cM (sR Φ 0) * hm22
        have hδ0 : cM (sR Φ 0) = 0 := by
          rcases hq_nz with hq | hq
          · exact (mul_eq_zero.mp ((mul_eq_zero.mp hq1).resolve_right hq)).resolve_right hp2
          · exact (mul_eq_zero.mp ((mul_eq_zero.mp hq2).resolve_right hq)).resolve_right hp2
        have h000 : Φ.val ![0, 0, 0] = 0 := by
          have h011 : Φ.val ![0, 1, 1] = 0 := by rw [hR0.2.2.1, hδ0, zero_mul]
          have h001 : Φ.val ![0, 0, 1] = 0 := by linear_combination -hL1.1 + h011 - m01 * hd1
          linear_combination -hR0.1 + h001 - m01 * hδ0
        exact ⟨h000, hd1, hd2, hδ0, hδ1, hδ2⟩
      · push Not at hp2
        have hp1 : p1 ≠ 0 := hp_nz.resolve_right (not_not.mpr hp2)
        have hq2 : q2 ≠ 0 := fun h0 => hpq (by rw [hp2, h0]; ring)
        by_cases hm02_eq : m02 ≠ p1 * q2
        · exfalso; refine hno_dim3 fun Φ => ?_
          obtain ⟨hd1, hd2, hδ1, hδ2⟩ := hdδ Φ
          have hL1 := hcM_L Φ 1; have hL2 := hcM_L Φ 2; have hR0 := hcM_R Φ 0
          have hδ0 : cM (sR Φ 0) = 0 := by
            have hmul : cM (sR Φ 0) * (m02 - p1 * q2) = 0 := by
              linear_combination -hR0.2.1 + hR0.2.2.2.1 - hL2.1 - m01 * hd2 + cM (sR Φ 0) * hm12
            exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hm02_eq)
          have h000 : Φ.val ![0, 0, 0] = 0 := by
            have h011 : Φ.val ![0, 1, 1] = 0 := by rw [hR0.2.2.1, hδ0, zero_mul]
            have h001 : Φ.val ![0, 0, 1] = 0 := by linear_combination -hL1.1 + h011 - m01 * hd1
            linear_combination -hR0.1 + h001 - m01 * hδ0
          exact ⟨h000, hd1, hd2, hδ0, hδ1, hδ2⟩
        · -- `p2 = 0, p1 ≠ 0, q2 ≠ 0, m02 = p1 * q2`: `cLast(1, 0, t)` is INJECTIVE for suitable `t`, contradicting `hboth2`!
          push Not at hm02_eq
          exfalso
          let t : ℂ := if p1 * q1 - m01 = 0 then 1 else 0
          have hcoeff_ne : (p1 * q1 - m01) + t * (p1 * q2) ≠ 0 := by
            by_cases h0 : p1 * q1 - m01 = 0
            · simp only [t, h0, ↓reduceIte, zero_add, one_mul]; exact mul_ne_zero hp1 hq2
            · simp only [t, h0, ↓reduceIte, zero_mul, add_zero]; exact h0
          let zt : Qudit 3 := fun i => if i = 0 then 1 else if i = 2 then t else 0
          obtain ⟨Φ, hΦmem, hΦne, hcL0⟩ := hboth2.2 zt
          let Φ' : GroundSpace1DOpenQ h2 3 := ⟨Φ, hΦmem⟩
          obtain ⟨hd1, hd2, hδ1, hδ2⟩ := hdδ Φ'
          have hL0 := hcM_L Φ' 0; have hL1 := hcM_L Φ' 1; have hL2 := hcM_L Φ' 2
          have hR0 := hcM_R Φ' 0; have hR1 := hcM_R Φ' 1; have hR2 := hcM_R Φ' 2
          have hc10 := congr_fun hcL0 (1, 0)
          have hc20 := congr_fun hcL0 (2, 0)
          have hc00 := congr_fun hcL0 (0, 0)
          have hc12 := congr_fun hcL0 (1, 2)
          simp only [Fin.sum_univ_three, zt, Fin.reduceEq, ↓reduceIte,
            one_mul, zero_mul, add_zero, Pi.zero_apply] at hc10 hc20 hc00 hc12
          have h100 : Φ'.val ![1, 0, 0] = 0 := by linear_combination hc10 - t * (hR1.2.1 + m02 * hδ1)
          have h200 : Φ'.val ![2, 0, 0] = 0 := by linear_combination hc20 - t * (hR2.2.1 + m02 * hδ2)
          have hd0 : cM (sL Φ' 0) = 0 := by
            have hmul : cM (sL Φ' 0) * (p1 * q2) = 0 := by
              linear_combination hc12 - hL0.2.2.2.1 - t * hL2.2.2.2.1 - (t * m12) * hd2 - cM (sL Φ' 0) * hm12
            exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hp1 hq2)
          have h000_eq : Φ'.val ![0, 0, 0] = cM (sR Φ' 0) * (p1 * q1 - m01) := by
            have h001 : Φ'.val ![0, 0, 1] = cM (sR Φ' 0) * (p1 * q1) := by
              linear_combination -hL1.1 + hR0.2.2.1 - m01 * hd1 + cM (sR Φ' 0) * hm11
            linear_combination -hR0.1 + h001
          have hδ0 : cM (sR Φ' 0) = 0 := by
            have hmul : cM (sR Φ' 0) * ((p1 * q1 - m01) + t * (p1 * q2)) = 0 := by
              linear_combination hc00 - h000_eq - t * hR0.2.1 - t * cM (sR Φ' 0) * hm02_eq
            exact (mul_eq_zero.mp hmul).resolve_right hcoeff_ne
          have h000 : Φ'.val ![0, 0, 0] = 0 := by rw [h000_eq, hδ0, zero_mul]
          exact hΦne (congr_arg Subtype.val (hzero_of_coords Φ' h100 h200 h000 hd0 hd1 hd2 hδ0 hδ1 hδ2))
    · -- `p ∥ q`: write `B = c (q ⊗ q)` with `c ≠ 0`!
      push Not at hpq
      have hc_ex : ∃ c : ℂ, c ≠ 0 ∧ m11 = c * q1 * q1 ∧ m12 = c * q1 * q2 ∧
          m21 = c * q2 * q1 ∧ m22 = c * q2 * q2 := by
        rcases hq_nz with hq1 | hq2
        · have hp2_eq : p2 = p1 * q2 * q1⁻¹ := by apply mul_right_cancel₀ hq1; field_simp [hq1]; linear_combination -hpq
          have hp1_ne : p1 ≠ 0 := by
            intro h0; rw [h0, zero_mul, zero_mul] at hp2_eq
            exact hp_nz.elim (fun h => h h0) (fun h => h hp2_eq)
          exact ⟨p1 * q1⁻¹, mul_ne_zero hp1_ne (inv_ne_zero hq1),
            by rw [hm11]; field_simp [hq1], by rw [hm12]; field_simp [hq1],
            by rw [hm21, hp2_eq]; field_simp [hq1], by rw [hm22, hp2_eq]; field_simp [hq1]⟩
        · have hp1_eq : p1 = p2 * q1 * q2⁻¹ := by apply mul_right_cancel₀ hq2; field_simp [hq2]; linear_combination hpq
          have hp2_ne : p2 ≠ 0 := by
            intro h0; rw [h0, zero_mul, zero_mul] at hp1_eq
            exact hp_nz.elim (fun h => h hp1_eq) (fun h => h h0)
          exact ⟨p2 * q2⁻¹, mul_ne_zero hp2_ne (inv_ne_zero hq2),
            by rw [hm11, hp1_eq]; field_simp [hq2], by rw [hm12, hp1_eq]; field_simp [hq2],
            by rw [hm21]; field_simp [hq2], by rw [hm22]; field_simp [hq2]⟩
      rcases hc_ex with ⟨c, hc_ne, hm11', hm12', hm21', hm22'⟩
      -- For every `Φ ∈ G_3(h2)`, `∃ t_v, d₁ = t_v q1, d₂ = t_v q2, δ₁ = t_v q1, δ₂ = t_v q2` AND `t_v m02 = δ₀ c q2`!
      have htv_rel : ∀ Φ : GroundSpace1DOpenQ h2 3, ∃ tv : ℂ,
          cM (sL Φ 1) = tv * q1 ∧ cM (sL Φ 2) = tv * q2 ∧
          cM (sR Φ 1) = tv * q1 ∧ cM (sR Φ 2) = tv * q2 ∧
          tv * m02 = cM (sR Φ 0) * c * q2 ∧
          cM (sR Φ 0) * (m02 - c * q1 * q2) + tv * q2 * m01 = 0 ∧
          Φ.val ![0, 0, 0] + cM (sR Φ 0) * (m01 - c * q1 * q1) + tv * q1 * m01 = 0 := fun Φ => by
        have hL1 := hcM_L Φ 1; have hL2 := hcM_L Φ 2
        have hR0 := hcM_R Φ 0; have hR1 := hcM_R Φ 1; have hR2 := hcM_R Φ 2
        -- `cM(sL a) * q_b = cM(sR b) * q_a` from matching `Φ(b, j, a)`!
        have hcross : cM (sL Φ 1) * q2 = cM (sR Φ 2) * q1 ∧ cM (sL Φ 2) * q1 = cM (sR Φ 1) * q2 ∧
            cM (sL Φ 1) * q1 = cM (sR Φ 1) * q1 ∧ cM (sL Φ 2) * q2 = cM (sR Φ 2) * q2 ∧
            cM (sL Φ 1) * q2 = cM (sR Φ 1) * q2 ∧ cM (sL Φ 2) * q1 = cM (sR Φ 2) * q1 := by
          have h111 : c * q1 * (cM (sL Φ 1) * q1 - cM (sR Φ 1) * q1) = 0 := by
            linear_combination hL1.2.2.1.symm - hR1.2.2.1.symm - cM (sL Φ 1) * hm11' + cM (sR Φ 1) * hm11'
          have h121 : c * q1 * (cM (sL Φ 1) * q2 - cM (sR Φ 1) * q2) = 0 := by
            linear_combination hL1.2.2.2.1.symm - hR1.2.2.2.2.1.symm - cM (sL Φ 1) * hm12' + cM (sR Φ 1) * hm21'
          have h112 : c * q1 * (cM (sL Φ 2) * q1 - cM (sR Φ 1) * q2) = 0 := by
            linear_combination hL2.2.2.1.symm - hR1.2.2.2.1.symm - cM (sL Φ 2) * hm11' + cM (sR Φ 1) * hm12'
          have h122 : c * q2 * (cM (sL Φ 2) * q1 - cM (sR Φ 1) * q2) = 0 := by
            linear_combination hL2.2.2.2.1.symm - hR1.2.2.2.2.2.symm - cM (sL Φ 2) * hm12' + cM (sR Φ 1) * hm22'
          have h211 : c * q1 * (cM (sL Φ 1) * q2 - cM (sR Φ 2) * q1) = 0 := by
            linear_combination hL1.2.2.2.2.1.symm - hR2.2.2.1.symm - cM (sL Φ 1) * hm21' + cM (sR Φ 2) * hm11'
          have h221 : c * q2 * (cM (sL Φ 1) * q2 - cM (sR Φ 2) * q1) = 0 := by
            linear_combination hL1.2.2.2.2.2.symm - hR2.2.2.2.2.1.symm - cM (sL Φ 1) * hm22' + cM (sR Φ 2) * hm21'
          have h212 : c * q2 * (cM (sL Φ 2) * q1 - cM (sR Φ 2) * q1) = 0 := by
            linear_combination hL2.2.2.2.2.1.symm - hR2.2.2.2.1.symm - cM (sL Φ 2) * hm21' + cM (sR Φ 2) * hm12'
          have h222 : c * q2 * (cM (sL Φ 2) * q2 - cM (sR Φ 2) * q2) = 0 := by
            linear_combination hL2.2.2.2.2.2.symm - hR2.2.2.2.2.2.symm - cM (sL Φ 2) * hm22' + cM (sR Φ 2) * hm22'
          have e1 : cM (sL Φ 1) * q2 = cM (sR Φ 2) * q1 := sub_eq_zero.mp (by
            rcases hq_nz with h | h
            · exact (mul_eq_zero.mp h211).resolve_left (mul_ne_zero hc_ne h)
            · exact (mul_eq_zero.mp h221).resolve_left (mul_ne_zero hc_ne h))
          have e2 : cM (sL Φ 2) * q1 = cM (sR Φ 1) * q2 := sub_eq_zero.mp (by
            rcases hq_nz with h | h
            · exact (mul_eq_zero.mp h112).resolve_left (mul_ne_zero hc_ne h)
            · exact (mul_eq_zero.mp h122).resolve_left (mul_ne_zero hc_ne h))
          have e3 : cM (sL Φ 1) * q1 = cM (sR Φ 1) * q1 := by
            by_cases h : q1 = 0
            · simp [h]
            · exact sub_eq_zero.mp ((mul_eq_zero.mp h111).resolve_left (mul_ne_zero hc_ne h))
          have e4 : cM (sL Φ 2) * q2 = cM (sR Φ 2) * q2 := by
            by_cases h : q2 = 0
            · simp [h]
            · exact sub_eq_zero.mp ((mul_eq_zero.mp h222).resolve_left (mul_ne_zero hc_ne h))
          have e5 : cM (sL Φ 1) * q2 = cM (sR Φ 1) * q2 := by
            by_cases h : q1 = 0
            · rw [e1, h, mul_zero]; exact (e2.symm.trans (by rw [h, mul_zero])).symm
            · exact sub_eq_zero.mp ((mul_eq_zero.mp h121).resolve_left (mul_ne_zero hc_ne h))
          have e6 : cM (sL Φ 2) * q1 = cM (sR Φ 2) * q1 := by
            by_cases h : q2 = 0
            · rw [e2, h, mul_zero]; exact (e1.symm.trans (by rw [h, mul_zero])).symm
            · exact sub_eq_zero.mp ((mul_eq_zero.mp h212).resolve_left (mul_ne_zero hc_ne h))
          exact ⟨e1, e2, e3, e4, e5, e6⟩
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hcross
        let tv : ℂ := if q1 = 0 then cM (sL Φ 2) * q2⁻¹ else cM (sL Φ 1) * q1⁻¹
        have htv1 : cM (sL Φ 1) = tv * q1 ∧ cM (sL Φ 2) = tv * q2 ∧
            cM (sR Φ 1) = tv * q1 ∧ cM (sR Φ 2) = tv * q2 := by
          by_cases hq1 : q1 = 0
          · simp only [tv, hq1, ↓reduceIte]
            have hq2 : q2 ≠ 0 := hq_nz.resolve_left (not_not.mpr hq1)
            refine ⟨?_, (inv_mul_cancel_right₀ hq2 _).symm, ?_, ?_⟩
            · rw [mul_zero]; rw [hq1, mul_zero] at e1; exact (mul_eq_zero.mp e1).resolve_right hq2
            · rw [mul_zero]; rw [hq1, mul_zero] at e2; exact (mul_eq_zero.mp e2.symm).resolve_right hq2
            · rw [inv_mul_cancel_right₀ hq2]; exact mul_right_cancel₀ hq2 e4.symm
          · simp only [tv, hq1, ↓reduceIte]
            refine ⟨(inv_mul_cancel_right₀ hq1 _).symm, ?_, ?_, ?_⟩
            · apply mul_right_cancel₀ hq1
              rw [mul_right_comm _ q2 q1, inv_mul_cancel_right₀ hq1]
              exact e6.trans e1.symm
            · rw [inv_mul_cancel_right₀ hq1]; exact mul_right_cancel₀ hq1 e3.symm
            · apply mul_right_cancel₀ hq1
              rw [mul_right_comm _ q2 q1, inv_mul_cancel_right₀ hq1]
              exact e1.symm
        obtain ⟨hd1, hd2, hδ1, hδ2⟩ := htv1
        have heqC : q1 * (tv * m02 - cM (sR Φ 0) * c * q2) = 0 := by
          linear_combination hL1.2.1.symm - hR0.2.2.2.2.1.symm - m02 * hd1 + cM (sR Φ 0) * hm21'
        have heqD : q2 * (tv * m02 - cM (sR Φ 0) * c * q2) = 0 := by
          linear_combination hL2.2.1.symm - hR0.2.2.2.2.2.symm - m02 * hd2 + cM (sR Φ 0) * hm22'
        have hCD : tv * m02 = cM (sR Φ 0) * c * q2 := sub_eq_zero.mp (by
          rcases hq_nz with h | h
          · exact (mul_eq_zero.mp heqC).resolve_left h
          · exact (mul_eq_zero.mp heqD).resolve_left h)
        have hB : cM (sR Φ 0) * (m02 - c * q1 * q2) + tv * q2 * m01 = 0 := by
          linear_combination -hR0.2.1 + hR0.2.2.2.1 - hL2.1 - m01 * hd2 + cM (sR Φ 0) * hm12'
        have hA : Φ.val ![0, 0, 0] + cM (sR Φ 0) * (m01 - c * q1 * q1) + tv * q1 * m01 = 0 := by
          linear_combination -hR0.1 - hL1.1 + hR0.2.2.1 - m01 * hd1 + cM (sR Φ 0) * hm11'
        exact ⟨tv, hd1, hd2, hδ1, hδ2, hCD, hB, hA⟩
      -- Now split on `m02`!
      by_cases hm02 : m02 ≠ 0
      · -- `m02 ≠ 0`: `cLast(1, 0, t)` is INJECTIVE for suitable `t`, contradicting `hboth2`!
        exfalso
        let coeff0 : ℂ := c * q1 * q1 - m01 - c * q1 * q2 * m01 * m02⁻¹
        let t : ℂ := if coeff0 = 0 then 1 else 0
        have hcoeff_ne : coeff0 + t * m02 ≠ 0 := by
          by_cases h0 : coeff0 = 0
          · simp only [t, h0, ↓reduceIte, zero_add, one_mul]; exact hm02
          · simp only [t, h0, ↓reduceIte, zero_mul, add_zero]; exact h0
        let zt : Qudit 3 := fun i => if i = 0 then 1 else if i = 2 then t else 0
        obtain ⟨Φ, hΦmem, hΦne, hcL0⟩ := hboth2.2 zt
        let Φ' : GroundSpace1DOpenQ h2 3 := ⟨Φ, hΦmem⟩
        obtain ⟨tv, hd1, hd2, hδ1, hδ2, hCD, _, hA⟩ := htv_rel Φ'
        have hL0 := hcM_L Φ' 0; have hL2 := hcM_L Φ' 2
        have hR0 := hcM_R Φ' 0; have hR1 := hcM_R Φ' 1; have hR2 := hcM_R Φ' 2
        have hc00 := congr_fun hcL0 (0, 0)
        have hc10 := congr_fun hcL0 (1, 0)
        have hc20 := congr_fun hcL0 (2, 0)
        simp only [Fin.sum_univ_three, zt, Fin.reduceEq, ↓reduceIte,
          one_mul, zero_mul, add_zero, Pi.zero_apply] at hc00 hc10 hc20
        have htv_eq : tv = cM (sR Φ' 0) * c * q2 * m02⁻¹ := by
          apply mul_right_cancel₀ hm02; field_simp [hm02]; linear_combination hCD
        have hδ0 : cM (sR Φ' 0) = 0 := by
          have hmul : cM (sR Φ' 0) * (coeff0 + t * m02) = 0 := by
            dsimp [coeff0]
            have h000 : Φ'.val ![0, 0, 0] = cM (sR Φ' 0) * coeff0 := by
              dsimp [coeff0]; rw [htv_eq] at hA; linear_combination hA
            linear_combination hc00 - h000 - t * hR0.2.1
          exact (mul_eq_zero.mp hmul).resolve_right hcoeff_ne
        have htv0 : tv = 0 := by rw [htv_eq, hδ0, zero_mul, zero_mul, zero_mul]
        rw [htv0, zero_mul] at hd1 hd2 hδ1 hδ2
        have h000 : Φ'.val ![0, 0, 0] = 0 := by rw [hδ0, htv0] at hA; linear_combination hA
        have h100 : Φ'.val ![1, 0, 0] = 0 := by linear_combination hc10 - t * (hR1.2.1 + m02 * hδ1)
        have h200 : Φ'.val ![2, 0, 0] = 0 := by linear_combination hc20 - t * (hR2.2.1 + m02 * hδ2)
        have hd0 : cM (sL Φ' 0) = 0 := by
          rcases hq_nz with hq1 | hq2
          · have hc11 := congr_fun hcL0 (1, 1)
            simp only [Fin.sum_univ_three, zt, Fin.reduceEq, ↓reduceIte,
              one_mul, zero_mul, add_zero, Pi.zero_apply] at hc11
            have hmul : cM (sL Φ' 0) * (c * q1 * q1) = 0 := by
              linear_combination hc11 - hL0.2.2.1 - t * hL2.2.2.1 - (t * m11) * hd2 - cM (sL Φ' 0) * hm11'
            exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (mul_ne_zero hc_ne hq1) hq1)
          · have hc22 := congr_fun hcL0 (2, 2)
            simp only [Fin.sum_univ_three, zt, Fin.reduceEq, ↓reduceIte,
              one_mul, zero_mul, add_zero, Pi.zero_apply] at hc22
            have hmul : cM (sL Φ' 0) * (c * q2 * q2) = 0 := by
              linear_combination hc22 - hL0.2.2.2.2.2 - t * hL2.2.2.2.2.2 - (t * m22) * hd2 - cM (sL Φ' 0) * hm22'
            exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (mul_ne_zero hc_ne hq2) hq2)
        exact hΦne (congr_arg Subtype.val (hzero_of_coords Φ' h100 h200 h000 hd0 hd1 hd2 hδ0 hδ1 hδ2))
      · -- `m02 = 0`!
        push Not at hm02
        by_cases hq2 : q2 ≠ 0
        · by_cases hm01 : m01 ≠ 0
          · exfalso; refine hno_dim3 fun Φ => ?_
            obtain ⟨tv, hd1, hd2, hδ1, hδ2, hCD, hB, hA⟩ := htv_rel Φ
            rw [hm02, mul_zero] at hCD
            have hδ0 : cM (sR Φ 0) = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp hCD.symm).resolve_right hq2)).resolve_right hc_ne
            rw [hδ0, zero_mul, zero_add] at hB
            have htv0 : tv = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp hB).resolve_right hm01)).resolve_right hq2
            rw [htv0, zero_mul] at hd1 hd2 hδ1 hδ2
            have h000 : Φ.val ![0, 0, 0] = 0 := by rw [hδ0, htv0] at hA; linear_combination hA
            exact ⟨h000, hd1, hd2, hδ0, hδ1, hδ2⟩
          · -- `m01 = m02 = 0`: `M = c * ((0, q1, q2) ⊗ (0, q1, q2))` → product state!
            push Not at hm01
            let qv : Qudit 3 := ![0, q1, q2]
            have hqv_ne : qv ≠ 0 := fun h0 => hq2 (congr_fun h0 2)
            have hten : tensorVecQ qv qv ∈ opKerQ h2 := by
              have heq : tensorVecQ qv qv = c⁻¹ • M := by
                have hq0 : qv 0 = 0 := rfl
                have hq1' : qv 1 = q1 := rfl
                have hq2' : qv 2 = q2 := rfl
                ext ⟨a, b⟩
                rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
                rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
                  simp only [tensorVecQ, Pi.smul_apply, smul_eq_mul, hq0, hq1', hq2']
                · rw [hM00]; ring
                · change 0 * q1 = c⁻¹ * m01; rw [hm01]; ring
                · change 0 * q2 = c⁻¹ * m02; rw [hm02]; ring
                · rw [hM10]; ring
                · change q1 * q1 = c⁻¹ * m11; rw [hm11']; field_simp [hc_ne]
                · change q1 * q2 = c⁻¹ * m12; rw [hm12']; field_simp [hc_ne]
                · rw [hM20]; ring
                · change q2 * q1 = c⁻¹ * m21; rw [hm21']; field_simp [hc_ne]
                · change q2 * q2 = c⁻¹ * m22; rw [hm22']; field_simp [hc_ne]
              rw [heq]; exact (opKerQ h2).smul_mem _ hM_mem
            exact (prodStateQ_ff_all_geometries h2 ⟨qv, hqv_ne, hten⟩).1
        · -- `m02 = 0` AND `q2 = 0`: `E10, E00_01, M ∈ opKerQ h2 ⊓ tensorSubspace S S` (`S = span{e₀, e₁}`) → Qubit-3!
          push Not at hq2
          let S : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single 0 (1 : ℂ), Pi.single 1 1}
          have hdimS : Module.finrank ℂ S = 2 := by
            have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)] := by
              rw [Fintype.linearIndependent_iff]; intro d hd i; fin_cases i
              · simpa [Fin.sum_univ_two] using congr_fun hd 0
              · simpa [Fin.sum_univ_two] using congr_fun hd 1
            have hsp : S = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)]) := by
              dsimp only [S]; congr 1; exact range_vec2 _ _
            rw [hsp, finrank_span_eq_card hli]; simp
          have hmemS : ∀ v : Qudit 3, v 2 = 0 → v ∈ S := fun v hv2 => by
            rw [Submodule.mem_span_pair]; refine ⟨v 0, v 1, ?_⟩
            ext i; fin_cases i <;> simp [hv2]
          have h3_in : Submodule.span ℂ {E10, E00_01, M} ≤ opKerQ h2 ⊓ tensorSubspace S S := by
            rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
            · exact ⟨h10_2, (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun b => hmemS _ (by simp [E10]), fun a => hmemS _ (by simp [E10])⟩⟩
            · exact ⟨h00_01_2, (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun b => hmemS _ (by simp [E00_01]), fun a => hmemS _ (by simp [E00_01])⟩⟩
            · refine ⟨hM_mem, (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun b => hmemS _ ?_, fun a => hmemS _ ?_⟩⟩
              · fin_cases b
                · exact hM20
                · change m21 = 0; rw [hm21', hq2]; ring
                · change m22 = 0; rw [hm22', hq2]; ring
              · fin_cases a
                · exact hm02
                · change m12 = 0; rw [hm12', hq2]; ring
                · change m22 = 0; rw [hm22', hq2]; ring
          have hli_3 : LinearIndependent ℂ ![E10, E00_01, M] := by
            rw [Fintype.linearIndependent_iff]; intro d hd
            have hd2 : d 2 = 0 := by
              by_contra hne
              apply hM_not
              have hMeq : M = (-(d 2)⁻¹ * d 0) • E10 + (-(d 2)⁻¹ * d 1) • E00_01 := by
                ext p; have hp := congr_fun hd p
                have hv0 : (![E10, E00_01, M] : Fin 3 → TwoQudit 3) 0 = E10 := rfl
                have hv1 : (![E10, E00_01, M] : Fin 3 → TwoQudit 3) 1 = E00_01 := rfl
                have hv2 : (![E10, E00_01, M] : Fin 3 → TwoQudit 3) 2 = M := rfl
                simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
                  hv0, hv1, hv2] at hp ⊢
                apply mul_left_cancel₀ hne
                calc d 2 * M p = -(d 0 * E10 p + d 1 * E00_01 p) := by linear_combination hp
                  _ = d 2 * (-(d 2)⁻¹ * d 0 * E10 p + -(d 2)⁻¹ * d 1 * E00_01 p) := by
                      rw [mul_add (d 2)]; simp only [← mul_assoc, mul_neg, mul_inv_cancel₀ hne]; ring
              rw [hMeq]; exact K3.add_mem (K3.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
                (K3.smul_mem _ (Submodule.subset_span (Or.inr (Or.inr rfl))))
            intro i; fin_cases i
            · simpa [Fin.sum_univ_three, hd2, E10, E00_01] using congr_fun hd (1, 0)
            · simpa [Fin.sum_univ_three, hd2, E10, E00_01] using congr_fun hd (0, 0)
            · exact hd2
          have hdim_ge3 : 3 ≤ Module.finrank ℂ ↥(opKerQ h2 ⊓ tensorSubspace S S) := by
            have hsp : Submodule.span ℂ {E10, E00_01, M} =
                Submodule.span ℂ (Set.range ![E10, E00_01, M]) := by
              congr 1; exact range_vec3 _ _ _
            have h1' := Submodule.finrank_mono h3_in
            rw [hsp, finrank_span_eq_card hli_3] at h1'; simpa using h1'
          exact (qubit_subspace_dimK_ge_three_imp_prodState h2 S hdimS hdim_ge3).2

/-- Helper (extracted from `x2_tensor_e0_w0_not_in_wr_ff`): `K₂ = span{E10, E20, E12, M}` contradicts `4 ≤ g₃ ∧ BothSing3`. -/
private lemma x2_tensor_e0_w0_h2_false (h2 : TwoQuditOp 3) (M : TwoQudit 3)
    (hdimK2 : Module.finrank ℂ (opKerQ h2) = 4)
    (hdim3_2 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h2 3))
    (hboth2 : BothSing3 h2)
    (h10_2 : (fun p : Fin 3 × Fin 3 => if p = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ h2)
    (h20_2 : (fun p : Fin 3 × Fin 3 => if p = (2, 0) then (1 : ℂ) else 0) ∈ opKerQ h2)
    (h12_2 : (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0) ∈ opKerQ h2)
    (hM_mem : M ∈ opKerQ h2)
    (hM00 : M (0, 0) = 0) (hM01 : M (0, 1) = 1) (hM02 : M (0, 2) = 0)
    (hm_nz : M (1, 1) ≠ 0 ∨ M (2, 1) ≠ 0 ∨ M (2, 2) ≠ 0) : False := by
  classical
  let E10 : TwoQudit 3 := fun p => if p = (1, 0) then 1 else 0
  let E20 : TwoQudit 3 := fun p => if p = (2, 0) then 1 else 0
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  let m11 := M (1, 1); let m21 := M (2, 1); let m22 := M (2, 2)
  have hli4 : LinearIndependent ℂ ![E10, E20, E12, M] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hv0 : (![E10, E20, E12, M] : Fin 4 → TwoQudit 3) 0 = E10 := rfl
    have hv1 : (![E10, E20, E12, M] : Fin 4 → TwoQudit 3) 1 = E20 := rfl
    have hv2 : (![E10, E20, E12, M] : Fin 4 → TwoQudit 3) 2 = E12 := rfl
    have hv3 : (![E10, E20, E12, M] : Fin 4 → TwoQudit 3) 3 = M := rfl
    have hc3 : c 3 = 0 := by
      simpa [Fin.sum_univ_four, hv0, hv1, hv2, hv3, E10, E20, E12, hM01] using congr_fun hc (0, 1)
    intro i; fin_cases i
    · simpa [Fin.sum_univ_four, hv0, hv1, hv2, hv3, hc3, E10, E20, E12] using congr_fun hc (1, 0)
    · simpa [Fin.sum_univ_four, hv0, hv1, hv2, hv3, hc3, E10, E20, E12] using congr_fun hc (2, 0)
    · simpa [Fin.sum_univ_four, hv0, hv1, hv2, hv3, hc3, E10, E20, E12] using congr_fun hc (1, 2)
    · exact hc3
  have hK2_eq : opKerQ h2 = Submodule.span ℂ {E10, E20, E12, M} := by
    have hle : Submodule.span ℂ {E10, E20, E12, M} ≤ opKerQ h2 := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl)
      · exact h10_2
      · exact h20_2
      · exact h12_2
      · exact hM_mem
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hsp : Submodule.span ℂ {E10, E20, E12, M} = Submodule.span ℂ (Set.range ![E10, E20, E12, M]) := by
      congr 1; exact range_vec4 _ _ _ _
    rw [hsp, finrank_span_eq_card hli4, hdimK2]; simp
  have hrel : ∀ X ∈ opKerQ h2,
      X (0, 0) = 0 ∧ X (0, 2) = 0 ∧ X (1, 1) = X (0, 1) * m11 ∧
      X (2, 1) = X (0, 1) * m21 ∧ X (2, 2) = X (0, 1) * m22 := by
    intro X hX; rw [hK2_eq] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ (rfl | rfl | rfl | rfl)
      · simp [E10]
      · simp [E20]
      · simp [E12]
      · simp [hM00, hM01, hM02, m11, m21, m22]
    · simp
    · rintro _ _ _ _ ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
      exact ⟨by simp [a1, b1], by simp [a2, b2], by simp only [Pi.add_apply]; linear_combination a3 + b3,
        by simp only [Pi.add_apply]; linear_combination a4 + b4, by simp only [Pi.add_apply]; linear_combination a5 + b5⟩
    · rintro α _ _ ⟨a1, a2, a3, a4, a5⟩
      exact ⟨by simp [a1], by simp [a2], by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * a3,
        by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * a4, by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * a5⟩
  -- Extract ALL `G_3(h2)` constraints!
  have hG3 : ∀ Φ : GroundSpace1DOpenQ h2 3,
      Φ.val ![0, 1, 1] = 0 ∧
      Φ.val ![1, 0, 1] * m11 = 0 ∧ Φ.val ![2, 0, 1] * m11 = 0 ∧
      Φ.val ![2, 0, 1] * m21 = 0 ∧
      (Φ.val ![0, 1, 2] - Φ.val ![2, 0, 1]) * m22 = 0 ∧
      (Φ.val ![0, 1, 0] = 0 → Φ.val ![0, 1, 2] = 0 → Φ.val ![1, 2, 0] = 0 →
        Φ.val ![1, 0, 1] = 0 → Φ.val ![2, 0, 1] = 0 → Φ = 0) := fun Φ => by
    have hL := fun c => hrel (fun p => Φ.val ![p.1, p.2, c])
      (sliceSpanL3_le_opKerQ h2 (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩))
    have hR := fun a => hrel (fun p => Φ.val ![a, p.1, p.2])
      (sliceSpanR3_le_opKerQ h2 (Submodule.subset_span ⟨Φ.val, Φ.2, a, rfl⟩))
    have h011 : Φ.val ![0, 1, 1] = 0 := by
      have h1' := (hR 0).2.2.1; have h2' := (hL 1).1; rw [h2', zero_mul] at h1'; exact h1'
    refine ⟨h011, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -(hR 1).2.2.1 + (hL 1).2.2.1 + m11 * h011
    · linear_combination -(hR 2).2.2.1 + (hL 1).2.2.2.1 + m21 * h011
    · linear_combination -(hR 2).2.2.2.1 + (hL 1).2.2.2.2 + m22 * h011
    · linear_combination (hR 2).2.2.2.2 - (hL 2).2.2.2.2
    · intro hu0 hu2 hw0 hμ1 hμ2
      apply Subtype.ext; ext s
      have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
      rw [← hs]; change Φ.val ![s 0, s 1, s 2] = 0
      rcases (show s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 by omega) with h0 | h0 | h0 <;>
      rcases (show s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 by omega) with h1 | h1 | h1 <;>
      rcases (show s 2 = 0 ∨ s 2 = 1 ∨ s 2 = 2 by omega) with h2 | h2 | h2 <;>
      rw [h0, h1, h2] <;>
        first
        | exact hu0 | exact h011 | exact hu2 | exact hw0 | exact hμ1 | exact hμ2
        | exact (hL 0).1 | exact (hL 0).2.1 | exact (hL 1).1 | exact (hL 1).2.1
        | exact (hL 2).1 | exact (hL 2).2.1
        | exact (hR 1).1 | exact (hR 1).2.1 | exact (hR 2).1 | exact (hR 2).2.1
        | (rw [(hL 0).2.2.1, hu0, zero_mul])
        | (rw [(hL 1).2.2.1, h011, zero_mul])
        | (rw [(hL 1).2.2.2.1, h011, zero_mul])
        | (rw [(hL 1).2.2.2.2, h011, zero_mul])
        | (rw [(hL 2).2.2.1, hu2, zero_mul])
        | (rw [(hL 0).2.2.2.1, hu0, zero_mul])
        | (rw [(hL 2).2.2.2.1, hu2, zero_mul])
        | (rw [(hL 0).2.2.2.2, hu0, zero_mul])
        | (rw [(hL 2).2.2.2.2, hu2, zero_mul])
        | (rw [(hR 1).2.2.2.1, hμ1, zero_mul])
        | (rw [(hR 1).2.2.2.2, hμ1, zero_mul])
  by_cases hm11 : m11 ≠ 0
  · -- `m11 ≠ 0`: `μ₁ = μ₂ = 0` → `dim G_3 ≤ 3` contradiction!
    let π3 : GroundSpace1DOpenQ h2 3 →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun Φ => ![Φ.val ![0, 1, 0], Φ.val ![0, 1, 2], Φ.val ![1, 2, 0]],
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp,
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    have hinj : Function.Injective π3 := by
      rw [injective_iff_map_eq_zero]; intro Φ h0
      have hg := hG3 Φ
      exact hg.2.2.2.2.2 (congr_fun h0 0) (congr_fun h0 1) (congr_fun h0 2)
        ((mul_eq_zero.mp hg.2.1).resolve_right hm11) ((mul_eq_zero.mp hg.2.2.1).resolve_right hm11)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj; simp at hle; omega
  · push Not at hm11
    by_cases hm21_22 : m21 ≠ 0 ∧ m22 ≠ 0
    · -- `m21 ≠ 0 ∧ m22 ≠ 0`: `μ₂ = 0` and `u₂ = 0` → `dim G_3 ≤ 3` contradiction!
      let π3 : GroundSpace1DOpenQ h2 3 →ₗ[ℂ] (Fin 3 → ℂ) :=
        { toFun := fun Φ => ![Φ.val ![0, 1, 0], Φ.val ![1, 2, 0], Φ.val ![1, 0, 1]],
          map_add' := fun _ _ => by ext i; fin_cases i <;> simp,
          map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
      have hinj : Function.Injective π3 := by
        rw [injective_iff_map_eq_zero]; intro Φ h0
        have hg := hG3 Φ
        have hμ2 : Φ.val ![2, 0, 1] = 0 := (mul_eq_zero.mp hg.2.2.2.1).resolve_right hm21_22.1
        have hu2 : Φ.val ![0, 1, 2] = 0 := by
          have hsub := (mul_eq_zero.mp hg.2.2.2.2.1).resolve_right hm21_22.2
          linear_combination hsub + hμ2
        exact hg.2.2.2.2.2 (congr_fun h0 0) hu2 (congr_fun h0 1) (congr_fun h0 2) hμ2
      have hle := LinearMap.finrank_le_finrank_of_injective hinj; simp at hle; omega
    · -- `m11 = 0` and `(m21 = 0 ∨ m22 = 0)` with `(m21, m22) ≠ 0`: `cFirst(1, 1, 0)` IS INJECTIVE, contradicting `hboth2`!
      let z110 : Qudit 3 := fun i => if i = 2 then 0 else 1
      obtain ⟨Φ, hΦmem, hΦne, hcF0⟩ := hboth2.1 z110
      let Φ' : GroundSpace1DOpenQ h2 3 := ⟨Φ, hΦmem⟩
      have hg := hG3 Φ'
      have hL := fun c => hrel (fun p => Φ ![p.1, p.2, c])
        (sliceSpanL3_le_opKerQ h2 (Submodule.subset_span ⟨Φ, hΦmem, c, rfl⟩))
      have hc01 := congr_fun hcF0 (0, 1); have hc10 := congr_fun hcF0 (1, 0)
      have hc12 := congr_fun hcF0 (1, 2); have hc20 := congr_fun hcF0 (2, 0)
      simp [Fin.sum_univ_three, z110] at hc01 hc10 hc12 hc20
      have hμ1 : Φ ![1, 0, 1] = 0 := by linear_combination hc01 - (hL 1).1
      have hu0 : Φ ![0, 1, 0] = 0 := by
        have h110 : Φ ![1, 1, 0] = 0 := by rw [(hL 0).2.2.1, hm11, mul_zero]
        linear_combination hc10 - h110
      have hu2 : Φ ![0, 1, 2] = 0 := by
        have h112 : Φ ![1, 1, 2] = 0 := by rw [(hL 2).2.2.1, hm11, mul_zero]
        linear_combination hc12 - h112
      have hw0 : Φ ![1, 2, 0] = 0 := by linear_combination hc20 - (hL 0).2.1
      have hμ2 : Φ ![2, 0, 1] = 0 := by
        rcases hm_nz with h | h | h
        · exact absurd hm11 h
        · exact (mul_eq_zero.mp hg.2.2.2.1).resolve_right h
        · have hsub := (mul_eq_zero.mp hg.2.2.2.2.1).resolve_right h
          linear_combination -hsub + hu2
      exact hΦne (congr_arg Subtype.val (hg.2.2.2.2.2 hu0 hu2 hw0 hμ1 hμ2))

/-- Helper (extracted from `x2_tensor_e0_w0_ff`): `e₀ ∈ Wr ∧ r ∉ Wr` closure. -/
private lemma x2_tensor_e0_w0_not_in_wr_ff (h1 : TwoQuditOp 3)
    (hdimK' : Module.finrank ℂ (opKerQ h1) = 4)
    (hdim3' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h1 3))
    (hboth' : BothSing3 h1)
    (hX_e0 : ∀ x : Qudit 3, x 0 = 0 → tensorVecQ x (Pi.single 0 1) ∈ opKerQ h1)
    (hW0_bot : ∀ w : Qudit 3, tensorVecQ (Pi.single 0 1) w ∈ opKerQ h1 → w = 0)
    (M1 : TwoQudit 3) (hM1_mem : M1 ∈ opKerQ h1)
    (r : Qudit 3) (hr_eq : ∀ j : Fin 3, M1 (0, j) = r j)
    (hM1_r0 : r ≠ 0) (hr0_eq0 : r 0 = 0)
    (Wr : Submodule ℂ (Qudit 3))
    (hWr_mem : ∀ y ∈ Wr, tensorVecQ r y ∈ opKerQ h1)
    (hWr_ge2 : 2 ≤ Module.finrank ℂ Wr)
    (he0_in : Pi.single (0 : Fin 3) (1 : ℂ) ∈ Wr)
    (hr_in : r ∉ Wr) :
    ∀ L : ℕ, IsFF1DOpenQ h1 L := by
  let E10 : TwoQudit 3 := fun p => if p = (1, 0) then 1 else 0
  let E20 : TwoQudit 3 := fun p => if p = (2, 0) then 1 else 0
  have hex_y2 : ∃ y ∈ Wr, y ∉ Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ)} := by
    by_contra hall; push Not at hall
    have hle : Wr ≤ Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ)} := fun y hy => hall y hy
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton (fun h0 => by have := congr_fun h0 0; simp at this)] at this; omega
  rcases hex_y2 with ⟨y₀, hy₀W, hy₀_not⟩
  let y₂ : Qudit 3 := y₀ - y₀ 0 • Pi.single 0 1
  have hy₂W : y₂ ∈ Wr := Wr.sub_mem hy₀W (Wr.smul_mem _ he0_in)
  have hy₂0 : y₂ 0 = 0 := by simp [y₂]
  have hy₂_ne : y₂ ≠ 0 := fun h0 => hy₀_not (by
    rw [Submodule.mem_span_singleton]; refine ⟨y₀ 0, ?_⟩
    ext i; have hi := congr_fun h0 i
    simp only [y₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination -hi)
  have hli3 : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), r, y₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 : c 0 = 0 := by simpa [Fin.sum_univ_three, hr0_eq0, hy₂0] using congr_fun hc 0
    have hc1 : c 1 = 0 := by
      by_contra h1ne
      apply hr_in
      have hreq : r = (-(c 1)⁻¹ * c 2) • y₂ := by
        ext i; have hi := congr_fun hc i
        have hv1 : (![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), r, y₂] 1) = r := rfl
        have hv2 : (![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), r, y₂] 2) = y₂ := rfl
        simp only [Fin.sum_univ_three, hc0, zero_smul, zero_add, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, hv1, hv2] at hi ⊢
        apply mul_left_cancel₀ h1ne; field_simp [h1ne]; linear_combination hi
      rw [hreq]; exact Wr.smul_mem _ hy₂W
    have hc2 : c 2 = 0 := by
      have hv2 : (![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), r, y₂] 2) = y₂ := rfl
      simp only [Fin.sum_univ_three, hc0, hc1, zero_smul, zero_add, hv2] at hc
      exact (smul_eq_zero.mp hc).resolve_right hy₂_ne
    intro i; fin_cases i <;> assumption
  let E' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), r, y₂] j) i
  have hE' : IsUnit E'.det := isUnit_det_of_cols_li _ _ _ hli3
  suffices hff2 : ∀ L : ℕ, IsFF1DOpenQ (localBasisOp3 h1 E') L by
    intro L; exact (isFF1DOpenQ_localBasisOp3_iff h1 E' hE' L).mp (hff2 L)
  have hdimK2 : Module.finrank ℂ (opKerQ (localBasisOp3 h1 E')) = 4 := by
    rw [finrank_opKerQ_localBasisOp3 h1 E' hE', hdimK']
  have hdim3_2 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (localBasisOp3 h1 E') 3) := by
    rw [finrank_gs_localBasisOp3 h1 E' hE' 3]; exact hdim3'
  have hboth2 : BothSing3 (localBasisOp3 h1 E') := bothSing3_localBasisOp3 E' hE' hboth'
  have hE'_col : ∀ j : Fin 3, E' *ᵥ Pi.single j 1 = ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), r, y₂] j := fun j => by
    ext i; simp [E', Matrix.mulVec, dotProduct, Pi.single_apply]
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  have h10_2 : E10 ∈ opKerQ (localBasisOp3 h1 E') := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have hten : E10 = tensorVecQ (Pi.single 1 1) (Pi.single 0 1) := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E10, tensorVecQ]
    rw [hten, localBasisE2_tensorVec, hE'_col 1, hE'_col 0]; exact hX_e0 r hr0_eq0
  have h20_2 : E20 ∈ opKerQ (localBasisOp3 h1 E') := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have hten : E20 = tensorVecQ (Pi.single 2 1) (Pi.single 0 1) := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E20, tensorVecQ]
    rw [hten, localBasisE2_tensorVec, hE'_col 2, hE'_col 0]; exact hX_e0 y₂ hy₂0
  have h12_2 : E12 ∈ opKerQ (localBasisOp3 h1 E') := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have hten : E12 = tensorVecQ (Pi.single 1 1) (Pi.single 2 1) := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E12, tensorVecQ]
    rw [hten, localBasisE2_tensorVec, hE'_col 1, hE'_col 2]; exact hWr_mem y₂ hy₂W
  -- Also `M' := localBasisE2 E'⁻¹ *ᵥ M1 ∈ opKerQ h2` has `row0(M') = E'⁻¹ *ᵥ r = e₁`!
  let M'0 : TwoQudit 3 := localBasisE2 E'⁻¹ *ᵥ M1
  have hM'0_mem : M'0 ∈ opKerQ (localBasisOp3 h1 E') := by
    rw [mem_opKerQ_localBasisOp3_iff, Matrix.mulVec_mulVec, localBasisE2_mul_inv E' hE', Matrix.one_mulVec]
    exact hM1_mem
  have hM'0_row0 : ∀ b : Fin 3, M'0 (0, b) = if b = 1 then 1 else 0 := by
    -- `(localBasisE2 E' *ᵥ M'0)(0, j) = (E' *ᵥ row0(M'0)) j = M1(0, j) = r j = (E' *ᵥ e₁) j`!
    have heq : E' *ᵥ (fun b => M'0 (0, b)) = E' *ᵥ Pi.single 1 1 := by
      rw [hE'_col 1]; ext j
      change (E' *ᵥ fun b => M'0 (0, b)) j = r j
      have h1' : (localBasisE2 E' *ᵥ M'0) (0, j) = M1 (0, j) := by
        rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv E' hE', Matrix.one_mulVec]
      rw [← hr_eq j, ← h1']
      simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply, Fintype.sum_prod_type]
      have hE0 : ∀ k : Fin 3, E' 0 k = if k = 0 then 1 else 0 := fun k => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · change (Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3) 0 = 1; simp
        · change r 0 = 0; exact hr0_eq0
        · change y₂ 0 = 0; exact hy₂0
      simp_rw [hE0]
      symm
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp only [ite_true, one_mul]
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hinv := congr_arg (E'⁻¹ *ᵥ ·) heq
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE', Matrix.one_mulVec] at hinv
    intro b; simpa [Pi.single_apply] using congr_fun hinv b
  -- Subtract `E10, E20, E12` from `M'0` to get `M` with `M(0,·)=(0,1,0), M(1,0)=M(2,0)=M(1,2)=0`!
  let M : TwoQudit 3 := M'0 - M'0 (1, 0) • E10 - M'0 (2, 0) • E20 - M'0 (1, 2) • E12
  have hM_mem : M ∈ opKerQ (localBasisOp3 h1 E') :=
    (opKerQ _).sub_mem ((opKerQ _).sub_mem ((opKerQ _).sub_mem hM'0_mem
      ((opKerQ _).smul_mem _ h10_2)) ((opKerQ _).smul_mem _ h20_2)) ((opKerQ _).smul_mem _ h12_2)
  have hM00 : M (0, 0) = 0 := by simp [M, E10, E20, E12, hM'0_row0 0]
  have hM01 : M (0, 1) = 1 := by simp [M, E10, E20, E12, hM'0_row0 1]
  have hM02 : M (0, 2) = 0 := by simp [M, E10, E20, E12, hM'0_row0 2]
  have hM10 : M (1, 0) = 0 := by simp [M, E10, E20, E12]
  have hM20 : M (2, 0) = 0 := by simp [M, E10, E20, E12]
  have hM12 : M (1, 2) = 0 := by simp [M, E10, E20, E12]
  let m11 := M (1, 1); let m21 := M (2, 1); let m22 := M (2, 2)
  -- `(m11, m21, m22) ≠ (0, 0, 0)` since `dim W₀ = 0`!
  have hm_nz : m11 ≠ 0 ∨ m21 ≠ 0 ∨ m22 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h11, h21, h22⟩
    have hM_ten : M = tensorVecQ (Pi.single 0 1) (Pi.single 1 1) := by
      dsimp only [m11, m21, m22] at h11 h21 h22
      ext ⟨a, b⟩
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
        simp [tensorVecQ, hM00, hM01, hM02, hM10, hM20, hM12, h11, h21, h22]
    have hmem1 : tensorVecQ (Pi.single 0 1) r ∈ opKerQ h1 := by
      have h1' := (mem_opKerQ_localBasisOp3_iff h1 E' M).mp hM_mem
      rwa [hM_ten, localBasisE2_tensorVec, hE'_col 0, hE'_col 1] at h1'
    exact hM1_r0 (hW0_bot r hmem1)
  -- Now work with `h2 := localBasisOp3 h1 E'` where `K₂ = span{E10, E20, E12, M}`!
  exact (x2_tensor_e0_w0_h2_false (localBasisOp3 h1 E') M hdimK2 hdim3_2 hboth2
    h10_2 h20_2 h12_2 hM_mem hM00 hM01 hM02 hm_nz).elim

/-- Helper (extracted from `x2_tensor_e0_w0_ff`): `2 ≤ dim Wr` closure. -/
private lemma x2_tensor_e0_w0_wr_ge2_ff (h1 : TwoQuditOp 3)
    (hdimK' : Module.finrank ℂ (opKerQ h1) = 4)
    (hdim3' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h1 3))
    (hboth' : BothSing3 h1)
    (hE10' : (fun p : Fin 3 × Fin 3 => if p = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ h1)
    (hE20' : (fun p : Fin 3 × Fin 3 => if p = (2, 0) then (1 : ℂ) else 0) ∈ opKerQ h1)
    (hX_e0 : ∀ x : Qudit 3, x 0 = 0 → tensorVecQ x (Pi.single 0 1) ∈ opKerQ h1)
    (hW0_bot : ∀ w : Qudit 3, tensorVecQ (Pi.single 0 1) w ∈ opKerQ h1 → w = 0)
    (M1 : TwoQudit 3) (hM1_mem : M1 ∈ opKerQ h1)
    (r : Qudit 3) (hr_eq : ∀ j : Fin 3, M1 (0, j) = r j)
    (hM1_r0 : r ≠ 0)
    (hrow0_sp : ∀ X ∈ opKerQ h1, X (1, 0) = 0 → X (2, 0) = 0 → (fun b => X (0, b)) ∈ Submodule.span ℂ {r})
    (Wr : Submodule ℂ (Qudit 3))
    (hWr_mem : ∀ y ∈ Wr, tensorVecQ r y ∈ opKerQ h1)
    (hWr_ge2 : 2 ≤ Module.finrank ℂ Wr) :
    ∀ L : ℕ, IsFF1DOpenQ h1 L := by
  let E10 : TwoQudit 3 := fun p => if p = (1, 0) then 1 else 0
  let E20 : TwoQudit 3 := fun p => if p = (2, 0) then 1 else 0
  have hr0_eq0 : r 0 = 0 := by
    by_contra hr0_ne
    have hle : Wr ≤ Submodule.span ℂ {r} := fun y hy => by
      let Xc : TwoQudit 3 := tensorVecQ r y - (r 1 * y 0) • E10 - (r 2 * y 0) • E20
      have hXc_mem : Xc ∈ opKerQ h1 :=
        (opKerQ h1).sub_mem ((opKerQ h1).sub_mem (hWr_mem y hy) ((opKerQ h1).smul_mem _ hE10')) ((opKerQ h1).smul_mem _ hE20')
      have hmem_rg : (fun b => Xc (0, b)) ∈ Submodule.span ℂ {r} :=
        hrow0_sp Xc hXc_mem (by simp [Xc, tensorVecQ, E10, E20]) (by simp [Xc, tensorVecQ, E10, E20])
      have heq : (fun b => Xc (0, b)) = r 0 • y := by ext b; simp [Xc, tensorVecQ, E10, E20]
      rw [heq] at hmem_rg
      have hy_eq : y = (r 0)⁻¹ • (r 0 • y) := by rw [smul_smul, inv_mul_cancel₀ hr0_ne, one_smul]
      rw [hy_eq]; exact (Submodule.span ℂ {r}).smul_mem _ hmem_rg
    have hfin := Submodule.finrank_mono hle
    rw [finrank_span_singleton hM1_r0] at hfin; omega
  -- Check `r ∈ Wr` → `r ⊗ r ∈ opKerQ h1` (product state)!
  by_cases hr_in : r ∈ Wr
  · exact (prodStateQ_ff_all_geometries h1 ⟨r, hM1_r0, hWr_mem r hr_in⟩).1
  -- Check `e₀ ∉ Wr` → `Wr ⊓ span{e₀, r}` contains `e₀ + a r` (`a ≠ 0`) ⇒ `r ⊗ r ∈ opKerQ h1`!
  by_cases he0_in : Pi.single (0 : Fin 3) (1 : ℂ) ∉ Wr
  · let e0 : Qudit 3 := Pi.single (0 : Fin 3) (1 : ℂ)
    let Sp0r : Submodule ℂ (Qudit 3) := Submodule.span ℂ {e0, r}
    have hli0r : LinearIndependent ℂ ![e0, r] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc0 : c 0 = 0 := by
        simpa [e0, Fin.sum_univ_two, hr0_eq0] using congr_fun hc 0
      have hc1 : c 1 = 0 := by
        simp only [Fin.sum_univ_two, hc0, zero_smul, zero_add, Matrix.cons_val_one] at hc
        exact (smul_eq_zero.mp hc).resolve_right hM1_r0
      intro i; fin_cases i <;> assumption
    have hdim0r : Module.finrank ℂ Sp0r = 2 := by
      have hsp : Sp0r = Submodule.span ℂ (Set.range ![e0, r]) := by
        dsimp only [Sp0r]; congr 1; exact range_vec2 _ _
      rw [hsp, finrank_span_eq_card hli0r]; simp
    have hinter : 0 < Module.finrank ℂ ↥(Wr ⊓ Sp0r) := by
      have h1' := Submodule.finrank_sup_add_finrank_inf_eq Wr Sp0r
      have h2' : Module.finrank ℂ ↥(Wr ⊔ Sp0r) ≤ 3 := by
        have := Submodule.finrank_le (Wr ⊔ Sp0r); simp at this; exact this
      omega
    rw [Module.finrank_pos_iff] at hinter
    obtain ⟨⟨y, hy⟩, hy_ne⟩ := exists_ne (0 : ↥(Wr ⊓ Sp0r))
    have hyW : y ∈ Wr := hy.1
    have hyS : y ∈ Submodule.span ℂ {e0, r} := hy.2
    rw [Submodule.mem_span_pair] at hyS
    rcases hyS with ⟨a, b, rfl⟩
    have hb_ne : b ≠ 0 := fun hb0 => by
      have ha_ne : a ≠ 0 := fun ha0 => hy_ne (Subtype.ext (by simp [ha0, hb0]))
      rw [hb0, zero_smul, add_zero] at hyW
      exact he0_in (by
        have : e0 = a⁻¹ • (a • e0) := by
          rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
        rw [show (Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3) = e0 from rfl, this]
        exact Wr.smul_mem _ hyW)
    have hrr : tensorVecQ r r ∈ opKerQ h1 := by
      have heq : tensorVecQ r r = b⁻¹ • (tensorVecQ r (a • e0 + b • r) - a • tensorVecQ r e0) := by
        ext ⟨i, j⟩; simp [tensorVecQ]; field_simp [hb_ne]; ring
      rw [heq]; exact (opKerQ h1).smul_mem _ ((opKerQ h1).sub_mem (hWr_mem _ hyW) ((opKerQ h1).smul_mem _ (hX_e0 r hr0_eq0)))
    exact (prodStateQ_ff_all_geometries h1 ⟨r, hM1_r0, hrr⟩).1
  · push Not at he0_in
    exact x2_tensor_e0_w0_not_in_wr_ff h1 hdimK' hdim3' hboth' hX_e0 hW0_bot
      M1 hM1_mem r hr_eq hM1_r0 hr0_eq0 Wr hWr_mem hWr_ge2 he0_in hr_in

/-- Helper (extracted from `x2_tensor_e0_ff`): `dim W₀ = 0` closure after basis normalization `E10, E20 ∈ K₁`. -/
private lemma x2_tensor_e0_w0_ff (h1 : TwoQuditOp 3)
    (hdimK' : Module.finrank ℂ (opKerQ h1) = 4)
    (hdim3' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h1 3))
    (h5' : IsFF1DOpenQ h1 5)
    (hboth' : BothSing3 h1)
    (hE10' : (fun p : Fin 3 × Fin 3 => if p = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ h1)
    (hE20' : (fun p : Fin 3 × Fin 3 => if p = (2, 0) then (1 : ℂ) else 0) ∈ opKerQ h1)
    (hX_e0 : ∀ x : Qudit 3, x 0 = 0 → tensorVecQ x (Pi.single 0 1) ∈ opKerQ h1)
    (hW0_bot : ∀ w : Qudit 3, tensorVecQ (Pi.single 0 1) w ∈ opKerQ h1 → w = 0) :
    ∀ L : ℕ, IsFF1DOpenQ h1 L := by
  classical
  let E10 : TwoQudit 3 := fun p => if p = (1, 0) then 1 else 0
  let E20 : TwoQudit 3 := fun p => if p = (2, 0) then 1 else 0
  -- Complete `{E10, E20}` to a basis `{E10, E20, M1, M2}` of `opKerQ h1` with `M_k(1,0) = M_k(2,0) = 0`!
  let K2 : Submodule ℂ (TwoQudit 3) := Submodule.span ℂ {E10, E20}
  have hK2_le : K2 ≤ opKerQ h1 := by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  have hli12 : LinearIndependent ℂ ![E10, E20] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [Fin.sum_univ_two, E10, E20] using congr_fun hc (1, 0)
    · simpa [Fin.sum_univ_two, E10, E20] using congr_fun hc (2, 0)
  have hdimK2 : Module.finrank ℂ K2 = 2 := by
    have hsp : K2 = Submodule.span ℂ (Set.range ![E10, E20]) := by
      dsimp only [K2]; congr 1; exact range_vec2 _ _
    rw [hsp, finrank_span_eq_card hli12]; simp
  -- Complement `Kcomp := { M ∈ opKerQ h1 : M(1,0) = 0 ∧ M(2,0) = 0 }` has dim 2!
  let Kcomp : Submodule ℂ (TwoQudit 3) :=
    opKerQ h1 ⊓ LinearMap.ker (LinearMap.proj (1, 0) : TwoQudit 3 →ₗ[ℂ] ℂ) ⊓
      LinearMap.ker (LinearMap.proj (2, 0) : TwoQudit 3 →ₗ[ℂ] ℂ)
  have hdim_comp : Module.finrank ℂ Kcomp = 2 := by
    let proj1020 : opKerQ h1 →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun M => ![M.val (1, 0), M.val (2, 0)],
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp,
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    have hsurj : Function.Surjective proj1020 := fun v =>
      ⟨⟨v 0 • E10 + v 1 • E20, (opKerQ h1).add_mem ((opKerQ h1).smul_mem _ hE10') ((opKerQ h1).smul_mem _ hE20')⟩,
        by ext i; fin_cases i <;> simp [proj1020, E10, E20]⟩
    have hrk : Module.finrank ℂ (LinearMap.range proj1020) = 2 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]; simp
    have hker_dim : Module.finrank ℂ (LinearMap.ker proj1020) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker proj1020; omega
    let eC : LinearMap.ker proj1020 ≃ₗ[ℂ] Kcomp :=
      { toFun := fun M => ⟨M.val.val, ⟨⟨M.val.2, congr_fun M.2 0⟩, congr_fun M.2 1⟩⟩
        invFun := fun M => ⟨⟨M.val, M.2.1.1⟩, by ext i; fin_cases i; exact M.2.1.2; exact M.2.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rw [← eC.finrank_eq, hker_dim]
  -- Row-0 map `row0 : Kcomp → Qudit 3` (`M ↦ fun b => M (0, b)`)!
  let row0 : Kcomp →ₗ[ℂ] Qudit 3 :=
    { toFun := fun M b => M.val (0, b),
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hdim_r0_le : Module.finrank ℂ (LinearMap.range row0) ≤ 2 := by
    have := LinearMap.finrank_range_add_finrank_ker row0; omega
  by_cases hr0_0 : Module.finrank ℂ (LinearMap.range row0) = 0
  · -- Subcase C0 (`row0 = 0`): `opKerQ h1 ≤ tensorSubspace (span{e₁, e₂}) ⊤` → `subspace_row_supp_le_two_ff`!
    let S12 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single 1 (1 : ℂ), Pi.single 2 1}
    have hdimS12 : Module.finrank ℂ S12 = 2 := by
      have hli : LinearIndependent ℂ ![(Pi.single (1 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
        · simpa [Fin.sum_univ_two] using congr_fun hc 1
        · simpa [Fin.sum_univ_two] using congr_fun hc 2
      have hsp : S12 = Submodule.span ℂ (Set.range ![(Pi.single (1 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)]) := by
        dsimp only [S12]; congr 1; exact range_vec2 _ _
      rw [hsp, finrank_span_eq_card hli]; simp
    have hsub : opKerQ h1 ≤ tensorSubspace S12 ⊤ := by
      intro M hM
      rw [mem_tensorSubspace_iff_slices]
      refine ⟨fun b => ?_, fun _ => Submodule.mem_top⟩
      have hMc : M - M (1, 0) • E10 - M (2, 0) • E20 ∈ Kcomp :=
        ⟨⟨(opKerQ h1).sub_mem ((opKerQ h1).sub_mem hM ((opKerQ h1).smul_mem _ hE10')) ((opKerQ h1).smul_mem _ hE20'),
          by simp [E10, E20]⟩, by simp [E10, E20]⟩
      have hr0_bot : LinearMap.range row0 = ⊥ := Submodule.finrank_eq_zero.mp hr0_0
      have h0 : row0 ⟨_, hMc⟩ = 0 := by
        have hm : row0 ⟨_, hMc⟩ ∈ LinearMap.range row0 := ⟨⟨_, hMc⟩, rfl⟩
        rwa [hr0_bot, Submodule.mem_bot] at hm
      have hM0b : M (0, b) = 0 := by
        have := congr_fun h0 b; simpa [row0, E10, E20] using this
      rw [Submodule.mem_span_pair]; refine ⟨M (1, b), M (2, b), ?_⟩
      ext a; fin_cases a <;> simp [hM0b]
    exact subspace_row_supp_le_two_ff h1 S12 hdimS12 hsub h5'
  · by_cases hr0_2 : Module.finrank ℂ (LinearMap.range row0) = 2
    · -- Subcase C2 (`dim row0 = 2`): `cFirst(e₀)` is INJECTIVE on `G_3(h1)`, contradicting `hboth'`!
      exfalso
      have hrow0_inj : Function.Injective row0 := by
        rw [← LinearMap.ker_eq_bot]; apply Submodule.finrank_eq_zero.mp
        have := LinearMap.finrank_range_add_finrank_ker row0; omega
      obtain ⟨Φ, hΦmem, hΦne, hcF0⟩ := hboth'.1 (Pi.single 0 1)
      have h0bc : ∀ b c : Fin 3, Φ ![0, b, c] = 0 := fun b c => by
        have := congr_fun hcF0 (b, c)
        simpa [Fin.sum_univ_three] using this
      -- For every `c`, `sL c - Φ(1,0,c) E10 - Φ(2,0,c) E20 ∈ Kcomp` has `row0 = 0`, hence `= 0`!
      have hsL_zero : ∀ c : Fin 3, ∀ a b : Fin 3, (a, b) ≠ (1, 0) → (a, b) ≠ (2, 0) → Φ ![a, b, c] = 0 := by
        intro c a b h1' h2'
        have hsLc : (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) ∈ opKerQ h1 :=
          sliceSpanL3_le_opKerQ h1 (Submodule.subset_span ⟨Φ, hΦmem, c, rfl⟩)
        let X : TwoQudit 3 := (fun p => Φ ![p.1, p.2, c]) - Φ ![1, 0, c] • E10 - Φ ![2, 0, c] • E20
        have hXc : X ∈ Kcomp := ⟨⟨(opKerQ h1).sub_mem ((opKerQ h1).sub_mem hsLc ((opKerQ h1).smul_mem _ hE10'))
          ((opKerQ h1).smul_mem _ hE20'), by simp [X, E10, E20]⟩, by simp [X, E10, E20]⟩
        have hX0 : (⟨X, hXc⟩ : Kcomp) = 0 := hrow0_inj (by
          ext b; change X (0, b) = 0; simp [X, E10, E20, h0bc b c])
        have := congr_fun (congr_arg Subtype.val hX0) (a, b)
        simpa [X, E10, E20, h1', h2'] using this
      -- Now `sliceR 1 = e₀ ⊗ (Φ(1,0,·)) ∈ opKerQ h1` ⇒ `Φ(1,0,·) = 0` (by `hW0_bot`), and same for `sliceR 2`!
      have h10c : ∀ c : Fin 3, Φ ![1, 0, c] = 0 := fun c => by
        have hmem : tensorVecQ (Pi.single 0 1) (fun c => Φ ![1, 0, c]) ∈ opKerQ h1 := by
          have heq : tensorVecQ (Pi.single 0 1) (fun c => Φ ![1, 0, c]) = (fun p : Fin 3 × Fin 3 => Φ ![1, p.1, p.2]) := by
            ext ⟨b, c'⟩; fin_cases b
            · simp [tensorVecQ]
            · simp [tensorVecQ]; exact (hsL_zero c' 1 1 (by decide) (by decide)).symm
            · simp [tensorVecQ]; exact (hsL_zero c' 1 2 (by decide) (by decide)).symm
          rw [heq]; exact sliceSpanR3_le_opKerQ h1 (Submodule.subset_span ⟨Φ, hΦmem, 1, rfl⟩)
        exact congr_fun (hW0_bot _ hmem) c
      have h20c : ∀ c : Fin 3, Φ ![2, 0, c] = 0 := fun c => by
        have hmem : tensorVecQ (Pi.single 0 1) (fun c => Φ ![2, 0, c]) ∈ opKerQ h1 := by
          have heq : tensorVecQ (Pi.single 0 1) (fun c => Φ ![2, 0, c]) = (fun p : Fin 3 × Fin 3 => Φ ![2, p.1, p.2]) := by
            ext ⟨b, c'⟩; fin_cases b
            · simp [tensorVecQ]
            · simp [tensorVecQ]; exact (hsL_zero c' 2 1 (by decide) (by decide)).symm
            · simp [tensorVecQ]; exact (hsL_zero c' 2 2 (by decide) (by decide)).symm
          rw [heq]; exact sliceSpanR3_le_opKerQ h1 (Submodule.subset_span ⟨Φ, hΦmem, 2, rfl⟩)
        exact congr_fun (hW0_bot _ hmem) c
      apply hΦne; ext s
      have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
      rw [← hs]; generalize s 0 = ha; generalize s 1 = hb; generalize s 2 = hc
      fin_cases ha <;> fin_cases hb
      · exact h0bc 0 hc
      · exact h0bc 1 hc
      · exact h0bc 2 hc
      · exact h10c hc
      · exact hsL_zero hc 1 1 (by decide) (by decide)
      · exact hsL_zero hc 1 2 (by decide) (by decide)
      · exact h20c hc
      · exact hsL_zero hc 2 1 (by decide) (by decide)
      · exact hsL_zero hc 2 2 (by decide) (by decide)
    · -- Subcase C1 (`dim row0 = 1`): `ker row0` has dim 1 (`span{M₂}`), and `M₁ ∈ Kcomp` has `r := row0 M₁ ≠ 0`!
      have hdim_r0 : Module.finrank ℂ (LinearMap.range row0) = 1 := by omega
      have hdim_kr0 : Module.finrank ℂ (LinearMap.ker row0) = 1 := by
        have := LinearMap.finrank_range_add_finrank_ker row0; omega
      have hkr0_ne : LinearMap.ker row0 ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hdim_kr0; omega
      obtain ⟨M2c, hM2ker, hM2c_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkr0_ne
      have hM2ne : (⟨M2c, hM2ker⟩ : LinearMap.ker row0) ≠ 0 := fun h0 => hM2c_ne (congr_arg Subtype.val h0)
      let M2 : TwoQudit 3 := M2c.val
      have hM2_mem : M2 ∈ opKerQ h1 := M2c.2.1.1
      have hM2_10 : M2 (1, 0) = 0 := M2c.2.1.2
      have hM2_20 : M2 (2, 0) = 0 := M2c.2.2
      have hM2_0 : ∀ b : Fin 3, M2 (0, b) = 0 := fun b => congr_fun hM2ker b
      have hM2_ne0 : M2 ≠ 0 := fun h0 => hM2ne (Subtype.ext (Subtype.ext h0))
      have hexM1 : ∃ M1c : Kcomp, row0 M1c ≠ 0 := by
        by_contra hall; push Not at hall
        have hbot : LinearMap.range row0 = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [Submodule.mem_bot]; exact hall x
        rw [hbot, finrank_bot] at hdim_r0; omega
      rcases hexM1 with ⟨M1c, hM1_r0⟩
      let M1 : TwoQudit 3 := M1c.val
      let r : Qudit 3 := row0 M1c
      -- `{M1c, M2c}` is a basis of `Kcomp`, so `{E10, E20, M1, M2}` is a basis of `opKerQ h1`!
      have hli_c : LinearIndependent ℂ ![M1c, M2c] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc0 : c 0 = 0 := by
          have hr := congr_arg row0 hc
          have hm20 : row0 M2c = 0 := hM2ker
          simp only [Fin.sum_univ_two, map_add, map_smul, map_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, hm20, smul_zero, add_zero] at hr
          exact (smul_eq_zero.mp hr).resolve_right hM1_r0
        have hc1 : c 1 = 0 := by
          simp only [Fin.sum_univ_two, hc0, zero_smul, zero_add, Matrix.cons_val_one] at hc
          exact (smul_eq_zero.mp hc).resolve_right (fun h0 => hM2ne (Subtype.ext h0))
        intro i; fin_cases i <;> assumption
      let bC : Module.Basis (Fin 2) ℂ Kcomp :=
        Module.Basis.mk hli_c (by
          have hle : Submodule.span ℂ (Set.range ![M1c, M2c]) ≤ ⊤ := le_top
          rw [Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli_c, finrank_top, hdim_comp]; simp)])
      -- Coordinate maps `uCoord, vCoord : opKerQ h1 →ₗ ℂ` (coefficients of `M1, M2`)!
      let toKcomp : opKerQ h1 →ₗ[ℂ] Kcomp :=
        { toFun := fun X => ⟨X.val - X.val (1, 0) • E10 - X.val (2, 0) • E20,
            ⟨⟨(opKerQ h1).sub_mem ((opKerQ h1).sub_mem X.2 ((opKerQ h1).smul_mem _ hE10')) ((opKerQ h1).smul_mem _ hE20'),
              by simp [E10, E20]⟩, by simp [E10, E20]⟩⟩
          map_add' := fun X Y => Subtype.ext (by
            ext p
            change (X.val p + Y.val p) - (X.val (1, 0) + Y.val (1, 0)) * E10 p - (X.val (2, 0) + Y.val (2, 0)) * E20 p =
              (X.val p - X.val (1, 0) * E10 p - X.val (2, 0) * E20 p) + (Y.val p - Y.val (1, 0) * E10 p - Y.val (2, 0) * E20 p)
            ring)
          map_smul' := fun α X => Subtype.ext (by
            ext p
            change (α * X.val p) - (α * X.val (1, 0)) * E10 p - (α * X.val (2, 0)) * E20 p =
              α * (X.val p - X.val (1, 0) * E10 p - X.val (2, 0) * E20 p)
            ring) }
      let uCoord : opKerQ h1 →ₗ[ℂ] ℂ := (bC.coord 0).comp toKcomp
      let vCoord : opKerQ h1 →ₗ[ℂ] ℂ := (bC.coord 1).comp toKcomp
      have hX_decomp : ∀ X : opKerQ h1,
          X.val = X.val (1, 0) • E10 + X.val (2, 0) • E20 + uCoord X • M1 + vCoord X • M2 := fun X => by
        have h1' := (bC.sum_repr (toKcomp X)).symm
        rw [Fin.sum_univ_two] at h1'
        have h2' := congr_arg Subtype.val h1'
        simp only [bC, Module.Basis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one] at h2'
        ext p; have hp := congr_fun h2' p
        change X.val p - X.val (1, 0) * E10 p - X.val (2, 0) * E20 p =
          uCoord X * M1 p + vCoord X * M2 p at hp
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hp
      -- Define `W_r := { u : r ⊗ u ∈ opKerQ h1 }`!
      let Wr : Submodule ℂ (Qudit 3) :=
        { carrier := { u | tensorVecQ r u ∈ opKerQ h1 }
          add_mem' := fun {x y} hx hy => by
            have heq : tensorVecQ r (x + y) = tensorVecQ r x + tensorVecQ r y := by ext ⟨a, b⟩; simp [tensorVecQ, mul_add]
            change tensorVecQ r (x + y) ∈ opKerQ h1; rw [heq]; exact (opKerQ h1).add_mem hx hy
          zero_mem' := by
            have heq : tensorVecQ r (0 : Qudit 3) = 0 := by ext ⟨a, b⟩; simp [tensorVecQ]
            change tensorVecQ r 0 ∈ opKerQ h1; rw [heq]; exact (opKerQ h1).zero_mem
          smul_mem' := fun α {x} hx => by
            have heq : tensorVecQ r (α • x) = α • tensorVecQ r x := by ext ⟨a, b⟩; simp [tensorVecQ]; ring
            change tensorVecQ r (α • x) ∈ opKerQ h1; rw [heq]; exact (opKerQ h1).smul_mem α hx }
      -- Map `Φ ↦ (u_Φ, v_Φ) ∈ Wr × ℂ³` is INJECTIVE on `G_3(h1)`!
      let sL_K (Φ : GroundSpace1DOpenQ h1 3) (c : Fin 3) : opKerQ h1 :=
        ⟨fun p => Φ.val ![p.1, p.2, c], sliceSpanL3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩)⟩
      have hu_mem_Wr : ∀ Φ : GroundSpace1DOpenQ h1 3, (fun c => uCoord (sL_K Φ c)) ∈ Wr := fun Φ => by
        have heq : tensorVecQ r (fun c => uCoord (sL_K Φ c)) = (fun p : Fin 3 × Fin 3 => Φ.val ![0, p.1, p.2]) := by
          ext ⟨b, c⟩
          have hdec := congr_fun (hX_decomp (sL_K Φ c)) (0, b)
          simpa [sL_K, E10, E20, hM2_0 b, tensorVecQ, r, row0, M1, mul_comm] using hdec.symm
        change tensorVecQ r _ ∈ opKerQ h1; rw [heq]
        exact sliceSpanR3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, 0, rfl⟩)
      let uvMap : GroundSpace1DOpenQ h1 3 →ₗ[ℂ] (Wr × (Fin 3 → ℂ)) :=
        { toFun := fun Φ => (⟨fun c => uCoord (sL_K Φ c), hu_mem_Wr Φ⟩, fun c => vCoord (sL_K Φ c))
          map_add' := fun Φ₁ Φ₂ => by
            apply Prod.ext
            · apply Subtype.ext; ext c; change uCoord (sL_K (Φ₁ + Φ₂) c) = uCoord (sL_K Φ₁ c) + uCoord (sL_K Φ₂ c)
              rw [← map_add]; rfl
            · ext c; change vCoord (sL_K (Φ₁ + Φ₂) c) = vCoord (sL_K Φ₁ c) + vCoord (sL_K Φ₂ c)
              rw [← map_add]; rfl
          map_smul' := fun α Φ => by
            apply Prod.ext
            · apply Subtype.ext; ext c; change uCoord (sL_K (α • Φ) c) = α * uCoord (sL_K Φ c)
              rw [← smul_eq_mul, ← map_smul]; rfl
            · ext c; change vCoord (sL_K (α • Φ) c) = α * vCoord (sL_K Φ c)
              rw [← smul_eq_mul, ← map_smul]; rfl }
      have huv_inj : Function.Injective uvMap := by
        rw [injective_iff_map_eq_zero]; intro Φ h0
        have hu0 : ∀ c : Fin 3, uCoord (sL_K Φ c) = 0 := fun c => congr_fun (congr_arg Subtype.val (congr_arg Prod.fst h0)) c
        have hv0 : ∀ c : Fin 3, vCoord (sL_K Φ c) = 0 := fun c => congr_fun (congr_arg Prod.snd h0) c
        have hnz : ∀ a b c : Fin 3, (a, b) ≠ (1, 0) → (a, b) ≠ (2, 0) → Φ.val ![a, b, c] = 0 := fun a b c h1' h2' => by
          have hd := congr_fun (hX_decomp (sL_K Φ c)) (a, b)
          simpa [sL_K, E10, E20, h1', h2', hu0 c, hv0 c] using hd
        have h10c : ∀ c : Fin 3, Φ.val ![1, 0, c] = 0 := fun c => by
          have hmem : tensorVecQ (Pi.single 0 1) (fun c => Φ.val ![1, 0, c]) ∈ opKerQ h1 := by
            have heq : tensorVecQ (Pi.single 0 1) (fun c => Φ.val ![1, 0, c]) = (fun p => Φ.val ![1, p.1, p.2]) := by
              ext ⟨b, c'⟩; fin_cases b
              · simp [tensorVecQ]
              · simp [tensorVecQ]; exact (hnz 1 1 c' (by decide) (by decide)).symm
              · simp [tensorVecQ]; exact (hnz 1 2 c' (by decide) (by decide)).symm
            rw [heq]; exact sliceSpanR3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, 1, rfl⟩)
          exact congr_fun (hW0_bot _ hmem) c
        have h20c : ∀ c : Fin 3, Φ.val ![2, 0, c] = 0 := fun c => by
          have hmem : tensorVecQ (Pi.single 0 1) (fun c => Φ.val ![2, 0, c]) ∈ opKerQ h1 := by
            have heq : tensorVecQ (Pi.single 0 1) (fun c => Φ.val ![2, 0, c]) = (fun p => Φ.val ![2, p.1, p.2]) := by
              ext ⟨b, c'⟩; fin_cases b
              · simp [tensorVecQ]
              · simp [tensorVecQ]; exact (hnz 2 1 c' (by decide) (by decide)).symm
              · simp [tensorVecQ]; exact (hnz 2 2 c' (by decide) (by decide)).symm
            rw [heq]; exact sliceSpanR3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, 2, rfl⟩)
          exact congr_fun (hW0_bot _ hmem) c
        apply Subtype.ext; ext s
        have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
        rw [← hs]; generalize s 0 = ha; generalize s 1 = hb; generalize s 2 = hc
        fin_cases ha <;> fin_cases hb
        · exact hnz 0 0 hc (by decide) (by decide)
        · exact hnz 0 1 hc (by decide) (by decide)
        · exact hnz 0 2 hc (by decide) (by decide)
        · exact h10c hc
        · exact hnz 1 1 hc (by decide) (by decide)
        · exact hnz 1 2 hc (by decide) (by decide)
        · exact h20c hc
        · exact hnz 2 1 hc (by decide) (by decide)
        · exact hnz 2 2 hc (by decide) (by decide)
      -- Split on `dim Wr` (`= 0`, `= 1`, `≥ 2`)!
      by_cases hWr0 : Module.finrank ℂ Wr = 0
      · exfalso
        have hle := LinearMap.finrank_le_finrank_of_injective huv_inj
        rw [Module.finrank_prod, hWr0] at hle; simp at hle; omega
      · by_cases hWr1 : Module.finrank ℂ Wr = 1
        · -- `dim Wr = 1`: `uvMap` is BIJECTIVE (`dim G_3 = 4`), so `M2` must be rank-1 symmetric `q ⊗ q` → product state!
          have huv_surj : Function.Surjective uvMap := by
            have hdim_eq : Module.finrank ℂ (GroundSpace1DOpenQ h1 3) = Module.finrank ℂ (Wr × (Fin 3 → ℂ)) := by
              have hle := LinearMap.finrank_le_finrank_of_injective huv_inj
              rw [Module.finrank_prod, hWr1] at hle ⊢; simp at hle ⊢; omega
            have hrn := LinearMap.finrank_range_add_finrank_ker uvMap
            rw [LinearMap.ker_eq_bot.mpr huv_inj, finrank_bot, add_zero, hdim_eq] at hrn
            exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrn)
          -- Look at bottom-right `2×2` block map `br : opKerQ h1 → (Fin 2 × Fin 2 → ℂ)`!
          let br : TwoQudit 3 →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
            { toFun := fun X p => X (p.1.succ, p.2.succ),
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          let Bspan : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := Submodule.span ℂ {br M1, br M2}
          have hbr_le : ∀ X ∈ opKerQ h1, br X ∈ Bspan := fun X hX => by
            have hd := hX_decomp ⟨X, hX⟩
            have hbr_eq : br X = uCoord ⟨X, hX⟩ • br M1 + vCoord ⟨X, hX⟩ • br M2 := by
              ext ⟨i, j⟩; have hp := congr_fun hd (i.succ, j.succ)
              simpa [br, E10, E20] using hp
            rw [hbr_eq]; exact Bspan.add_mem (Bspan.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
              (Bspan.smul_mem _ (Submodule.subset_span (Or.inr rfl)))
          have hdimB_le : Module.finrank ℂ Bspan ≤ 2 := by
            let fB : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
              { toFun := fun c => c 0 • br M1 + c 1 • br M2
                map_add' := fun _ _ => by ext p; simp; ring
                map_smul' := fun _ _ => by ext p; simp; ring }
            have hle : Bspan ≤ LinearMap.range fB := Submodule.span_le.mpr (by
              rintro _ (rfl | rfl)
              · exact ⟨![1, 0], by ext p; simp [fB]⟩
              · exact ⟨![0, 1], by ext p; simp [fB]⟩)
            exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le fB).trans (by simp))
          -- Since `M2 ≠ 0` and row 0 & col 0 of `M2` are 0, `∃ a₀ : Fin 2` with `q := fun j => br M2 (a₀, j) ≠ 0`!
          have hex_a0 : ∃ a₀ : Fin 2, (fun j : Fin 2 => br M2 (a₀, j)) ≠ 0 := by
            by_contra hall; push Not at hall
            apply hM2_ne0; ext ⟨a, b⟩; fin_cases a <;> fin_cases b
            · exact hM2_0 0
            · exact hM2_0 1
            · exact hM2_0 2
            · exact hM2_10
            · exact congr_fun (hall 0) 0
            · exact congr_fun (hall 0) 1
            · exact hM2_20
            · exact congr_fun (hall 1) 0
            · exact congr_fun (hall 1) 1
          rcases hex_a0 with ⟨a₀, hq_ne⟩
          let q : Fin 2 → ℂ := fun j => br M2 (a₀, j)
          -- Every `q ⊗ w` (`w : Fin 2 → ℂ`) lies in `Bspan`!
          let qMap : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
            { toFun := fun w p => q p.1 * w p.2
              map_add' := fun _ _ => by ext p; simp [mul_add]
              map_smul' := fun _ _ => by ext p; simp; ring }
          let Qsp : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := LinearMap.range qMap
          have hQsp_le : Qsp ≤ Bspan := by
            rintro _ ⟨w, rfl⟩
            obtain ⟨Φ, hΦeq⟩ := huv_surj (0, ![0, w 0, w 1])
            have hu0 : ∀ c : Fin 3, uCoord (sL_K Φ c) = 0 := fun c =>
              congr_fun (congr_arg Subtype.val (congr_arg Prod.fst hΦeq)) c
            have hv_val : ∀ j : Fin 2, vCoord (sL_K Φ j.succ) = w j := fun j => by
              have h := congr_fun (congr_arg Prod.snd hΦeq) j.succ
              change vCoord (sL_K Φ j.succ) = (![0, w 0, w 1] : Fin 3 → ℂ) j.succ at h
              rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> exact h
            have hsr_mem : (fun p : Fin 3 × Fin 3 => Φ.val ![a₀.succ, p.1, p.2]) ∈ opKerQ h1 :=
              sliceSpanR3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, a₀.succ, rfl⟩)
            have hbr_eq : br (fun p : Fin 3 × Fin 3 => Φ.val ![a₀.succ, p.1, p.2]) =
                (fun p : Fin 2 × Fin 2 => q p.1 * w p.2) := by
              ext ⟨b, c⟩
              have hd := congr_fun (hX_decomp (sL_K Φ c.succ)) (a₀.succ, b.succ)
              have he1 : E10 (a₀.succ, b.succ) = 0 := by simp [E10]
              have he2 : E20 (a₀.succ, b.succ) = 0 := by simp [E20]
              simp only [sL_K, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he1, he2, mul_zero,
                add_zero, zero_add, hu0 c.succ, hv_val c] at hd
              change Φ.val ![a₀.succ, b.succ, c.succ] = q b * w c
              rw [hd]; dsimp [q, br]; ring
            change (fun p : Fin 2 × Fin 2 => q p.1 * w p.2) ∈ Bspan
            rw [← hbr_eq]; exact hbr_le _ hsr_mem
          have hdimQsp : Module.finrank ℂ Qsp = 2 := by
            have hinj : Function.Injective qMap := by
              intro w₁ w₂ heq
              have hexj : ∃ i : Fin 2, q i ≠ 0 := by
                by_contra hall; push Not at hall; exact hq_ne (funext hall)
              rcases hexj with ⟨i, hi⟩
              ext j; exact mul_left_cancel₀ hi (congr_fun heq (i, j))
            have h1' := LinearMap.finrank_range_of_inj hinj
            dsimp only [Qsp]; rw [h1']; simp
          have hQsp_eq : Qsp = Bspan :=
            Submodule.eq_of_le_of_finrank_eq hQsp_le (by have := Submodule.finrank_mono hQsp_le; omega)
          have hM2_in_Q : br M2 ∈ Qsp := hQsp_eq.symm ▸ Submodule.subset_span (Or.inr rfl)
          rcases hM2_in_Q with ⟨w, hw⟩
          -- At row `a₀`, `q j = br M2 (a₀, j) = q a₀ * w j`, so `q a₀ ≠ 0` and `w j = (q a₀)⁻¹ * q j`!
          have hqa0 : q a₀ ≠ 0 := fun h0 => hq_ne (by
            ext j; have h := congr_fun hw (a₀, j)
            change q a₀ * w j = br M2 (a₀, j) at h
            rw [h0, zero_mul] at h; exact h.symm)
          let qv : Qudit 3 := ![0, q 0, q 1]
          have hqv_ne : qv ≠ 0 := fun h0 => hq_ne (by
            ext j; fin_cases j
            · exact congr_fun h0 1
            · exact congr_fun h0 2)
          have hten : tensorVecQ qv qv ∈ opKerQ h1 := by
            have heq : tensorVecQ qv qv = q a₀ • M2 := by
              ext ⟨a, b⟩; fin_cases a <;> fin_cases b
              · simp [tensorVecQ, qv, hM2_0 0]
              · simp [tensorVecQ, qv, hM2_0 1]
              · simp [tensorVecQ, qv, hM2_0 2]
              · simp [tensorVecQ, qv, hM2_10]
              · have h1' := congr_fun hw (0, 0); have h2' := congr_fun hw (a₀, 0)
                change q 0 * q 0 = q a₀ * br M2 (0, 0); rw [← h1']; change q 0 * q 0 = q a₀ * (q 0 * w 0)
                have : q 0 = q a₀ * w 0 := h2'.symm; linear_combination q 0 * this
              · have h1' := congr_fun hw (0, 1); have h2' := congr_fun hw (a₀, 1)
                change q 0 * q 1 = q a₀ * br M2 (0, 1); rw [← h1']; change q 0 * q 1 = q a₀ * (q 0 * w 1)
                have : q 1 = q a₀ * w 1 := h2'.symm; linear_combination q 0 * this
              · simp [tensorVecQ, qv, hM2_20]
              · have h1' := congr_fun hw (1, 0); have h2' := congr_fun hw (a₀, 0)
                change q 1 * q 0 = q a₀ * br M2 (1, 0); rw [← h1']; change q 1 * q 0 = q a₀ * (q 1 * w 0)
                have : q 0 = q a₀ * w 0 := h2'.symm; linear_combination q 1 * this
              · have h1' := congr_fun hw (1, 1); have h2' := congr_fun hw (a₀, 1)
                change q 1 * q 1 = q a₀ * br M2 (1, 1); rw [← h1']; change q 1 * q 1 = q a₀ * (q 1 * w 1)
                have : q 1 = q a₀ * w 1 := h2'.symm; linear_combination q 1 * this
            rw [heq]; exact (opKerQ h1).smul_mem _ hM2_mem
          exact (prodStateQ_ff_all_geometries h1 ⟨qv, hqv_ne, hten⟩).1
        · have hWr_ge2 : 2 ≤ Module.finrank ℂ Wr := by omega
          have hr_sp : LinearMap.range row0 = Submodule.span ℂ {r} := by
            refine (Submodule.eq_of_le_of_finrank_eq
              (show Submodule.span ℂ {r} ≤ LinearMap.range row0 from
                Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨M1c, rfl⟩)) ?_).symm
            rw [finrank_span_singleton hM1_r0, hdim_r0]
          exact x2_tensor_e0_w0_wr_ge2_ff h1 hdimK' hdim3' hboth' hE10' hE20' hX_e0 hW0_bot
            M1 M1c.2.1.1 r (fun _ => rfl) hM1_r0
            (fun X hX h10 h20 => hr_sp ▸ ⟨⟨X, ⟨⟨hX, h10⟩, h20⟩⟩, rfl⟩)
            Wr (fun _ hy => hy) hWr_ge2

/-- Helper: `X₂ ⊗ e₀ ⊆ K` closure for `dim K = 4, 4 ≤ g₃, BothSing3 h, IsFF1DOpenQ h 5`! -/
private lemma x2_tensor_e0_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (h5 : IsFF1DOpenQ h 5)
    (hboth : BothSing3 h)
    (X : Submodule ℂ (Qudit 3)) (hdimX : Module.finrank ℂ X = 2)
    (v₀ : Qudit 3) (hv₀ : v₀ ≠ 0)
    (hXv : ∀ x ∈ X, tensorVecQ x v₀ ∈ opKerQ h) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  -- If `v₀ ∈ X`, then `v₀ ⊗ v₀ ∈ opKerQ h` → instant product state!
  by_cases hvX : v₀ ∈ X
  · exact (prodStateQ_ff_all_geometries h ⟨v₀, hv₀, hXv v₀ hvX⟩).1
  -- Else pick a basis `x₁, x₂` of `X` and change local basis to `v₀ ↦ e₀, x₁ ↦ e₁, x₂ ↦ e₂`!
  let bX : Module.Basis (Fin 2) ℂ X := (Module.finBasis ℂ X).reindex (finCongr hdimX)
  let x₁ : Qudit 3 := (bX 0).val
  let x₂ : Qudit 3 := (bX 1).val
  have hli : LinearIndependent ℂ ![v₀, x₁, x₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 : c 0 = 0 := by
      by_contra hne
      have hmem : v₀ ∈ X := by
        have hv_eq : v₀ = (-(c 0)⁻¹ * c 1) • x₁ + (-(c 0)⁻¹ * c 2) • x₂ := by
          ext i; have hi := congr_fun hc i
          have hv0 : (![v₀, x₁, x₂] : Fin 3 → Qudit 3) 0 = v₀ := rfl
          have hv1 : (![v₀, x₁, x₂] : Fin 3 → Qudit 3) 1 = x₁ := rfl
          have hv2 : (![v₀, x₁, x₂] : Fin 3 → Qudit 3) 2 = x₂ := rfl
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            hv0, hv1, hv2] at hi ⊢
          apply mul_left_cancel₀ hne
          calc c 0 * v₀ i = -(c 1 * x₁ i + c 2 * x₂ i) := by linear_combination hi
            _ = c 0 * (-(c 0)⁻¹ * c 1 * x₁ i + -(c 0)⁻¹ * c 2 * x₂ i) := by
                rw [mul_add]; simp only [← mul_assoc, mul_neg, mul_inv_cancel₀ hne]; ring
        rw [hv_eq]; exact X.add_mem (X.smul_mem _ (bX 0).2) (X.smul_mem _ (bX 1).2)
      exact hvX hmem
    have hsub : c 1 • bX 0 + c 2 • bX 1 = 0 := Subtype.ext (by
      have h1 := hc; simp only [Fin.sum_univ_three, hc0, zero_smul, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h1
      exact h1)
    have h12 : ∀ j : Fin 2, (![c 1, c 2] j) = 0 :=
      Fintype.linearIndependent_iff.mp bX.linearIndependent ![c 1, c 2] (by simpa [Fin.sum_univ_two] using hsub)
    intro i; fin_cases i
    · exact hc0
    · exact h12 0
    · exact h12 1
  let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![v₀, x₁, x₂] j) i
  have hE : IsUnit E.det := isUnit_det_of_cols_li v₀ x₁ x₂ hli
  -- Reduce to `h' := localBasisOp3 h E`, which has `E₁₀, E₂₀ ∈ opKerQ h'`!
  suffices hff' : ∀ L : ℕ, IsFF1DOpenQ (localBasisOp3 h E) L by
    intro L; exact (isFF1DOpenQ_localBasisOp3_iff h E hE L).mp (hff' L)
  have hdimK' : Module.finrank ℂ (opKerQ (localBasisOp3 h E)) = 4 := by
    rw [finrank_opKerQ_localBasisOp3 h E hE, hdimK]
  have hdim3' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (localBasisOp3 h E) 3) := by
    rw [finrank_gs_localBasisOp3 h E hE 3]; exact hdim3
  have h5' : IsFF1DOpenQ (localBasisOp3 h E) 5 := (isFF1DOpenQ_localBasisOp3_iff h E hE 5).mpr h5
  have hboth' : BothSing3 (localBasisOp3 h E) := bothSing3_localBasisOp3 E hE hboth
  have hE_col : ∀ j : Fin 3, E *ᵥ Pi.single j 1 = ![v₀, x₁, x₂] j := fun j => by
    ext i; simp [E, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hE10' : (fun p : Fin 3 × Fin 3 => if p = (1, 0) then (1 : ℂ) else 0) ∈ opKerQ (localBasisOp3 h E) := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have hten : (fun p : Fin 3 × Fin 3 => if p = (1, 0) then (1 : ℂ) else 0) =
        tensorVecQ (Pi.single 1 1) (Pi.single 0 1) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ]
    rw [hten, localBasisE2_tensorVec, hE_col 1, hE_col 0]
    exact hXv x₁ (bX 0).2
  have hE20' : (fun p : Fin 3 × Fin 3 => if p = (2, 0) then (1 : ℂ) else 0) ∈ opKerQ (localBasisOp3 h E) := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have hten : (fun p : Fin 3 × Fin 3 => if p = (2, 0) then (1 : ℂ) else 0) =
        tensorVecQ (Pi.single 2 1) (Pi.single 0 1) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ]
    rw [hten, localBasisE2_tensorVec, hE_col 2, hE_col 0]
    exact hXv x₂ (bX 1).2
  -- From here on work directly with `h1 := localBasisOp3 h E`!
  generalize h1_eq : localBasisOp3 h E = h1 at hdimK' hdim3' h5' hboth' hE10' hE20' ⊢
  clear h1_eq E hE hli x₁ x₂ bX hXv hv₀ v₀ hdimX X hboth h5 hdim3 hdimK h hvX hE_col
  let E10 : TwoQudit 3 := fun p => if p = (1, 0) then 1 else 0
  let E20 : TwoQudit 3 := fun p => if p = (2, 0) then 1 else 0
  -- Subspace `W₀ := { w : e₀ ⊗ w ∈ opKerQ h1 }`
  let W₀ : Submodule ℂ (Qudit 3) :=
    { carrier := { w | tensorVecQ (Pi.single 0 1) w ∈ opKerQ h1 }
      add_mem' := fun {u v} hu hv => by
        change tensorVecQ (Pi.single 0 1) (u + v) ∈ opKerQ h1
        have heq : tensorVecQ (Pi.single 0 1) (u + v) =
            tensorVecQ (Pi.single 0 1) u + tensorVecQ (Pi.single 0 1) v := by
          ext ⟨a, b⟩; simp [tensorVecQ, mul_add]
        rw [heq]; exact (opKerQ h1).add_mem hu hv
      zero_mem' := by
        change tensorVecQ (Pi.single 0 1) (0 : Qudit 3) ∈ opKerQ h1
        have heq : tensorVecQ (Pi.single 0 1) (0 : Qudit 3) = 0 := by ext ⟨a, b⟩; simp [tensorVecQ]
        rw [heq]; exact (opKerQ h1).zero_mem
      smul_mem' := fun α {u} hu => by
        change tensorVecQ (Pi.single 0 1) (α • u) ∈ opKerQ h1
        have heq : tensorVecQ (Pi.single 0 1) (α • u) = α • tensorVecQ (Pi.single 0 1) u := by
          ext ⟨a, b⟩; simp [tensorVecQ]; ring
        rw [heq]; exact (opKerQ h1).smul_mem α hu }
  -- Helper: any `x` with `x 0 = 0` satisfies `x ⊗ e₀ ∈ opKerQ h1`!
  have hX_e0 : ∀ x : Qudit 3, x 0 = 0 → tensorVecQ x (Pi.single 0 1) ∈ opKerQ h1 := fun x hx0 => by
    have heq : tensorVecQ x (Pi.single 0 1) = x 1 • E10 + x 2 • E20 := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, E10, E20, hx0]
    rw [heq]; exact (opKerQ h1).add_mem ((opKerQ h1).smul_mem _ hE10') ((opKerQ h1).smul_mem _ hE20')
  -- Split on `dim W₀`: `≥ 2`, `= 1`, `= 0`!
  by_cases hW2 : 2 ≤ Module.finrank ℂ W₀
  · -- Subcase A (`dim W₀ ≥ 2`): `W₀ ⊓ { x | x 0 = 0 } ≠ ⊥` → period-2 product state!
    let Z0 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single 1 (1 : ℂ), Pi.single 2 1}
    have hdimZ0 : Module.finrank ℂ Z0 = 2 := by
      have hli : LinearIndependent ℂ ![(Pi.single (1 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        fin_cases i
        · simpa [Fin.sum_univ_two] using congr_fun hc 1
        · simpa [Fin.sum_univ_two] using congr_fun hc 2
      have hsp : Z0 = Submodule.span ℂ (Set.range ![(Pi.single (1 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)]) := by
        dsimp only [Z0]; congr 1; exact range_vec2 _ _
      rw [hsp, finrank_span_eq_card hli]; simp
    have hinter : 0 < Module.finrank ℂ ↥(W₀ ⊓ Z0) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₀ Z0
      have h2 : Module.finrank ℂ ↥(W₀ ⊔ Z0) ≤ 3 := by
        have := Submodule.finrank_le (W₀ ⊔ Z0); simp at this; exact this
      omega
    rw [Module.finrank_pos_iff] at hinter
    obtain ⟨⟨w, hwW, hwZ⟩, hw_ne⟩ := exists_ne (0 : ↥(W₀ ⊓ Z0))
    have hw_ne0 : w ≠ 0 := fun h0 => hw_ne (Subtype.ext h0)
    have hw0 : w 0 = 0 := by
      change w ∈ Submodule.span ℂ {Pi.single 1 1, Pi.single 2 1} at hwZ
      rw [Submodule.mem_span_pair] at hwZ
      rcases hwZ with ⟨a, b, rfl⟩; simp
    exact period2_prodState_imp_ff (u := Pi.single 0 1) (v := w)
      (fun h0 => by have := congr_fun h0 0; simp at this) hw_ne0 hwW (hX_e0 w hw0)
  · by_cases hW1 : Module.finrank ℂ W₀ = 1
    · -- Subcase B (`dim W₀ = 1`): let `w ≠ 0` span `W₀`!
      have hpos : 0 < Module.finrank ℂ W₀ := by omega
      rw [Module.finrank_pos_iff] at hpos
      obtain ⟨⟨w, hwW⟩, hw_ne⟩ := exists_ne (0 : W₀)
      have hw_ne0 : w ≠ 0 := fun h0 => hw_ne (Subtype.ext h0)
      by_cases hw0 : w 0 = 0
      · exact period2_prodState_imp_ff (u := Pi.single 0 1) (v := w)
          (fun h0 => by have := congr_fun h0 0; simp at this) hw_ne0 hwW (hX_e0 w hw0)
      · by_cases hw12 : w 1 = 0 ∧ w 2 = 0
        · -- `w = w 0 • e₀` ⇒ `e₀ ⊗ e₀ ∈ opKerQ h1`!
          have he00 : tensorVecQ (Pi.single 0 1) (Pi.single 0 1) ∈ opKerQ h1 := by
            have heq : tensorVecQ (Pi.single 0 1) (Pi.single 0 1) = (w 0)⁻¹ • tensorVecQ (Pi.single 0 1) w := by
              ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, hw12.1, hw12.2, inv_mul_cancel₀ hw0]
            rw [heq]; exact (opKerQ h1).smul_mem _ hwW
          exact (prodStateQ_ff_all_geometries h1 ⟨Pi.single 0 1, fun h0 => by have := congr_fun h0 0; simp at this, he00⟩).1
        · -- `w 0 ≠ 0` and `(w 1, w 2) ≠ (0, 0)`: change basis inside `span{e₁, e₂}` so `w ↦ e₀ + e₁`!
          let u₁ : Qudit 3 := ![0, (w 0)⁻¹ * w 1, (w 0)⁻¹ * w 2]
          have hu₁_ne : u₁ 1 ≠ 0 ∨ u₁ 2 ≠ 0 := by
            by_contra hall; push Not at hall
            exact hw12 ⟨(mul_eq_zero.mp hall.1).resolve_left (inv_ne_zero hw0),
                        (mul_eq_zero.mp hall.2).resolve_left (inv_ne_zero hw0)⟩
          let u₂ : Qudit 3 := if u₁ 1 ≠ 0 then Pi.single 2 1 else Pi.single 1 1
          have hli2 : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), u₁, u₂] := by
            rw [Fintype.linearIndependent_iff]; intro c hc
            have hc0 : c 0 = 0 := by
              have h0 := congr_fun hc 0
              simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0
              have hu10 : u₁ 0 = 0 := rfl
              have hu20 : u₂ 0 = 0 := by dsimp [u₂]; split_ifs <;> simp
              simpa [hu10, hu20] using h0
            have h1 := congr_fun hc 1; have h2 := congr_fun hc 2
            have hv1 : (![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), u₁, u₂] 1) = u₁ := rfl
            have hv2 : (![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), u₁, u₂] 2) = u₂ := rfl
            simp only [Fin.sum_univ_three, hc0, zero_smul, zero_add, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Pi.zero_apply, hv1, hv2] at h1 h2
            by_cases h1ne : u₁ 1 ≠ 0
            · have hu21 : u₂ 1 = 0 := by simp [u₂, h1ne]
              have hu22 : u₂ 2 = 1 := by simp [u₂, h1ne]
              rw [hu21, mul_zero, add_zero] at h1
              have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right h1ne
              rw [hc1, zero_mul, zero_add, hu22, mul_one] at h2
              intro i; fin_cases i <;> assumption
            · have h2ne : u₁ 2 ≠ 0 := hu₁_ne.resolve_left h1ne
              push Not at h1ne
              have hu21 : u₂ 1 = 1 := by simp [u₂, h1ne]
              have hu22 : u₂ 2 = 0 := by simp [u₂, h1ne]
              rw [hu22, mul_zero, add_zero] at h2
              have hc1 : c 1 = 0 := (mul_eq_zero.mp h2).resolve_right h2ne
              rw [hc1, zero_mul, zero_add, hu21, mul_one] at h1
              intro i; fin_cases i <;> assumption
          let E' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), u₁, u₂] j) i
          have hE' : IsUnit E'.det := isUnit_det_of_cols_li _ _ _ hli2
          suffices hff2 : ∀ L : ℕ, IsFF1DOpenQ (localBasisOp3 h1 E') L by
            intro L; exact (isFF1DOpenQ_localBasisOp3_iff h1 E' hE' L).mp (hff2 L)
          have hdimK2 : Module.finrank ℂ (opKerQ (localBasisOp3 h1 E')) = 4 := by
            rw [finrank_opKerQ_localBasisOp3 h1 E' hE', hdimK']
          have hdim3_2 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (localBasisOp3 h1 E') 3) := by
            rw [finrank_gs_localBasisOp3 h1 E' hE' 3]; exact hdim3'
          have hboth2 : BothSing3 (localBasisOp3 h1 E') := bothSing3_localBasisOp3 E' hE' hboth'
          have hE'_col : ∀ j : Fin 3, E' *ᵥ Pi.single j 1 = ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), u₁, u₂] j := fun j => by
            ext i; simp [E', Matrix.mulVec, dotProduct, Pi.single_apply]
          have h10_2 : E10 ∈ opKerQ (localBasisOp3 h1 E') := by
            rw [mem_opKerQ_localBasisOp3_iff]
            have hten : E10 = tensorVecQ (Pi.single 1 1) (Pi.single 0 1) := by
              ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E10, tensorVecQ]
            rw [hten, localBasisE2_tensorVec, hE'_col 1, hE'_col 0]
            exact hX_e0 u₁ rfl
          have h20_2 : E20 ∈ opKerQ (localBasisOp3 h1 E') := by
            rw [mem_opKerQ_localBasisOp3_iff]
            have hten : E20 = tensorVecQ (Pi.single 2 1) (Pi.single 0 1) := by
              ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E20, tensorVecQ]
            rw [hten, localBasisE2_tensorVec, hE'_col 2, hE'_col 0]
            exact hX_e0 u₂ (by dsimp [u₂]; split_ifs <;> simp)
          let E00_01 : TwoQudit 3 := fun p => (if p = (0, 0) then 1 else 0) + (if p = (0, 1) then 1 else 0)
          have h00_01_2 : E00_01 ∈ opKerQ (localBasisOp3 h1 E') := by
            rw [mem_opKerQ_localBasisOp3_iff]
            have hten : E00_01 = tensorVecQ (Pi.single 0 1) (Pi.single 0 1 + Pi.single 1 1) := by
              ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E00_01, tensorVecQ]
            rw [hten, localBasisE2_tensorVec, Matrix.mulVec_add, hE'_col 0, hE'_col 1]
            have hsum_w : (Pi.single (0 : Fin 3) (1 : ℂ) + u₁) = (w 0)⁻¹ • w := by
              ext i; fin_cases i <;> simp [u₁, inv_mul_cancel₀ hw0]
            change tensorVecQ (Pi.single 0 1) (Pi.single 0 1 + u₁) ∈ opKerQ h1
            rw [hsum_w]
            have hsm : tensorVecQ (Pi.single 0 1) ((w 0)⁻¹ • w) = (w 0)⁻¹ • tensorVecQ (Pi.single 0 1) w := by
              ext ⟨a, b⟩; simp [tensorVecQ]; ring
            rw [hsm]; exact (opKerQ h1).smul_mem _ hwW
          -- Also `W₀` of `h2 := localBasisOp3 h1 E'` still has `dim = 1`, i.e., every `e₀ ⊗ y ∈ K₂` is a multiple of `e₀ + e₁`!
          have hW0_2 : ∀ y : Qudit 3, tensorVecQ (Pi.single 0 1) y ∈ opKerQ (localBasisOp3 h1 E') →
              y 0 = y 1 ∧ y 2 = 0 := by
            intro y hy
            rw [mem_opKerQ_localBasisOp3_iff, localBasisE2_tensorVec, hE'_col 0] at hy
            have hyW : E' *ᵥ y ∈ W₀ := hy
            -- Since `dim W₀ = 1` and `w ∈ W₀, w ≠ 0`, `E' *ᵥ y ∈ span {w}`!
            have hsp : Submodule.span ℂ {w} = W₀ := by
              refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW)) ?_
              rw [finrank_span_singleton hw_ne0, hW1]
            rw [← hsp, Submodule.mem_span_singleton] at hyW
            rcases hyW with ⟨α, hα⟩
            have hy_eq : E' *ᵥ y = E' *ᵥ ((α * w 0) • (Pi.single 0 1 + Pi.single 1 1)) := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_add, hE'_col 0, hE'_col 1]
              have h0_eq : (![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), u₁, u₂] 0) = Pi.single 0 1 := rfl
              have h1_eq : (![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), u₁, u₂] 1) = u₁ := rfl
              rw [h0_eq, h1_eq]
              have hu10 : u₁ 0 = 0 := rfl
              have hu11 : u₁ 1 = (w 0)⁻¹ * w 1 := rfl
              have hu12 : u₁ 2 = (w 0)⁻¹ * w 2 := rfl
              ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
              · have h0 := congr_fun hα 0
                simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_same, hu10, add_zero, mul_one] at h0 ⊢
                exact h0.symm
              · have h1 := congr_fun hα 1
                simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
                  hu11, zero_add] at h1 ⊢
                rw [← h1, mul_assoc, mul_inv_cancel_left₀ hw0]
              · have h2 := congr_fun hα 2
                simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
                  hu12, zero_add] at h2 ⊢
                rw [← h2, mul_assoc, mul_inv_cancel_left₀ hw0]
            have hyeq2 : y = (α * w 0) • (Pi.single 0 1 + Pi.single 1 1) := by
              have h1' := congr_arg (E'⁻¹ *ᵥ ·) hy_eq
              simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE'] using h1'
            rw [hyeq2]; simp
          exact x2_tensor_e0_w1_ff (localBasisOp3 h1 E') hdimK2 hdim3_2 hboth2 h10_2 h20_2 h00_01_2 hW0_2
    · -- Subcase C (`dim W₀ = 0`, i.e., `∀ w, e₀ ⊗ w ∈ opKerQ h1 → w = 0`)!
      have hW0_bot : ∀ w : Qudit 3, tensorVecQ (Pi.single 0 1) w ∈ opKerQ h1 → w = 0 := by
        have hdim0 : Module.finrank ℂ W₀ = 0 := by omega
        intro w hw
        have hbot : W₀ = ⊥ := Submodule.finrank_eq_zero.mp hdim0
        have hw' : w ∈ W₀ := hw
        rwa [hbot, Submodule.mem_bot] at hw'
      exact x2_tensor_e0_w0_ff h1 hdimK' hdim3' h5' hboth' hE10' hE20' hX_e0 hW0_bot


/-! #### Part 4B (final): Univariate Cramer Rank-1 Classification, `S ⊗ Y₂` Closure, and Unified `BothSing3` (`g₃ ≥ 5` + `(g₃ = 4, BOTH_SING)`) Theorem -/

/-- Independent left/right `GL₃(ℂ)` action on `TwoQudit 3`: `(lrMap P Q M)(a, b) = ∑ i j, P a i * M (i, j) * Q b j`. -/
private noncomputable def lrMap (P Q : Matrix (Fin 3) (Fin 3) ℂ) : TwoQudit 3 →ₗ[ℂ] TwoQudit 3 where
  toFun M p := ∑ i : Fin 3, ∑ j : Fin 3, P p.1 i * M (i, j) * Q p.2 j
  map_add' M N := by
    ext ⟨a, b⟩; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  map_smul' α M := by
    ext ⟨a, b⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma lrMap_comp (P₁ Q₁ P₂ Q₂ : Matrix (Fin 3) (Fin 3) ℂ) (M : TwoQudit 3) :
    lrMap P₁ Q₁ (lrMap P₂ Q₂ M) = lrMap (P₁ * P₂) (Q₁ * Q₂) M := by
  ext ⟨a, b⟩
  simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma lrMap_one (M : TwoQudit 3) : lrMap 1 1 M = M := by
  ext ⟨a, b⟩
  simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [Matrix.one_apply, Ne.symm hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma lrMap_tensorVecQ (P Q : Matrix (Fin 3) (Fin 3) ℂ) (u v : Qudit 3) :
    lrMap P Q (tensorVecQ u v) = tensorVecQ (P *ᵥ u) (Q *ᵥ v) := by
  ext ⟨a, b⟩
  simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk, tensorVecQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private noncomputable def lrEquiv (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    TwoQudit 3 ≃ₗ[ℂ] TwoQudit 3 where
  toFun := lrMap P Q
  invFun := lrMap P⁻¹ Q⁻¹
  left_inv M := by rw [lrMap_comp, Matrix.nonsing_inv_mul _ hP, Matrix.nonsing_inv_mul _ hQ, lrMap_one]
  right_inv M := by rw [lrMap_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMap_one]
  map_add' := map_add (lrMap P Q)
  map_smul' := map_smul (lrMap P Q)

/-- Left-contraction kernel `Kz K z := { M ∈ K | zᵀ M = 0 }`. -/
private def Kz (K : Submodule ℂ (TwoQudit 3)) (z : Qudit 3) : Submodule ℂ (TwoQudit 3) where
  carrier := { M | M ∈ K ∧ ∀ b : Fin 3, ∑ a : Fin 3, z a * M (a, b) = 0 }
  add_mem' {M N} hM hN := ⟨K.add_mem hM.1 hN.1, fun b => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hM.2 b, hN.2 b, add_zero]⟩
  zero_mem' := ⟨K.zero_mem, fun _ => by simp⟩
  smul_mem' α {M} hM := ⟨K.smul_mem α hM.1, fun b => by
    have heq : (∑ a : Fin 3, z a * (α • M) (a, b)) = α * (∑ a : Fin 3, z a * M (a, b)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by simp; ring
    rw [heq, hM.2 b, mul_zero]⟩

private lemma Kz_comap_lrEquiv (K : Submodule ℂ (TwoQudit 3))
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det) (z : Qudit 3) :
    (Kz (K.comap (lrMap P Q)) z).map (lrMap P Q) = Kz K (P⁻¹ᵀ *ᵥ z) := by
  ext M; simp only [Submodule.mem_map]
  constructor
  · rintro ⟨N, ⟨hNK, hNz⟩, rfl⟩
    refine ⟨hNK, fun b => ?_⟩
    have hsum : (∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * lrMap P Q N (a, b)) =
        ∑ j : Fin 3, Q b j * (∑ i : Fin 3, z i * N (i, j)) := by
      -- `∑ a, (P⁻¹ᵀ z)_a * P_{a,i} = (Pᵀ P⁻¹ᵀ z)_i = z_i`!
      have hPinv : ∀ i : Fin 3, ∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * P a i = z i := fun i => by
        have h1 : (Pᵀ *ᵥ (P⁻¹ᵀ *ᵥ z)) i = z i := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hP,
            Matrix.transpose_one, Matrix.one_mulVec]
        rw [← h1]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      calc ∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * (∑ i : Fin 3, ∑ j : Fin 3, P a i * N (i, j) * Q b j)
          = ∑ j : Fin 3, Q b j * ∑ i : Fin 3, (∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * P a i) * N (i, j) := by
            simp only [Fin.sum_univ_three]; ring
        _ = ∑ j : Fin 3, Q b j * ∑ i : Fin 3, z i * N (i, j) := by
            refine Finset.sum_congr rfl fun j _ => congr_arg _ (Finset.sum_congr rfl fun i _ => by rw [hPinv i])
    rw [hsum]; exact Finset.sum_eq_zero fun j _ => by rw [hNz j, mul_zero]
  · rintro ⟨hMK, hMz⟩
    refine ⟨lrMap P⁻¹ Q⁻¹ M, ⟨?_, ?_⟩, ?_⟩
    · change lrMap P Q (lrMap P⁻¹ Q⁻¹ M) ∈ K
      rw [lrMap_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMap_one]; exact hMK
    · intro j
      have hQinv : ∀ b : Fin 3, ∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * M (a, b) = 0 := hMz
      have hsum : (∑ i : Fin 3, z i * lrMap P⁻¹ Q⁻¹ M (i, j)) =
          ∑ b : Fin 3, Q⁻¹ j b * (∑ a : Fin 3, (P⁻¹ᵀ *ᵥ z) a * M (a, b)) := by
        simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Fin.sum_univ_three]; ring
      rw [hsum]; exact Finset.sum_eq_zero fun b _ => by rw [hQinv b, mul_zero]
    · rw [lrMap_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMap_one]

private lemma poly_eq_zero_of_eval_zero_off_delta (Δ P : Polynomial ℂ) (hΔ0 : Δ.eval 0 = 1)
    (hvan : ∀ t : ℂ, Δ.eval t ≠ 0 → P.eval t = 0) : P = 0 := by
  have hmul : P * Δ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot (P * Δ)
    refine Set.infinite_univ.mono fun t _ => ?_
    change (P * Δ).IsRoot t
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul]
    by_cases h0 : Δ.eval t = 0
    · rw [h0, mul_zero]
    · rw [hvan t h0, zero_mul]
  have hΔne : Δ ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hΔ0; exact zero_ne_one hΔ0
  exact (mul_eq_zero.mp hmul).resolve_right hΔne

private lemma rank1_cramer_pullback (K : Submodule ℂ (TwoQudit 3))
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hres :
      (∃ S : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ K.comap (lrMap P Q) ≤ tensorSubspace S ⊤) ∨
      (∃ X : Submodule ℂ (Qudit 3), Module.finrank ℂ X = 2 ∧ ∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x ∈ X, tensorVecQ x v₀ ∈ K.comap (lrMap P Q)) ∨
      (∃ S Y : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ Module.finrank ℂ Y = 2 ∧
        3 ≤ Module.finrank ℂ ↥(K.comap (lrMap P Q) ⊓ tensorSubspace S Y))) :
    (∃ S : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ K ≤ tensorSubspace S ⊤) ∨
    (∃ X : Submodule ℂ (Qudit 3), Module.finrank ℂ X = 2 ∧ ∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x ∈ X, tensorVecQ x v₀ ∈ K) ∨
    (∃ S Y : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ Module.finrank ℂ Y = 2 ∧
      3 ≤ Module.finrank ℂ ↥(K ⊓ tensorSubspace S Y)) := by
  let eP : Qudit 3 ≃ₗ[ℂ] Qudit 3 :=
    { toFun := P.mulVecLin, invFun := P⁻¹.mulVecLin,
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP],
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP],
      map_add' := map_add _, map_smul' := map_smul _ }
  let eQ : Qudit 3 ≃ₗ[ℂ] Qudit 3 :=
    { toFun := Q.mulVecLin, invFun := Q⁻¹.mulVecLin,
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ],
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ],
      map_add' := map_add _, map_smul' := map_smul _ }
  let eLR := lrEquiv P Q hP hQ
  have hmap_ten : ∀ (S Y : Submodule ℂ (Qudit 3)) (M : TwoQudit 3),
      M ∈ tensorSubspace S Y → lrMap P Q M ∈ tensorSubspace (S.map eP.toLinearMap) (Y.map eQ.toLinearMap) := by
    intro S Y M hM; rw [mem_tensorSubspace_iff_slices] at hM ⊢
    refine ⟨fun b => ?_, fun a => ?_⟩
    · have heq : (fun a => lrMap P Q M (a, b)) = ∑ j : Fin 3, Q b j • eP (fun i => M (i, j)) := by
        ext a; simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk, eP, LinearEquiv.coe_mk,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]; ring
      rw [heq]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨_, hM.1 j, rfl⟩
    · have heq : (fun b => lrMap P Q M (a, b)) = ∑ i : Fin 3, P a i • eQ (fun j => M (i, j)) := by
        ext b; simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk, eQ, LinearEquiv.coe_mk,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]; ring
      rw [heq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨_, hM.2 i, rfl⟩
  rcases hres with ⟨S, hdimS, hsub⟩ | ⟨X, hdimX, v₀, hv₀, hXv⟩ | ⟨S, Y, hdimS, hdimY, h3⟩
  · left; refine ⟨S.map eP.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hdimS], fun M hM => ?_⟩
    have hMinv : lrMap P⁻¹ Q⁻¹ M ∈ K.comap (lrMap P Q) := by
      change lrMap P Q (lrMap P⁻¹ Q⁻¹ M) ∈ K
      rw [lrMap_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMap_one]; exact hM
    have h1 := hmap_ten S ⊤ _ (hsub hMinv)
    rw [lrMap_comp, Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQ, lrMap_one] at h1
    have htop : (⊤ : Submodule ℂ (Qudit 3)).map eQ.toLinearMap = ⊤ := by
      rw [eq_top_iff]; intro v _; exact ⟨eQ.symm v, trivial, eQ.apply_symm_apply v⟩
    rwa [htop] at h1
  · right; left
    refine ⟨X.map eP.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hdimX], eQ v₀,
      fun h0 => hv₀ (eQ.injective (by rw [h0, map_zero])), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hXv x hx; change lrMap P Q (tensorVecQ x v₀) ∈ K at h1
    rwa [lrMap_tensorVecQ] at h1
  · right; right
    refine ⟨S.map eP.toLinearMap, Y.map eQ.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hdimS],
      by rw [LinearEquiv.finrank_map_eq, hdimY], ?_⟩
    have hle : (K.comap (lrMap P Q) ⊓ tensorSubspace S Y).map eLR.toLinearMap ≤
        K ⊓ tensorSubspace (S.map eP.toLinearMap) (Y.map eQ.toLinearMap) := by
      rintro _ ⟨M, ⟨hMK', hMSY⟩, rfl⟩
      exact ⟨hMK', hmap_ten S Y M hMSY⟩
    have hfin := Submodule.finrank_mono hle
    rw [LinearEquiv.finrank_map_eq] at hfin; omega

private lemma rank1_cramer_canon (K' : Submodule ℂ (TwoQudit 3))
    (hdim' : Module.finrank ℂ K' = 4)
    (hKz' : Kz K' (Pi.single 2 1) = Submodule.span ℂ {(fun p : Fin 3 × Fin 3 => if p = (0, 0) then (1 : ℂ) else 0)}) :
    let E00 : TwoQudit 3 := fun p => if p = (0, 0) then 1 else 0
    ∃ M1 M2 M3 : TwoQudit 3,
      M1 ∈ K' ∧ M2 ∈ K' ∧ M3 ∈ K' ∧
      M1 (0, 0) = 0 ∧ M2 (0, 0) = 0 ∧ M3 (0, 0) = 0 ∧
      (∀ b : Fin 3, M1 (2, b) = if b = 0 then 1 else 0) ∧
      (∀ b : Fin 3, M2 (2, b) = if b = 1 then 1 else 0) ∧
      (∀ b : Fin 3, M3 (2, b) = if b = 2 then 1 else 0) ∧
      LinearIndependent ℂ ![E00, M1, M2, M3] ∧
      K' = Submodule.span ℂ {E00, M1, M2, M3} := by
  let E00 : TwoQudit 3 := fun p => if p = (0, 0) then 1 else 0
  let row2 : K' →ₗ[ℂ] Qudit 3 :=
    { toFun := fun M b => M.val (2, b), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker_eq : (LinearMap.ker row2).map K'.subtype = Kz K' (Pi.single 2 1) := by
    ext M; simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨N, hN⟩, hN2, rfl⟩; refine ⟨hN, fun b => ?_⟩
      have hb := congr_fun hN2 b; simp [Fin.sum_univ_three, row2] at hb ⊢; exact hb
    · rintro ⟨hMK, hM2⟩; refine ⟨⟨M, hMK⟩, ?_, rfl⟩
      ext b; have hb := hM2 b; simp [Fin.sum_univ_three, row2] at hb ⊢; exact hb
  have hker_dim' : Module.finrank ℂ (LinearMap.ker row2) = 1 := by
    have h1 := (Submodule.equivMapOfInjective K'.subtype Subtype.val_injective (LinearMap.ker row2)).finrank_eq
    rw [hker_eq, hKz', finrank_span_singleton (fun h0 => by have := congr_fun h0 (0, 0); simp at this)] at h1
    exact h1
  have hsurj : Function.Surjective row2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker row2
    rw [hdim', hker_dim'] at hrn
    have htop : LinearMap.range row2 = ⊤ := Submodule.eq_top_of_finrank_eq (by simp; omega)
    exact LinearMap.range_eq_top.mp htop
  have hE00_K' : E00 ∈ K' := (hKz'.symm ▸ Submodule.subset_span rfl : E00 ∈ Kz K' (Pi.single 2 1)).1
  obtain ⟨M1a, hM1a⟩ := hsurj (Pi.single 0 1)
  obtain ⟨M2a, hM2a⟩ := hsurj (Pi.single 1 1)
  obtain ⟨M3a, hM3a⟩ := hsurj (Pi.single 2 1)
  let M1 := M1a.val - M1a.val (0, 0) • E00
  let M2 := M2a.val - M2a.val (0, 0) • E00
  let M3 := M3a.val - M3a.val (0, 0) • E00
  have hM1_m : M1 ∈ K' := K'.sub_mem M1a.2 (K'.smul_mem _ hE00_K')
  have hM2_m : M2 ∈ K' := K'.sub_mem M2a.2 (K'.smul_mem _ hE00_K')
  have hM3_m : M3 ∈ K' := K'.sub_mem M3a.2 (K'.smul_mem _ hE00_K')
  have hM1_2 : ∀ b, M1 (2, b) = if b = 0 then 1 else 0 := fun b => by
    have := congr_fun hM1a b; simpa [M1, E00, row2, Pi.single_apply] using this
  have hM2_2 : ∀ b, M2 (2, b) = if b = 1 then 1 else 0 := fun b => by
    have := congr_fun hM2a b; simpa [M2, E00, row2, Pi.single_apply] using this
  have hM3_2 : ∀ b, M3 (2, b) = if b = 2 then 1 else 0 := fun b => by
    have := congr_fun hM3a b; simpa [M3, E00, row2, Pi.single_apply] using this
  have hli : LinearIndependent ℂ ![E00, M1, M2, M3] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [Fin.sum_univ_four, E00, M1, M2, M3] using congr_fun hc (0, 0)
    · simpa [Fin.sum_univ_four, E00, hM1_2 0, hM2_2 0, hM3_2 0] using congr_fun hc (2, 0)
    · simpa [Fin.sum_univ_four, E00, hM1_2 1, hM2_2 1, hM3_2 1] using congr_fun hc (2, 1)
    · simpa [Fin.sum_univ_four, E00, hM1_2 2, hM2_2 2, hM3_2 2] using congr_fun hc (2, 2)
  have hsp : K' = Submodule.span ℂ {E00, M1, M2, M3} := by
    have hle : Submodule.span ℂ {E00, M1, M2, M3} ≤ K' := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hset : Submodule.span ℂ {E00, M1, M2, M3} = Submodule.span ℂ (Set.range ![E00, M1, M2, M3]) := by
      congr 1; exact range_vec4 _ _ _ _
    rw [hset, finrank_span_eq_card hli, hdim']; simp
  exact ⟨M1, M2, M3, hM1_m, hM2_m, hM3_m, by simp [M1, E00], by simp [M2, E00], by simp [M3, E00],
    hM1_2, hM2_2, hM3_2, hli, hsp⟩

private lemma rank1_cramer_minors (K' : Submodule ℂ (TwoQudit 3)) (M1 M2 M3 : TwoQudit 3)
    (hrk' : ∀ z : Qudit 3, Module.finrank ℂ (Kz K' z) = 1 → ∀ N ∈ Kz K' z, ∃ u v : Qudit 3, N = tensorVecQ u v)
    (hE00 : (fun p : Fin 3 × Fin 3 => if p = (0, 0) then (1 : ℂ) else 0) ∈ K')
    (hM1 : M1 ∈ K') (hM2 : M2 ∈ K') (hM3 : M3 ∈ K')
    (h100 : M1 (0, 0) = 0) (h200 : M2 (0, 0) = 0) (h300 : M3 (0, 0) = 0)
    (h12 : ∀ b : Fin 3, M1 (2, b) = if b = 0 then 1 else 0)
    (h22 : ∀ b : Fin 3, M2 (2, b) = if b = 1 then 1 else 0)
    (h32 : ∀ b : Fin 3, M3 (2, b) = if b = 2 then 1 else 0)
    (hsp : K' = Submodule.span ℂ {(fun p : Fin 3 × Fin 3 => if p = (0, 0) then (1 : ℂ) else 0), M1, M2, M3})
    (t : ℂ) :
    let E00 : TwoQudit 3 := fun p => if p = (0, 0) then 1 else 0
    let a1 := M1 (0, 1); let b1 := M1 (0, 2); let a2 := M2 (0, 1); let b2 := M2 (0, 2)
    let a3 := M3 (0, 1); let b3 := M3 (0, 2)
    let Δ := (1 + t * a2) * (1 + t * b3) - t ^ 2 * a3 * b2
    Δ ≠ 0 →
    let x0 := Δ
    let x1 := -t * Δ
    let x2 := t ^ 2 * (a1 * (1 + t * b3) - t * a3 * b1)
    let x3 := t ^ 2 * (b1 * (1 + t * a2) - t * a1 * b2)
    let Nt : TwoQudit 3 := x0 • E00 + x1 • M1 + x2 • M2 + x3 • M3
    ∀ r1 r2 c1 c2 : Fin 3, Nt (r1, c1) * Nt (r2, c2) - Nt (r1, c2) * Nt (r2, c1) = 0 := by
  intro E00 a1 b1 a2 b2 a3 b3 Δ hΔ x0 x1 x2 x3 Nt r1 r2 c1 c2
  let zt : Qudit 3 := fun i => if i = 0 then t else if i = 2 then 1 else 0
  have hNt_mem : Nt ∈ Kz K' zt := by
    refine ⟨K'.add_mem (K'.add_mem (K'.add_mem (K'.smul_mem _ hE00) (K'.smul_mem _ hM1)) (K'.smul_mem _ hM2)) (K'.smul_mem _ hM3), fun b => ?_⟩
    rw [Fin.sum_univ_three]
    have hz0 : zt 0 = t := rfl
    have hz1 : zt 1 = 0 := rfl
    have hz2 : zt 2 = 1 := rfl
    rw [hz0, hz1, hz2, zero_mul, add_zero, one_mul]
    fin_cases b
    · have h0 : Nt (0, 0) = x0 := by simp [Nt, E00, h100, h200, h300]
      have h2 : Nt (2, 0) = x1 := by simp [Nt, E00, h12 0, h22 0, h32 0]
      change t * Nt (0, 0) + Nt (2, 0) = 0
      rw [h0, h2]; dsimp [x0, x1]; ring
    · have h0 : Nt (0, 1) = x1 * a1 + x2 * a2 + x3 * a3 := by simp [Nt, E00, a1, a2, a3]
      have h2 : Nt (2, 1) = x2 := by simp [Nt, E00, h12 1, h22 1, h32 1]
      change t * Nt (0, 1) + Nt (2, 1) = 0
      rw [h0, h2]; dsimp [x1, x2, x3, Δ]; ring
    · have h0 : Nt (0, 2) = x1 * b1 + x2 * b2 + x3 * b3 := by simp [Nt, E00, b1, b2, b3]
      have h2 : Nt (2, 2) = x3 := by simp [Nt, E00, h12 2, h22 2, h32 2]
      change t * Nt (0, 2) + Nt (2, 2) = 0
      rw [h0, h2]; dsimp [x1, x2, x3, Δ]; ring
  have hNt_ne : Nt ≠ 0 := fun h0 => hΔ (by
    have := congr_fun h0 (0, 0); simpa [Nt, E00, h100, h200, h300, x0] using this)
  have hdim_zt : Module.finrank ℂ (Kz K' zt) = 1 := by
    let ev00 : Kz K' zt →ₗ[ℂ] ℂ :=
      { toFun := fun M => M.val (0, 0), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hev_inj : Function.Injective ev00 := by
      rw [injective_iff_map_eq_zero]; intro ⟨M, hMK, hMz⟩ hM00
      have hM_comb : M = M (0, 0) • E00 + M (2, 0) • M1 + M (2, 1) • M2 + M (2, 2) • M3 := by
        have hex : ∃ y0 y1 y2 y3 : ℂ, M = y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3 := by
          rw [hsp] at hMK
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hMK
          · rintro _ (rfl | rfl | rfl | rfl)
            · exact ⟨1, 0, 0, 0, by simp [E00]⟩
            · exact ⟨0, 1, 0, 0, by simp⟩
            · exact ⟨0, 0, 1, 0, by simp⟩
            · exact ⟨0, 0, 0, 1, by simp⟩
          · exact ⟨0, 0, 0, 0, by simp⟩
          · rintro _ _ _ _ ⟨a0, b0, c0, d0, rfl⟩ ⟨a0', b0', c0', d0', rfl⟩
            exact ⟨a0 + a0', b0 + b0', c0 + c0', d0 + d0', by ext p; simp; ring⟩
          · rintro α _ _ ⟨a0, b0, c0, d0, rfl⟩
            exact ⟨α * a0, α * b0, α * c0, α * d0, by ext p; simp; ring⟩
        rcases hex with ⟨y0, y1, y2, y3, rfl⟩
        have e00 : (y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3) (0, 0) = y0 := by simp [E00, h100, h200, h300]
        have e20 : (y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3) (2, 0) = y1 := by simp [E00, h12 0, h22 0, h32 0]
        have e21 : (y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3) (2, 1) = y2 := by simp [E00, h12 1, h22 1, h32 1]
        have e22 : (y0 • E00 + y1 • M1 + y2 • M2 + y3 • M3) (2, 2) = y3 := by simp [E00, h12 2, h22 2, h32 2]
        rw [e00, e20, e21, e22]
      have hz0' := hMz 0; have hz1' := hMz 1; have hz2' := hMz 2
      simp only [Fin.sum_univ_three, zt, ite_true, ite_false, Fin.reduceEq,
        zero_mul, one_mul, add_zero] at hz0' hz1' hz2'
      have hM20 : M (2, 0) = 0 := by change M (0, 0) = 0 at hM00; rw [hM00, mul_zero, zero_add] at hz0'; exact hz0'
      have hM01 : M (0, 1) = M (2, 1) * a2 + M (2, 2) * a3 := by
        have := congr_fun hM_comb (0, 1); simp [E00, show M (0, 0) = 0 from hM00, hM20] at this; exact this
      have hM02 : M (0, 2) = M (2, 1) * b2 + M (2, 2) * b3 := by
        have := congr_fun hM_comb (0, 2); simp [E00, show M (0, 0) = 0 from hM00, hM20] at this; exact this
      rw [hM01] at hz1'; rw [hM02] at hz2'
      have hM21 : M (2, 1) = 0 := (mul_eq_zero.mp (show Δ * M (2, 1) = 0 by
        dsimp [Δ]; linear_combination (1 + t * b3) * hz1' - (t * a3) * hz2')).resolve_left hΔ
      have hM22 : M (2, 2) = 0 := (mul_eq_zero.mp (show Δ * M (2, 2) = 0 by
        dsimp [Δ]; linear_combination -(t * b2) * hz1' + (1 + t * a2) * hz2')).resolve_left hΔ
      apply Subtype.ext; change M = 0; rw [hM_comb, show M (0, 0) = 0 from hM00, hM20, hM21, hM22]; simp
    have hle1 : Module.finrank ℂ (Kz K' zt) ≤ 1 := by
      have := LinearMap.finrank_le_finrank_of_injective hev_inj; simpa using this
    have hge1 : 1 ≤ Module.finrank ℂ (Kz K' zt) := by
      have h1 := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hNt_mem))
      rw [finrank_span_singleton hNt_ne] at h1; exact h1
    omega
  obtain ⟨u, v, huv⟩ := hrk' zt hdim_zt Nt hNt_mem
  rw [huv]; simp only [tensorVecQ]; ring

/-- **Univariate Polynomial Cramer Rank-1 Classification**:
    If `dim K = 4`, `∃ z₀, dim Kz K z₀ = 1`, and for EVERY `z` with `dim Kz K z = 1`,
    every `N ∈ Kz K z` has rank `≤ 1` (`∃ u v, N = u ⊗ v`), then `K` MUST satisfy one of:
    1. 2D row support (`K ≤ S ⊗ ℂ³`),
    2. `X₂ ⊗ v₀ ⊆ K` (`dim X₂ = 2`, `v₀ ≠ 0`), or
    3. `3 ≤ dim(K ⊓ S ⊗ Y₂)` (`dim S = dim Y₂ = 2`)! -/
private lemma rank1_cramer_classify (K : Submodule ℂ (TwoQudit 3))
    (hdimK : Module.finrank ℂ K = 4)
    (hz₀ : ∃ z₀ : Qudit 3, Module.finrank ℂ (Kz K z₀) = 1)
    (hrk1 : ∀ z : Qudit 3, Module.finrank ℂ (Kz K z) = 1 → ∀ N ∈ Kz K z, ∃ u v : Qudit 3, N = tensorVecQ u v) :
    (∃ S : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ K ≤ tensorSubspace S ⊤) ∨
    (∃ X : Submodule ℂ (Qudit 3), Module.finrank ℂ X = 2 ∧ ∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x ∈ X, tensorVecQ x v₀ ∈ K) ∨
    (∃ S Y : Submodule ℂ (Qudit 3), Module.finrank ℂ S = 2 ∧ Module.finrank ℂ Y = 2 ∧
      3 ≤ Module.finrank ℂ ↥(K ⊓ tensorSubspace S Y)) := by
  classical
  -- Step 1: Normalize `z₀ ↦ e₂` and `N₀ ↦ E₀₀` via independent `(P₀, Q₀)`!
  rcases hz₀ with ⟨z₀, hz₀_dim⟩
  have hz₀_pos : 0 < Module.finrank ℂ (Kz K z₀) := by omega
  rw [Module.finrank_pos_iff] at hz₀_pos
  obtain ⟨⟨N₀, hN₀_mem⟩, hN₀_ne⟩ := exists_ne (0 : Kz K z₀)
  have hN₀_ne0 : N₀ ≠ 0 := fun h0 => hN₀_ne (Subtype.ext h0)
  obtain ⟨u₀, v₀, hN₀_eq⟩ := hrk1 z₀ hz₀_dim N₀ hN₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h0 => hN₀_ne0 (by rw [hN₀_eq, h0]; ext ⟨a, b⟩; simp [tensorVecQ])
  have hv₀_ne : v₀ ≠ 0 := fun h0 => hN₀_ne0 (by rw [hN₀_eq, h0]; ext ⟨a, b⟩; simp [tensorVecQ])
  have hz₀_ne : z₀ ≠ 0 := fun h0 => by
    have heq : Kz K z₀ = K := by ext M; simp [Kz, h0]
    rw [heq, hdimK] at hz₀_dim; omega
  have hzu₀ : z₀ ⬝ᵥ u₀ = 0 := by
    have hex_b : ∃ b : Fin 3, v₀ b ≠ 0 := by by_contra hall; push Not at hall; exact hv₀_ne (funext hall)
    rcases hex_b with ⟨b, hb⟩
    have h1 := hN₀_mem.2 b; rw [hN₀_eq] at h1
    have h2 : (∑ a : Fin 3, z₀ a * (u₀ a * v₀ b)) = (z₀ ⬝ᵥ u₀) * v₀ b := by
      simp only [dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    exact (mul_eq_zero.mp (h2.symm.trans h1)).resolve_right hb
  -- Build invertible `P₀` with `P₀ *ᵥ e₀ = u₀` and `P₀ᵀ *ᵥ z₀ = e₂`!
  let zFun : Qudit 3 →ₗ[ℂ] ℂ :=
    { toFun := fun x => z₀ ⬝ᵥ x, map_add' := fun _ _ => dotProduct_add _ _ _, map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hzFun_surj : Function.Surjective zFun := by
    have hex_a : ∃ a : Fin 3, z₀ a ≠ 0 := by by_contra hall; push Not at hall; exact hz₀_ne (funext hall)
    rcases hex_a with ⟨a, ha⟩
    intro c; refine ⟨(c * (z₀ a)⁻¹) • Pi.single a 1, ?_⟩
    simp only [zFun, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, mul_one]; field_simp [ha]
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hker_dim : Module.finrank ℂ (LinearMap.ker zFun) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker zFun
    rw [LinearMap.range_eq_top.mpr hzFun_surj, finrank_top] at hrn; simp at hrn; omega
  have hex_u1 : ∃ u₁ ∈ LinearMap.ker zFun, u₁ ∉ Submodule.span ℂ {u₀} := by
    by_contra hall; push Not at hall
    have hle : LinearMap.ker zFun ≤ Submodule.span ℂ {u₀} := fun x hx => hall x hx
    have := Submodule.finrank_mono hle; rw [finrank_span_singleton hu₀_ne, hker_dim] at this; omega
  rcases hex_u1 with ⟨u₁, hu₁_ker, hu₁_not⟩
  obtain ⟨u₂, hu₂_eq⟩ := hzFun_surj 1
  have hP0_li : LinearIndependent ℂ ![u₀, u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc2 : c 2 = 0 := by
      have h1 := congr_arg zFun hc
      rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, map_zero] at h1
      have hz0' : zFun (![u₀, u₁, u₂] 0) = 0 := hzu₀
      have hz1' : zFun (![u₀, u₁, u₂] 1) = 0 := hu₁_ker
      have hz2' : zFun (![u₀, u₁, u₂] 2) = 1 := hu₂_eq
      rw [hz0', hz1', hz2'] at h1; simpa using h1
    have hc1 : c 1 = 0 := by
      by_contra h1ne; apply hu₁_not
      rw [Submodule.mem_span_singleton]; refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
      ext i; have hi := congr_fun hc i
      simp only [Fin.sum_univ_three, hc2, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢
      apply mul_left_cancel₀ h1ne; field_simp [h1ne]; linear_combination -hi
    have hc0 : c 0 = 0 := by
      simp only [Fin.sum_univ_three, hc1, hc2, zero_smul, add_zero, Matrix.cons_val_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right hu₀_ne
    intro i; fin_cases i <;> assumption
  let P₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![u₀, u₁, u₂] j) i
  have hP₀ : IsUnit P₀.det := isUnit_det_of_cols_li u₀ u₁ u₂ hP0_li
  -- Build invertible `Q₀` with `Q₀ *ᵥ e₀ = v₀`!
  obtain ⟨Vc, hVc⟩ := Submodule.exists_isCompl (Submodule.span ℂ ({v₀} : Set (Qudit 3)))
  have hdimVc : Module.finrank ℂ Vc = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hVc
    rw [finrank_span_singleton hv₀_ne] at hsum; simp at hsum; omega
  let bVc : Module.Basis (Fin 2) ℂ Vc := Module.finBasisOfFinrankEq ℂ Vc hdimVc
  have hQ0_li : LinearIndependent ℂ ![v₀, (bVc 0).val, (bVc 1).val] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmem : c 0 • v₀ ∈ Submodule.span ℂ ({v₀} : Set (Qudit 3)) ⊓ Vc := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      have heq : c 0 • v₀ = (-c 1) • (bVc 0).val + (-c 2) • (bVc 1).val := by
        ext i; have hi := congr_fun hc i
        have hv0 : (![v₀, (bVc 0).val, (bVc 1).val] : Fin 3 → Qudit 3) 0 = v₀ := rfl
        have hv1 : (![v₀, (bVc 0).val, (bVc 1).val] : Fin 3 → Qudit 3) 1 = (bVc 0).val := rfl
        have hv2 : (![v₀, (bVc 0).val, (bVc 1).val] : Fin 3 → Qudit 3) 2 = (bVc 1).val := rfl
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hv0, hv1, hv2] at hi ⊢
        linear_combination hi
      rw [heq]; exact Vc.add_mem (Vc.smul_mem _ (bVc 0).2) (Vc.smul_mem _ (bVc 1).2)
    rw [hVc.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hmem).resolve_right hv₀_ne
    have h12 : ∀ j : Fin 2, (![c 1, c 2] j) = 0 :=
      Fintype.linearIndependent_iff.mp bVc.linearIndependent ![c 1, c 2] (Subtype.ext (by
        simp only [Fin.sum_univ_three, hc0, zero_smul, zero_add, Matrix.cons_val_one, Matrix.cons_val_two] at hc
        simpa [Fin.sum_univ_two] using hc))
    intro i; fin_cases i; exact hc0; exact h12 0; exact h12 1
  let Q₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![v₀, (bVc 0).val, (bVc 1).val] j) i
  have hQ₀ : IsUnit Q₀.det := isUnit_det_of_cols_li _ _ _ hQ0_li
  -- Now work in `K₁ := K.comap (lrMap P₀ Q₀)`, pulling back at the end via `rank1_cramer_pullback`!
  refine rank1_cramer_pullback K P₀ Q₀ hP₀ hQ₀ ?_
  let K₁ : Submodule ℂ (TwoQudit 3) := K.comap (lrMap P₀ Q₀)
  -- Check `dim K₁ = 4`, `hrk1` for `K₁`, and `Kz K₁ e₂ = span { E₀₀ }`!
  have hdimK₁ : Module.finrank ℂ K₁ = 4 := by
    have heq : K₁ = K.map (lrEquiv P₀ Q₀ hP₀ hQ₀).symm.toLinearMap := by
      ext M; simp only [K₁, Submodule.mem_comap, Submodule.mem_map]
      constructor
      · intro hM; exact ⟨lrMap P₀ Q₀ M, hM, (lrEquiv P₀ Q₀ hP₀ hQ₀).left_inv M⟩
      · rintro ⟨N, hN, rfl⟩; change lrMap P₀ Q₀ ((lrEquiv P₀ Q₀ hP₀ hQ₀).symm N) ∈ K
        rw [show lrMap P₀ Q₀ ((lrEquiv P₀ Q₀ hP₀ hQ₀).symm N) = N from (lrEquiv P₀ Q₀ hP₀ hQ₀).apply_symm_apply N]; exact hN
    rw [heq, LinearEquiv.finrank_map_eq, hdimK]
  have hrk1_1 : ∀ z : Qudit 3, Module.finrank ℂ (Kz K₁ z) = 1 → ∀ N ∈ Kz K₁ z, ∃ u v : Qudit 3, N = tensorVecQ u v := by
    intro z hdimz N hN
    have hmap := Kz_comap_lrEquiv K P₀ Q₀ hP₀ hQ₀ z
    have hdim_img : Module.finrank ℂ (Kz K (P₀⁻¹ᵀ *ᵥ z)) = 1 := by
      rw [← hmap]; change Module.finrank ℂ ↥((Kz K₁ z).map (lrEquiv P₀ Q₀ hP₀ hQ₀).toLinearMap) = 1
      rw [LinearEquiv.finrank_map_eq, hdimz]
    have hmem_img : lrMap P₀ Q₀ N ∈ Kz K (P₀⁻¹ᵀ *ᵥ z) := hmap ▸ ⟨N, hN, rfl⟩
    obtain ⟨u, v, huv⟩ := hrk1 (P₀⁻¹ᵀ *ᵥ z) hdim_img (lrMap P₀ Q₀ N) hmem_img
    refine ⟨P₀⁻¹ *ᵥ u, Q₀⁻¹ *ᵥ v, ?_⟩
    have h1 := congr_arg (lrMap P₀⁻¹ Q₀⁻¹) huv
    rw [lrMap_comp, Matrix.nonsing_inv_mul _ hP₀, Matrix.nonsing_inv_mul _ hQ₀, lrMap_one, lrMap_tensorVecQ] at h1
    exact h1
  let E00 : TwoQudit 3 := fun p => if p = (0, 0) then 1 else 0
  have hP0T_z0 : P₀⁻¹ᵀ *ᵥ Pi.single 2 1 = z₀ := by
    have h1 : P₀ᵀ *ᵥ z₀ = Pi.single 2 1 := by
      have hc0 : (![u₀, u₁, u₂] : Fin 3 → Qudit 3) 0 = u₀ := rfl
      have hc1 : (![u₀, u₁, u₂] : Fin 3 → Qudit 3) 1 = u₁ := rfl
      have hc2 : (![u₀, u₁, u₂] : Fin 3 → Qudit 3) 2 = u₂ := rfl
      ext j; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · have h := hzu₀; simp only [dotProduct, Fin.sum_univ_three] at h
        simp only [P₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_three, hc0, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
        linear_combination h
      · have h : z₀ ⬝ᵥ u₁ = 0 := hu₁_ker; simp only [dotProduct, Fin.sum_univ_three] at h
        simp only [P₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_three, hc1, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
        linear_combination h
      · have h : z₀ ⬝ᵥ u₂ = 1 := hu₂_eq; simp only [dotProduct, Fin.sum_univ_three] at h
        simp only [P₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_three, hc2, Pi.single_apply, ↓reduceIte]
        linear_combination h
    rw [← h1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hP₀,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hK1_e2_dim : Module.finrank ℂ (Kz K₁ (Pi.single 2 1)) = 1 := by
    have hmap := Kz_comap_lrEquiv K P₀ Q₀ hP₀ hQ₀ (Pi.single 2 1)
    rw [hP0T_z0] at hmap
    have hfin := congr_arg (fun S : Submodule ℂ (TwoQudit 3) => Module.finrank ℂ S) hmap
    change Module.finrank ℂ ↥((Kz K₁ (Pi.single 2 1)).map (lrEquiv P₀ Q₀ hP₀ hQ₀).toLinearMap) = _ at hfin
    rw [LinearEquiv.finrank_map_eq, hz₀_dim] at hfin; exact hfin
  have hE00_in : E00 ∈ Kz K₁ (Pi.single 2 1) := by
    have hten : E00 = tensorVecQ (Pi.single 0 1) (Pi.single 0 1) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E00, tensorVecQ]
    refine ⟨?_, fun b => by simp [E00, Fin.sum_univ_three]⟩
    change lrMap P₀ Q₀ E00 ∈ K
    rw [hten, lrMap_tensorVecQ]
    have hPe0 : P₀ *ᵥ Pi.single 0 1 = u₀ := by ext i; simp [P₀, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hQe0 : Q₀ *ᵥ Pi.single 0 1 = v₀ := by ext i; simp [Q₀, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hPe0, hQe0, ← hN₀_eq]; exact hN₀_mem.1
  have hKz1_eq : Kz K₁ (Pi.single 2 1) = Submodule.span ℂ {E00} := by
    refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hE00_in)) ?_).symm
    rw [finrank_span_singleton (fun h0 => by have := congr_fun h0 (0, 0); simp [E00] at this), hK1_e2_dim]
  have hcanon := rank1_cramer_canon
  have hcramer_minors : ∀ (K' : Submodule ℂ (TwoQudit 3)) (M1 M2 M3 : TwoQudit 3),
      (∀ z : Qudit 3, Module.finrank ℂ (Kz K' z) = 1 → ∀ N ∈ Kz K' z, ∃ u v : Qudit 3, N = tensorVecQ u v) →
      E00 ∈ K' → M1 ∈ K' → M2 ∈ K' → M3 ∈ K' →
      M1 (0, 0) = 0 → M2 (0, 0) = 0 → M3 (0, 0) = 0 →
      (∀ b : Fin 3, M1 (2, b) = if b = 0 then 1 else 0) →
      (∀ b : Fin 3, M2 (2, b) = if b = 1 then 1 else 0) →
      (∀ b : Fin 3, M3 (2, b) = if b = 2 then 1 else 0) →
      LinearIndependent ℂ ![E00, M1, M2, M3] →
      K' = Submodule.span ℂ {E00, M1, M2, M3} →
      ∀ (t : ℂ),
        let a1 := M1 (0, 1); let b1 := M1 (0, 2); let a2 := M2 (0, 1); let b2 := M2 (0, 2)
        let a3 := M3 (0, 1); let b3 := M3 (0, 2)
        let Δ := (1 + t * a2) * (1 + t * b3) - t ^ 2 * a3 * b2
        Δ ≠ 0 →
        let x0 := Δ
        let x1 := -t * Δ
        let x2 := t ^ 2 * (a1 * (1 + t * b3) - t * a3 * b1)
        let x3 := t ^ 2 * (b1 * (1 + t * a2) - t * a1 * b2)
        let Nt : TwoQudit 3 := x0 • E00 + x1 • M1 + x2 • M2 + x3 • M3
        ∀ r1 r2 c1 c2 : Fin 3, Nt (r1, c1) * Nt (r2, c2) - Nt (r1, c2) * Nt (r2, c1) = 0 :=
    fun K' M1 M2 M3 hrk' hE00 hM1 hM2 hM3 h100 h200 h300 h12 h22 h32 _ hsp t =>
      rank1_cramer_minors K' M1 M2 M3 hrk' hE00 hM1 hM2 hM3 h100 h200 h300 h12 h22 h32 hsp t
  -- Step 2: Apply `hcanon` and `hcramer_minors` to `K₁` → proves `d₁ = e₁ = 0`!
  obtain ⟨M1, M2, M3, hM1, hM2, hM3, h100, h200, h300, h12, h22, h32, hli1, hsp1⟩ :=
    hcanon K₁ hdimK₁ hKz1_eq
  let a1 := M1 (0, 1); let b1 := M1 (0, 2); let c1 := M1 (1, 0); let d1 := M1 (1, 1); let e1 := M1 (1, 2)
  let a2 := M2 (0, 1); let b2 := M2 (0, 2); let c2 := M2 (1, 0); let d2 := M2 (1, 1); let e2 := M2 (1, 2)
  let a3 := M3 (0, 1); let b3 := M3 (0, 2); let c3 := M3 (1, 0); let d3 := M3 (1, 1); let e3 := M3 (1, 2)
  let Δ1 : Polynomial ℂ :=
    Polynomial.C 1 + Polynomial.C (a2 + b3) * Polynomial.X + Polynomial.C (a2 * b3 - a3 * b2) * Polynomial.X ^ 2
  have hΔ1_eval : ∀ t : ℂ, Δ1.eval t = (1 + t * a2) * (1 + t * b3) - t ^ 2 * a3 * b2 := fun t => by
    simp [Δ1]; ring
  have hΔ1_0 : Δ1.eval 0 = 1 := by simp [Δ1]
  have hd1_zero : d1 = 0 := by
    -- Expand `min(0,1; 0,1)(t)` as `P : Polynomial ℂ`, whose `X^1` coeff is `-d1`!
    let x0p : Polynomial ℂ := Δ1
    let x1p : Polynomial ℂ := -Polynomial.X * Δ1
    let x2p : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.C a1 * (1 + Polynomial.C b3 * Polynomial.X) - Polynomial.X * Polynomial.C (a3 * b1))
    let x3p : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.C b1 * (1 + Polynomial.C a2 * Polynomial.X) - Polynomial.X * Polynomial.C (a1 * b2))
    let P : Polynomial ℂ :=
      x0p * (Polynomial.C d1 * x1p + Polynomial.C d2 * x2p + Polynomial.C d3 * x3p) -
      (Polynomial.C a1 * x1p + Polynomial.C a2 * x2p + Polynomial.C a3 * x3p) *
      (Polynomial.C c1 * x1p + Polynomial.C c2 * x2p + Polynomial.C c3 * x3p)
    have hP0 : P = 0 := poly_eq_zero_of_eval_zero_off_delta Δ1 P hΔ1_0 fun t ht => by
      rw [hΔ1_eval] at ht
      have hmin := hcramer_minors K₁ M1 M2 M3 hrk1_1 hE00_in.1 hM1 hM2 hM3 h100 h200 h300 h12 h22 h32 hli1 hsp1 t ht 0 1 0 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, E00, h100, h200, h300,
        Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add] at hmin
      simp only [P, x0p, x1p, x2p, x3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ1_eval]
      dsimp only [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3]
      linear_combination hmin
    have hc1 := congr_arg (fun q : Polynomial ℂ => q.coeff 1) hP0
    have hx0_0 : x0p.coeff 0 = 1 := by simp [x0p, Δ1, Polynomial.mul_coeff_zero]
    have hx1_0 : x1p.coeff 0 = 0 := by simp [x1p, Polynomial.mul_coeff_zero]
    have hx1_1 : x1p.coeff 1 = -1 := by
      rw [show x1p = -Polynomial.X * Δ1 from rfl, poly_coeff_one_mul]; simp [Δ1, Polynomial.mul_coeff_zero]
    have hx2_0 : x2p.coeff 0 = 0 := by
      rw [show x2p = Polynomial.X ^ 2 * _ from rfl, Polynomial.mul_coeff_zero, poly_X_sq_coeff_zero_one.1, zero_mul]
    have hx2_1 : x2p.coeff 1 = 0 := by
      rw [show x2p = Polynomial.X ^ 2 * _ from rfl, poly_coeff_one_mul,
        poly_X_sq_coeff_zero_one.1, poly_X_sq_coeff_zero_one.2]; ring
    have hx3_0 : x3p.coeff 0 = 0 := by
      rw [show x3p = Polynomial.X ^ 2 * _ from rfl, Polynomial.mul_coeff_zero, poly_X_sq_coeff_zero_one.1, zero_mul]
    have hx3_1 : x3p.coeff 1 = 0 := by
      rw [show x3p = Polynomial.X ^ 2 * _ from rfl, poly_coeff_one_mul,
        poly_X_sq_coeff_zero_one.1, poly_X_sq_coeff_zero_one.2]; ring
    have hcoeff1 : P.coeff 1 = -d1 := by
      simp only [P, Polynomial.coeff_sub, poly_coeff_one_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, hx0_0, hx1_0, hx1_1, hx2_0, hx2_1, hx3_0, hx3_1]
      ring
    rw [hcoeff1, Polynomial.coeff_zero] at hc1; linear_combination -hc1
  have he1_zero : e1 = 0 := by
    let x0p : Polynomial ℂ := Δ1
    let x1p : Polynomial ℂ := -Polynomial.X * Δ1
    let x2p : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.C a1 * (1 + Polynomial.C b3 * Polynomial.X) - Polynomial.X * Polynomial.C (a3 * b1))
    let x3p : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.C b1 * (1 + Polynomial.C a2 * Polynomial.X) - Polynomial.X * Polynomial.C (a1 * b2))
    let P : Polynomial ℂ :=
      x0p * (Polynomial.C e1 * x1p + Polynomial.C e2 * x2p + Polynomial.C e3 * x3p) -
      (Polynomial.C b1 * x1p + Polynomial.C b2 * x2p + Polynomial.C b3 * x3p) *
      (Polynomial.C c1 * x1p + Polynomial.C c2 * x2p + Polynomial.C c3 * x3p)
    have hP0 : P = 0 := poly_eq_zero_of_eval_zero_off_delta Δ1 P hΔ1_0 fun t ht => by
      rw [hΔ1_eval] at ht
      have hmin := hcramer_minors K₁ M1 M2 M3 hrk1_1 hE00_in.1 hM1 hM2 hM3 h100 h200 h300 h12 h22 h32 hli1 hsp1 t ht 0 1 0 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, E00, h100, h200, h300,
        Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add] at hmin
      simp only [P, x0p, x1p, x2p, x3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ1_eval]
      dsimp only [a1, a2, a3, b1, b2, b3, c1, c2, c3, e1, e2, e3]
      linear_combination hmin
    have hc1 := congr_arg (fun q : Polynomial ℂ => q.coeff 1) hP0
    have hx0_0 : x0p.coeff 0 = 1 := by simp [x0p, Δ1, Polynomial.mul_coeff_zero]
    have hx1_0 : x1p.coeff 0 = 0 := by simp [x1p, Polynomial.mul_coeff_zero]
    have hx1_1 : x1p.coeff 1 = -1 := by
      rw [show x1p = -Polynomial.X * Δ1 from rfl, poly_coeff_one_mul]; simp [Δ1, Polynomial.mul_coeff_zero]
    have hx2_0 : x2p.coeff 0 = 0 := by
      rw [show x2p = Polynomial.X ^ 2 * _ from rfl, Polynomial.mul_coeff_zero, poly_X_sq_coeff_zero_one.1, zero_mul]
    have hx2_1 : x2p.coeff 1 = 0 := by
      rw [show x2p = Polynomial.X ^ 2 * _ from rfl, poly_coeff_one_mul,
        poly_X_sq_coeff_zero_one.1, poly_X_sq_coeff_zero_one.2]; ring
    have hx3_0 : x3p.coeff 0 = 0 := by
      rw [show x3p = Polynomial.X ^ 2 * _ from rfl, Polynomial.mul_coeff_zero, poly_X_sq_coeff_zero_one.1, zero_mul]
    have hx3_1 : x3p.coeff 1 = 0 := by
      rw [show x3p = Polynomial.X ^ 2 * _ from rfl, poly_coeff_one_mul,
        poly_X_sq_coeff_zero_one.1, poly_X_sq_coeff_zero_one.2]; ring
    have hcoeff1 : P.coeff 1 = -e1 := by
      simp only [P, Polynomial.coeff_sub, poly_coeff_one_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, hx0_0, hx1_0, hx1_1, hx2_0, hx2_1, hx3_0, hx3_1]
      ring
    rw [hcoeff1, Polynomial.coeff_zero] at hc1; linear_combination -hc1
  -- Step 3: Split on `a1 = 0 ∧ b1 = 0`!
  by_cases hab1 : a1 = 0 ∧ b1 = 0
  · -- Case A: `M1 = (0, c1, 1) ⊗ e₀`, `E00 = e₀ ⊗ e₀` ⇒ `span{e₀, (0, c1, 1)} ⊗ e₀ ⊆ K₁` (Conclusion 2)!
    right; left
    let x₁ : Qudit 3 := ![0, c1, 1]
    let X : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), x₁}
    have hliX : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), x₁] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      · simpa [Fin.sum_univ_two, x₁] using congr_fun hg 0
      · simpa [Fin.sum_univ_two, x₁] using congr_fun hg 2
    have hdimX : Module.finrank ℂ X = 2 := by
      have hset : X = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), x₁]) := by
        dsimp only [X]; congr 1; exact range_vec2 _ _
      rw [hset, finrank_span_eq_card hliX]; simp
    refine ⟨X, hdimX, Pi.single 0 1, fun h0 => by have := congr_fun h0 0; simp at this, fun x hx => ?_⟩
    rw [Submodule.mem_span_pair] at hx; rcases hx with ⟨α, β, rfl⟩
    have hM1_eq : M1 = tensorVecQ x₁ (Pi.single 0 1) := by
      dsimp only [a1, b1, d1, e1] at hab1 hd1_zero he1_zero
      ext ⟨a, b⟩
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
        simp [tensorVecQ, x₁, h100, hab1.1, hab1.2, hd1_zero, he1_zero, h12 0, h12 1, h12 2, c1]
    have hE00_eq : E00 = tensorVecQ (Pi.single 0 1) (Pi.single 0 1) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E00, tensorVecQ]
    have heq : tensorVecQ (α • Pi.single 0 1 + β • x₁) (Pi.single 0 1) = α • E00 + β • M1 := by
      rw [hE00_eq, hM1_eq]; ext ⟨a, b⟩; simp [tensorVecQ]; ring
    rw [heq]; exact K₁.add_mem (K₁.smul_mem _ hE00_in.1) (K₁.smul_mem _ hM1)
  · -- Case B: `(a1, b1) ≠ (0, 0)`! Apply `(P₁, Q₁)` to put `a1 = 1, b1 = c1 = d1 = e1 = 0`!
    -- Choose `P₁ = ![![1, 0, 0], ![0, 1, c1], ![0, 0, 1]]` (`det P₁ = 1`) and
    -- `Q₁ = ![![1, 0, 0], ![0, q11, q12], ![0, q21, q22]]` so `Q₁ *ᵥ e₁ = ![0, a1, b1]`!
    let P₁ : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, c1], ![0, 0, 1]]
    have hP₁ : IsUnit P₁.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [P₁]
    let Q₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      if a1 = 0 then ![![1, 0, 0], ![0, 0, 1], ![0, b1, 0]]
      else ![![1, 0, 0], ![0, a1, 0], ![0, b1, 1]]
    have hQ₁ : IsUnit Q₁.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
      by_cases ha : a1 = 0
      · have hb : b1 ≠ 0 := fun hb => hab1 ⟨ha, hb⟩
        simp [Q₁, ha]; exact hb
      · simp [Q₁, ha]
    -- Pull back from `K₂ := K₁.comap (lrMap P₁ Q₁)` to `K₁` via `hpull` (actually compose `P₀*P₁`, `Q₀*Q₁` directly — or apply local `hpull1`)!
    -- Even cleaner: build `hpull1` for `K₁` by copying the 3-way pullback!
    refine rank1_cramer_pullback K₁ P₁ Q₁ hP₁ hQ₁ ?_
    let K₂ : Submodule ℂ (TwoQudit 3) := K₁.comap (lrMap P₁ Q₁)
    have hdimK₂ : Module.finrank ℂ K₂ = 4 := by
      have heq : K₂ = K₁.map (lrEquiv P₁ Q₁ hP₁ hQ₁).symm.toLinearMap := by
        ext M; simp only [K₂, Submodule.mem_comap, Submodule.mem_map]
        constructor
        · intro hM; exact ⟨lrMap P₁ Q₁ M, hM, (lrEquiv P₁ Q₁ hP₁ hQ₁).left_inv M⟩
        · rintro ⟨N, hN, rfl⟩; change lrMap P₁ Q₁ ((lrEquiv P₁ Q₁ hP₁ hQ₁).symm N) ∈ K₁
          rw [show lrMap P₁ Q₁ ((lrEquiv P₁ Q₁ hP₁ hQ₁).symm N) = N from (lrEquiv P₁ Q₁ hP₁ hQ₁).apply_symm_apply N]; exact hN
      rw [heq, LinearEquiv.finrank_map_eq, hdimK₁]
    have hrk1_2 : ∀ z : Qudit 3, Module.finrank ℂ (Kz K₂ z) = 1 → ∀ N ∈ Kz K₂ z, ∃ u v : Qudit 3, N = tensorVecQ u v := by
      intro z hdimz N hN
      have hmap := Kz_comap_lrEquiv K₁ P₁ Q₁ hP₁ hQ₁ z
      have hdim_img : Module.finrank ℂ (Kz K₁ (P₁⁻¹ᵀ *ᵥ z)) = 1 := by
        rw [← hmap]; change Module.finrank ℂ ↥((Kz K₂ z).map (lrEquiv P₁ Q₁ hP₁ hQ₁).toLinearMap) = 1
        rw [LinearEquiv.finrank_map_eq, hdimz]
      have hmem_img : lrMap P₁ Q₁ N ∈ Kz K₁ (P₁⁻¹ᵀ *ᵥ z) := hmap ▸ ⟨N, hN, rfl⟩
      obtain ⟨u, v, huv⟩ := hrk1_1 (P₁⁻¹ᵀ *ᵥ z) hdim_img (lrMap P₁ Q₁ N) hmem_img
      refine ⟨P₁⁻¹ *ᵥ u, Q₁⁻¹ *ᵥ v, ?_⟩
      have h1 := congr_arg (lrMap P₁⁻¹ Q₁⁻¹) huv
      rw [lrMap_comp, Matrix.nonsing_inv_mul _ hP₁, Matrix.nonsing_inv_mul _ hQ₁, lrMap_one, lrMap_tensorVecQ] at h1
      exact h1
    have hP1T_e2 : P₁⁻¹ᵀ *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
      have h1 : P₁ᵀ *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
        have hP1_2 : P₁ 2 = ![(0 : ℂ), 0, 1] := rfl
        have h001_0 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) 0 = 0 := rfl
        have h001_1 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) 1 = 0 := rfl
        have h001_2 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) 2 = 1 := rfl
        ext j; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hP1_2, h001_0, h001_1, h001_2]
      calc P₁⁻¹ᵀ *ᵥ Pi.single 2 1
          = P₁⁻¹ᵀ *ᵥ (P₁ᵀ *ᵥ Pi.single 2 1) := by rw [h1]
        _ = (P₁ * P₁⁻¹)ᵀ *ᵥ Pi.single 2 1 := by rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
        _ = Pi.single 2 1 := by rw [Matrix.mul_nonsing_inv _ hP₁, Matrix.transpose_one, Matrix.one_mulVec]
    have hE00_fix : lrMap P₁ Q₁ E00 = E00 := by
      by_cases ha : a1 = 0 <;>
      (ext ⟨a, b⟩
       rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
       rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
         simp [lrMap, P₁, Q₁, ha, E00, Fin.sum_univ_three])
    have hKz2_eq : Kz K₂ (Pi.single 2 1) = Submodule.span ℂ {E00} := by
      have hmap := Kz_comap_lrEquiv K₁ P₁ Q₁ hP₁ hQ₁ (Pi.single 2 1)
      rw [hP1T_e2, hKz1_eq] at hmap
      ext M; constructor
      · intro hM
        have h1 : lrMap P₁ Q₁ M ∈ Submodule.span ℂ {E00} := hmap ▸ ⟨M, hM, rfl⟩
        rw [Submodule.mem_span_singleton] at h1 ⊢; rcases h1 with ⟨α, hα⟩
        have hEq : lrMap P₁ Q₁ (α • E00) = lrMap P₁ Q₁ M := by rw [map_smul, hE00_fix, hα]
        exact ⟨α, (lrEquiv P₁ Q₁ hP₁ hQ₁).injective hEq⟩
      · intro hM; rw [Submodule.mem_span_singleton] at hM; rcases hM with ⟨α, rfl⟩
        have hE00_2 : E00 ∈ Kz K₂ (Pi.single 2 1) := by
          refine ⟨?_, fun b => by simp [E00, Fin.sum_univ_three]⟩
          change lrMap P₁ Q₁ E00 ∈ K₁; rw [hE00_fix]; exact hE00_in.1
        exact (Kz K₂ (Pi.single 2 1)).smul_mem α hE00_2
    -- Extract canonical basis `(N1, N2, N3)` of `K₂`!
    obtain ⟨N1, N2, N3, hN1, hN2, hN3, hN1_00, hN2_00, hN3_00, hN1_2, hN2_2, hN3_2, hli2, hsp2⟩ :=
      hcanon K₂ hdimK₂ hKz2_eq
    -- Notice `N1_exact := E₀₁ + E₂₀ ∈ K₂` satisfies `N1_exact(0,0)=0` and `row₂ = e₀`, so **`N1 = E₀₁ + E₂₀`**!
    let E01_20 : TwoQudit 3 := fun p => (if p = (0, 1) then 1 else 0) + (if p = (2, 0) then 1 else 0)
    have hE01_20_in : E01_20 ∈ K₂ := by
      change lrMap P₁ Q₁ E01_20 ∈ K₁
      have heq : lrMap P₁ Q₁ E01_20 = M1 := by
        have hd1' : M1 (1, 1) = 0 := hd1_zero
        have he1' : M1 (1, 2) = 0 := he1_zero
        by_cases ha : a1 = 0
        · have ha' : M1 (0, 1) = 0 := ha
          ext ⟨a, b⟩
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
            simp [lrMap, P₁, Q₁, ha, E01_20, Fin.sum_univ_three, h100, h12 0, h12 1, h12 2, hd1', he1', ha',
              show M1 (0, 2) = b1 from rfl, show M1 (1, 0) = c1 from rfl]
        · ext ⟨a, b⟩
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
            simp [lrMap, P₁, Q₁, ha, E01_20, Fin.sum_univ_three, h100, h12 0, h12 1, h12 2, hd1', he1',
              show M1 (0, 1) = a1 from rfl, show M1 (0, 2) = b1 from rfl, show M1 (1, 0) = c1 from rfl]
      rw [heq]; exact hM1
    have hN1_eq : N1 = E01_20 := by
      have hdiff : N1 - E01_20 ∈ Kz K₂ (Pi.single 2 1) := by
        refine ⟨K₂.sub_mem hN1 hE01_20_in, fun b => ?_⟩
        fin_cases b <;> simp [Fin.sum_univ_three, hN1_2 0, hN1_2 1, hN1_2 2, E01_20]
      rw [hKz2_eq, Submodule.mem_span_singleton] at hdiff; rcases hdiff with ⟨α, hα⟩
      have hα0 : α = 0 := by have := congr_fun hα (0, 0); simpa [E00, hN1_00, E01_20] using this
      rw [hα0, zero_smul] at hα; exact sub_eq_zero.mp hα.symm
    -- Now read off `d2' = e2' = 0`, `c2' = d3' * b2'`, `e3' * b2' = 0`, `b2' * c2' = 0`, `b2'^2 * c3' = 0` from ONLY TWO `2×2` minors of `N(t)`!
    let A2 := N2 (0, 1); let B2 := N2 (0, 2); let C2 := N2 (1, 0); let D2 := N2 (1, 1); let E2 := N2 (1, 2)
    let A3 := N3 (0, 1); let B3 := N3 (0, 2); let C3 := N3 (1, 0); let D3 := N3 (1, 1); let E3 := N3 (1, 2)
    let Δ2 : Polynomial ℂ :=
      Polynomial.C 1 + Polynomial.C (A2 + B3) * Polynomial.X + Polynomial.C (A2 * B3 - A3 * B2) * Polynomial.X ^ 2
    have hΔ2_eval : ∀ t : ℂ, Δ2.eval t = (1 + t * A2) * (1 + t * B3) - t ^ 2 * A3 * B2 := fun t => by simp [Δ2]; ring
    have hΔ2_0 : Δ2.eval 0 = 1 := by simp [Δ2]
    have hE00_K2 : E00 ∈ K₂ := (hKz2_eq.symm ▸ Submodule.subset_span rfl : E00 ∈ Kz K₂ (Pi.single 2 1)).1
    -- Minor `(0,1) × (0,1)` polynomial `P11`:
    let x2q : Polynomial ℂ := Polynomial.X ^ 2 * (1 + Polynomial.C B3 * Polynomial.X)
    let x3q : Polynomial ℂ := Polynomial.C (-B2) * Polynomial.X ^ 3
    -- Note `N(t)_{0, 1} = -t (1 + B3 t)` and `N(t)_{0, 2} = B2 t^2`!
    let P11 : Polynomial ℂ :=
      Δ2 * (Polynomial.C D2 * x2q + Polynomial.C D3 * x3q) +
      (Polynomial.X * (1 + Polynomial.C B3 * Polynomial.X)) * (Polynomial.C C2 * x2q + Polynomial.C C3 * x3q)
    have hP11_0 : P11 = 0 := poly_eq_zero_of_eval_zero_off_delta Δ2 P11 hΔ2_0 fun t ht => by
      rw [hΔ2_eval] at ht
      have hmin := hcramer_minors K₂ N1 N2 N3 hrk1_2 hE00_K2 hN1 hN2 hN3 hN1_00 hN2_00 hN3_00 hN1_2 hN2_2 hN3_2 hli2 hsp2 t ht 0 1 0 1
      rw [hN1_eq] at hmin
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, E00, E01_20, hN2_00, hN3_00,
        Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at hmin
      simp only [P11, x2q, x3q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ2_eval]
      dsimp only [A2, B2, C2, D2, A3, B3, C3, D3]
      linear_combination hmin
    have hP11_exp : P11 = Polynomial.C D2 * Polynomial.X ^ 2 +
        Polynomial.C (D2 * (A2 + 2 * B3) - D3 * B2 + C2) * Polynomial.X ^ 3 +
        Polynomial.C (D2 * (A2 * B3 - A3 * B2 + (A2 + B3) * B3) - D3 * B2 * (A2 + B3) + 2 * C2 * B3 - C3 * B2) * Polynomial.X ^ 4 +
        Polynomial.C ((A2 * B3 - A3 * B2) * (D2 * B3 - D3 * B2) + B3 * (C2 * B3 - C3 * B2)) * Polynomial.X ^ 5 := by
      apply Polynomial.funext; intro t
      simp only [P11, x2q, x3q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ2_eval]; ring
    have hD2 : D2 = 0 := by
      have hc2 := congr_arg (fun q : Polynomial ℂ => q.coeff 2) hP11_0
      rw [hP11_exp, Polynomial.coeff_zero] at hc2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hc2
      exact hc2
    have hC2_eq : C2 = D3 * B2 := by
      have hc3 := congr_arg (fun q : Polynomial ℂ => q.coeff 3) hP11_0
      rw [hP11_exp, hD2, Polynomial.coeff_zero] at hc3
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc3
      linear_combination hc3
    -- Minor `(0,1) × (0,2)` polynomial `P12`:
    let P12 : Polynomial ℂ :=
      Δ2 * (Polynomial.C E2 * x2q + Polynomial.C E3 * x3q) -
      (Polynomial.C B2 * Polynomial.X ^ 2) * (Polynomial.C C2 * x2q + Polynomial.C C3 * x3q)
    have hP12_0 : P12 = 0 := poly_eq_zero_of_eval_zero_off_delta Δ2 P12 hΔ2_0 fun t ht => by
      rw [hΔ2_eval] at ht
      have hmin := hcramer_minors K₂ N1 N2 N3 hrk1_2 hE00_K2 hN1 hN2 hN3 hN1_00 hN2_00 hN3_00 hN1_2 hN2_2 hN3_2 hli2 hsp2 t ht 0 1 0 2
      rw [hN1_eq] at hmin
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, E00, E01_20, hN2_00, hN3_00,
        Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at hmin
      simp only [P12, x2q, x3q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ2_eval]
      dsimp only [A2, B2, C2, E2, A3, B3, C3, E3]
      linear_combination hmin
    have hP12_exp : P12 = Polynomial.C E2 * Polynomial.X ^ 2 +
        Polynomial.C (E2 * (A2 + 2 * B3) - E3 * B2) * Polynomial.X ^ 3 +
        Polynomial.C (E2 * (A2 * B3 - A3 * B2 + (A2 + B3) * B3) - E3 * B2 * (A2 + B3) - B2 * C2) * Polynomial.X ^ 4 +
        Polynomial.C ((A2 * B3 - A3 * B2) * (E2 * B3 - E3 * B2) - B2 * (C2 * B3 - C3 * B2)) * Polynomial.X ^ 5 := by
      apply Polynomial.funext; intro t
      simp only [P12, x2q, x3q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hΔ2_eval]; ring
    have hE2 : E2 = 0 := by
      have hc2 := congr_arg (fun q : Polynomial ℂ => q.coeff 2) hP12_0
      rw [hP12_exp, Polynomial.coeff_zero] at hc2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hc2
      exact hc2
    have hE3B2 : E3 * B2 = 0 := by
      have hc3 := congr_arg (fun q : Polynomial ℂ => q.coeff 3) hP12_0
      rw [hP12_exp, hE2, Polynomial.coeff_zero] at hc3
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc3
      linear_combination -hc3
    have hB2C2 : B2 * C2 = 0 := by
      have hc4 := congr_arg (fun q : Polynomial ℂ => q.coeff 4) hP12_0
      rw [hP12_exp, hE2, Polynomial.coeff_zero] at hc4
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc4
      linear_combination -hc4 - (A2 + B3) * hE3B2
    have hB2sqC3 : B2 ^ 2 * C3 = 0 := by
      have hc5 := congr_arg (fun q : Polynomial ℂ => q.coeff 5) hP12_0
      rw [hP12_exp, hE2, Polynomial.coeff_zero] at hc5
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, zero_add] at hc5
      linear_combination hc5 + (A2 * B3 - A3 * B2) * hE3B2 + B3 * hB2C2
    -- Step 4: Final split on `B2`!
    by_cases hB2 : B2 ≠ 0
    · -- `B2 ≠ 0`: `C2 = D3 = E3 = C3 = 0` ⇒ row 1 of ALL 4 basis matrices is 0 ⇒ 2D row support (Conclusion 1)!
      have hC2 : C2 = 0 := (mul_eq_zero.mp hB2C2).resolve_left hB2
      have hD3 : D3 = 0 := (mul_eq_zero.mp (hC2_eq.symm.trans hC2)).resolve_right hB2
      have hE3 : E3 = 0 := (mul_eq_zero.mp hE3B2).resolve_right hB2
      have hC3 : C3 = 0 := (mul_eq_zero.mp hB2sqC3).resolve_left (pow_ne_zero 2 hB2)
      left
      let S02 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 2 1}
      have hdimS02 : Module.finrank ℂ S02 = 2 := by
        have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
          · simpa [Fin.sum_univ_two] using congr_fun hg 0
          · simpa [Fin.sum_univ_two] using congr_fun hg 2
        have hset : S02 = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)]) := by
          dsimp only [S02]; congr 1; exact range_vec2 _ _
        rw [hset, finrank_span_eq_card hli]; simp
      have hrow1_0 : ∀ M ∈ K₂, ∀ b : Fin 3, M (1, b) = 0 := by
        intro M hM; rw [hsp2] at hM
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
        · rintro _ (rfl | rfl | rfl | rfl) b
          · simp
          · rw [hN1_eq]; fin_cases b <;> simp [E01_20]
          · fin_cases b; exact hC2; exact hD2; exact hE2
          · fin_cases b; exact hC3; exact hD3; exact hE3
        · intro _; rfl
        · intro _ _ _ _ h1 h2 b; simp [h1 b, h2 b]
        · intro α _ _ h1 b; simp [h1 b]
      refine ⟨S02, hdimS02, fun M hM => (mem_tensorSubspace_iff_slices S02 ⊤ M).mpr ⟨fun b => ?_, fun _ => trivial⟩⟩
      rw [Submodule.mem_span_pair]; refine ⟨M (0, b), M (2, b), ?_⟩
      ext a; fin_cases a <;> simp [hrow1_0 M hM b]
    · -- `B2 = 0`: `E00, N1, N2 ∈ K₂ ⊓ tensorSubspace span{e₀,e₂} span{e₀,e₁}` ⇒ Conclusion 3!
      push Not at hB2
      have hC2 : C2 = 0 := by rw [hC2_eq, hB2, mul_zero]
      right; right
      let S02 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 2 1}
      let Y01 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1}
      have hdimS02 : Module.finrank ℂ S02 = 2 := by
        have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
          · simpa [Fin.sum_univ_two] using congr_fun hg 0
          · simpa [Fin.sum_univ_two] using congr_fun hg 2
        have hset : S02 = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)]) := by
          dsimp only [S02]; congr 1; exact range_vec2 _ _
        rw [hset, finrank_span_eq_card hli]; simp
      have hdimY01 : Module.finrank ℂ Y01 = 2 := by
        have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
          · simpa [Fin.sum_univ_two] using congr_fun hg 0
          · simpa [Fin.sum_univ_two] using congr_fun hg 1
        have hset : Y01 = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)]) := by
          dsimp only [Y01]; congr 1; exact range_vec2 _ _
        rw [hset, finrank_span_eq_card hli]; simp
      have hmemS02 : ∀ v : Qudit 3, v 1 = 0 → v ∈ S02 := fun v hv1 => by
        rw [Submodule.mem_span_pair]; refine ⟨v 0, v 2, ?_⟩; ext a; fin_cases a <;> simp [hv1]
      have hmemY01 : ∀ v : Qudit 3, v 2 = 0 → v ∈ Y01 := fun v hv2 => by
        rw [Submodule.mem_span_pair]; refine ⟨v 0, v 1, ?_⟩; ext b; fin_cases b <;> simp [hv2]
      have h3le : Submodule.span ℂ {E00, N1, N2} ≤ K₂ ⊓ tensorSubspace S02 Y01 := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
        · exact ⟨hE00_K2, (mem_tensorSubspace_iff_slices S02 Y01 _).mpr ⟨fun b => hmemS02 _ (by simp [E00]), fun a => hmemY01 _ (by simp [E00])⟩⟩
        · exact ⟨hN1, (mem_tensorSubspace_iff_slices S02 Y01 _).mpr ⟨fun b => hmemS02 _ (by rw [hN1_eq]; simp [E01_20]),
            fun a => hmemY01 _ (by rw [hN1_eq]; simp [E01_20])⟩⟩
        · refine ⟨hN2, (mem_tensorSubspace_iff_slices S02 Y01 _).mpr ⟨fun b => hmemS02 _ ?_, fun a => hmemY01 _ ?_⟩⟩
          · fin_cases b; exact hC2; exact hD2; exact hE2
          · fin_cases a; exact hB2; exact hE2; exact hN2_2 2
      have hli3 : LinearIndependent ℂ ![E00, N1, N2] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have h4 := Fintype.linearIndependent_iff.mp hli2 ![c 0, c 1, c 2, 0] (by
          simpa [Fin.sum_univ_four, Fin.sum_univ_three] using hc)
        intro i; fin_cases i; exact h4 0; exact h4 1; exact h4 2
      refine ⟨S02, Y01, hdimS02, hdimY01, ?_⟩
      have hset : Submodule.span ℂ {E00, N1, N2} = Submodule.span ℂ (Set.range ![E00, N1, N2]) := by
        congr 1; exact range_vec3 _ _ _
      have hfin := Submodule.finrank_mono h3le
      rw [hset, finrank_span_eq_card hli3] at hfin; simpa using hfin

/-- Helper (extracted from `subspace_S_Y2_dim3_ff`): `c ≠ 0` reduction to `ks_nf2_g3_ge_four_prodState`. -/
private lemma subspace_S_Y2_c_ne_ff (h2 : TwoQuditOp 3)
    (hdimK2 : Module.finrank ℂ (opKerQ h2) = 4)
    (hdim3_2 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h2 3))
    (c : ℂ) (hc : c ≠ 0)
    (h01_2 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ opKerQ h2)
    (h12_2 : (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0) ∈ opKerQ h2)
    (h02c_2 : (fun p : Fin 3 × Fin 3 => if p = (0, 2) then (1 : ℂ) else 0) +
        c • (fun p : Fin 3 × Fin 3 => if p = (1, 1) then (1 : ℂ) else 0) ∈ opKerQ h2) :
    ∀ L : ℕ, IsFF1DOpenQ h2 L := by
  classical
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E02 : TwoQudit 3 := fun p => if p = (0, 2) then 1 else 0
  let E11 : TwoQudit 3 := fun p => if p = (1, 1) then 1 else 0
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  let E₃ : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, c⁻¹]]
  have hE₃ : IsUnit E₃.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa [E₃] using inv_ne_zero hc
  suffices hff3 : ∀ L : ℕ, IsFF1DOpenQ (localBasisOp3 h2 E₃) L by
    intro L; exact (isFF1DOpenQ_localBasisOp3_iff h2 E₃ hE₃ L).mp (hff3 L)
  let h3 := localBasisOp3 h2 E₃
  have hdimK3 : Module.finrank ℂ (opKerQ h3) = 4 := by rw [finrank_opKerQ_localBasisOp3 h2 E₃ hE₃, hdimK2]
  have hdim3_3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h3 3) := by rw [finrank_gs_localBasisOp3 h2 E₃ hE₃ 3]; exact hdim3_2
  have hE3_col0 : E₃ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    have h0 : E₃ 0 0 = 1 := rfl; have h1 : E₃ 1 0 = 0 := rfl; have h2 : E₃ 2 0 = 0 := rfl
    ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]
  have hE3_col1 : E₃ *ᵥ Pi.single 1 1 = Pi.single 1 1 := by
    have h0 : E₃ 0 1 = 0 := rfl; have h1 : E₃ 1 1 = 1 := rfl; have h2 : E₃ 2 1 = 0 := rfl
    ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]
  have hE3_col2 : E₃ *ᵥ Pi.single 2 1 = c⁻¹ • Pi.single 2 1 := by
    have h0 : E₃ 0 2 = 0 := rfl; have h1 : E₃ 1 2 = 0 := rfl; have h2 : E₃ 2 2 = c⁻¹ := rfl
    ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]
  have h01_3 : E01 ∈ opKerQ h3 := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have ht : E01 = tensorVecQ (Pi.single 0 1) (Pi.single 1 1) := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E01, tensorVecQ]
    have heq : localBasisE2 E₃ *ᵥ E01 = E01 := by rw [ht, localBasisE2_tensorVec, hE3_col0, hE3_col1]
    rw [heq]; exact h01_2
  have h12_3 : E12 ∈ opKerQ h3 := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have ht : E12 = tensorVecQ (Pi.single 1 1) (Pi.single 2 1) := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E12, tensorVecQ]
    have heq : localBasisE2 E₃ *ᵥ E12 = c⁻¹ • E12 := by
      rw [ht, localBasisE2_tensorVec, hE3_col1, hE3_col2]; ext ⟨a, b⟩; simp [tensorVecQ]; ring
    rw [heq]; exact (opKerQ h2).smul_mem _ h12_2
  let E02_11 : TwoQudit 3 := fun p => (if p = (0, 2) then 1 else 0) + (if p = (1, 1) then 1 else 0)
  have h02_11_3 : E02_11 ∈ opKerQ h3 := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have ht : E02_11 = tensorVecQ (Pi.single 0 1) (Pi.single 2 1) + tensorVecQ (Pi.single 1 1) (Pi.single 1 1) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E02_11, tensorVecQ]
    have ht02 : E02 = tensorVecQ (Pi.single 0 1) (Pi.single 2 1) := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E02, tensorVecQ]
    have ht11 : E11 = tensorVecQ (Pi.single 1 1) (Pi.single 1 1) := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [E11, tensorVecQ]
    have heq : localBasisE2 E₃ *ᵥ E02_11 = c⁻¹ • (E02 + c • E11) := by
      rw [ht, Matrix.mulVec_add, localBasisE2_tensorVec, localBasisE2_tensorVec, hE3_col0, hE3_col1, hE3_col2, ht02, ht11]
      ext ⟨a, b⟩; simp only [tensorVecQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_add (c⁻¹), ← mul_assoc (c⁻¹) c, inv_mul_cancel₀ hc]; ring
    rw [heq]; exact (opKerQ h2).smul_mem _ h02c_2
  have hli3 : LinearIndependent ℂ ![E01, E12, E02_11] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hv0 : (![E01, E12, E02_11] : Fin 3 → TwoQudit 3) 0 = E01 := rfl
    have hv1 : (![E01, E12, E02_11] : Fin 3 → TwoQudit 3) 1 = E12 := rfl
    have hv2 : (![E01, E12, E02_11] : Fin 3 → TwoQudit 3) 2 = E02_11 := rfl
    intro i; fin_cases i
    · simpa [Fin.sum_univ_three, hv0, hv1, hv2, E01, E12, E02_11] using congr_fun hg (0, 1)
    · simpa [Fin.sum_univ_three, hv0, hv1, hv2, E01, E12, E02_11] using congr_fun hg (1, 2)
    · simpa [Fin.sum_univ_three, hv0, hv1, hv2, E01, E12, E02_11] using congr_fun hg (0, 2)
  let Sp3 : Submodule ℂ (TwoQudit 3) := Submodule.span ℂ {E01, E12, E02_11}
  have hdimSp3 : Module.finrank ℂ Sp3 = 3 := by
    have hset : Sp3 = Submodule.span ℂ (Set.range ![E01, E12, E02_11]) := by
      dsimp only [Sp3]; congr 1; exact range_vec3 _ _ _
    rw [hset, finrank_span_eq_card hli3]; simp
  have hexM : ∃ M₀ ∈ opKerQ h3, M₀ ∉ Sp3 := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show opKerQ h3 ≤ Sp3 from fun x hx => hall x hx); omega
  rcases hexM with ⟨M₀, hM₀, hM₀_not⟩
  let M : TwoQudit 3 := M₀ - M₀ (0, 1) • E01 - M₀ (1, 2) • E12 - M₀ (0, 2) • E02_11
  have hM_mem : M ∈ opKerQ h3 :=
    (opKerQ h3).sub_mem ((opKerQ h3).sub_mem ((opKerQ h3).sub_mem hM₀ ((opKerQ h3).smul_mem _ h01_3))
      ((opKerQ h3).smul_mem _ h12_3)) ((opKerQ h3).smul_mem _ h02_11_3)
  have hM_not : M ∉ Sp3 := fun hMS => hM₀_not (by
    have heq : M₀ = M + M₀ (0, 1) • E01 + M₀ (1, 2) • E12 + M₀ (0, 2) • E02_11 := by ext p; simp [M]; ring
    rw [heq]; exact Sp3.add_mem (Sp3.add_mem (Sp3.add_mem hMS
      (Sp3.smul_mem _ (Submodule.subset_span (Or.inl rfl))))
      (Sp3.smul_mem _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
      (Sp3.smul_mem _ (Submodule.subset_span (Or.inr (Or.inr rfl)))))
  have hM_ne : M ≠ 0 := fun h0 => hM_not (h0 ▸ Sp3.zero_mem)
  have hK3_eq : opKerQ h3 = Submodule.span ℂ {E01, E12, E02_11, M} := by
    have hle : Submodule.span ℂ {E01, E12, E02_11, M} ≤ opKerQ h3 := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hli4 : LinearIndependent ℂ ![E01, E12, E02_11, M] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg3 : g 3 = 0 := by
        by_contra hne; apply hM_not
        have heq : M = (-(g 3)⁻¹ * g 0) • E01 + (-(g 3)⁻¹ * g 1) • E12 + (-(g 3)⁻¹ * g 2) • E02_11 := by
          ext p; have hp := congr_fun hg p
          have hv0 : (![E01, E12, E02_11, M] : Fin 4 → TwoQudit 3) 0 = E01 := rfl
          have hv1 : (![E01, E12, E02_11, M] : Fin 4 → TwoQudit 3) 1 = E12 := rfl
          have hv2 : (![E01, E12, E02_11, M] : Fin 4 → TwoQudit 3) 2 = E02_11 := rfl
          have hv3 : (![E01, E12, E02_11, M] : Fin 4 → TwoQudit 3) 3 = M := rfl
          simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            hv0, hv1, hv2, hv3] at hp ⊢
          apply mul_left_cancel₀ hne
          calc g 3 * M p = -(g 0 * E01 p + g 1 * E12 p + g 2 * E02_11 p) := by linear_combination hp
            _ = g 3 * (-(g 3)⁻¹ * g 0 * E01 p + -(g 3)⁻¹ * g 1 * E12 p + -(g 3)⁻¹ * g 2 * E02_11 p) := by
                rw [mul_add (g 3), mul_add (g 3)]
                simp only [← mul_assoc, mul_neg, mul_inv_cancel₀ hne]; ring
        rw [heq]; exact Sp3.add_mem (Sp3.add_mem (Sp3.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
          (Sp3.smul_mem _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
          (Sp3.smul_mem _ (Submodule.subset_span (Or.inr (Or.inr rfl))))
      have h012 := Fintype.linearIndependent_iff.mp hli3 ![g 0, g 1, g 2] (by
        ext p
        have hv0 : (![E01, E12, E02_11, M] : Fin 4 → TwoQudit 3) 0 = E01 := rfl
        have hv1 : (![E01, E12, E02_11, M] : Fin 4 → TwoQudit 3) 1 = E12 := rfl
        have hv2 : (![E01, E12, E02_11, M] : Fin 4 → TwoQudit 3) 2 = E02_11 := rfl
        have hv3 : (![E01, E12, E02_11, M] : Fin 4 → TwoQudit 3) 3 = M := rfl
        have hw0 : (![E01, E12, E02_11] : Fin 3 → TwoQudit 3) 0 = E01 := rfl
        have hw1 : (![E01, E12, E02_11] : Fin 3 → TwoQudit 3) 1 = E12 := rfl
        have hw2 : (![E01, E12, E02_11] : Fin 3 → TwoQudit 3) 2 = E02_11 := rfl
        simpa [Fin.sum_univ_four, Fin.sum_univ_three, hg3, hv0, hv1, hv2, hv3, hw0, hw1, hw2] using congr_fun hg p)
      intro i; fin_cases i; exact h012 0; exact h012 1; exact h012 2; exact hg3
    have hset : Submodule.span ℂ {E01, E12, E02_11, M} = Submodule.span ℂ (Set.range ![E01, E12, E02_11, M]) := by
      congr 1; exact range_vec4 _ _ _ _
    rw [hset, finrank_span_eq_card hli4, hdimK3]; simp
  exact ks_nf2_g3_ge_four_prodState h3 M hM_ne
    (by simp [M, E01, E12, E02_11]) (by simp [M, E01, E12, E02_11]) (by simp [M, E01, E12, E02_11])
    hK3_eq hdim3_3

/-- **`3 ≤ dim(K ⊓ S ⊗ Y₂)` Closure**:
    Reduces `3 ≤ dim(opKerQ h ⊓ tensorSubspace S Y)` (`dim S = dim Y = 2`) under `dim K = 4, 4 ≤ g₃, h5, BothSing3 h`
    to Qubit-3 (`S = Y`), product state, `x2_tensor_e0_ff (revOp h)`, or `ks_nf2_g3_ge_four_prodState`! -/
private lemma subspace_S_Y2_dim3_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (h5 : IsFF1DOpenQ h 5)
    (hboth : BothSing3 h)
    (S Y : Submodule ℂ (Qudit 3))
    (hdimS : Module.finrank ℂ S = 2) (hdimY : Module.finrank ℂ Y = 2)
    (h3 : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S Y)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  by_cases hSY : S = Y
  · subst hSY; exact (qubit_subspace_dimK_ge_three_imp_prodState h S hdimS h3).2
  -- `S ≠ Y`: `dim (S ⊓ Y) = 1`, pick basis `{v₀, v₁, v₂}` with `S = span{v₀, v₁}, Y = span{v₁, v₂}`!
  have hdim_inf : Module.finrank ℂ ↥(S ⊓ Y) = 1 := by
    have hsup_gt : 2 < Module.finrank ℂ ↥(S ⊔ Y) := by
      have hlt : S < S ⊔ Y := lt_of_le_of_ne le_sup_left fun heq => hSY (Submodule.eq_of_le_of_finrank_eq
        (le_sup_right.trans heq.symm.le) (by rw [hdimS, hdimY])).symm
      have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    have hsup_le : Module.finrank ℂ ↥(S ⊔ Y) ≤ 3 := by
      have := Submodule.finrank_le (S ⊔ Y); simp at this; exact this
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S Y
    omega
  have hinf_pos : 0 < Module.finrank ℂ ↥(S ⊓ Y) := by omega
  rw [Module.finrank_pos_iff] at hinf_pos
  obtain ⟨⟨v₁, hv₁S, hv₁Y⟩, hv₁_ne'⟩ := exists_ne (0 : ↥(S ⊓ Y))
  have hv₁_ne : v₁ ≠ 0 := fun h0 => hv₁_ne' (Subtype.ext h0)
  have hex_v0 : ∃ v₀ ∈ S, v₀ ∉ S ⊓ Y := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show S ≤ S ⊓ Y from fun x hx => hall x hx); omega
  have hex_v2 : ∃ v₂ ∈ Y, v₂ ∉ S ⊓ Y := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show Y ≤ S ⊓ Y from fun x hx => hall x hx); omega
  rcases hex_v0 with ⟨v₀, hv₀S, hv₀_not⟩
  rcases hex_v2 with ⟨v₂, hv₂Y, hv₂_not⟩
  have hli : LinearIndependent ℂ ![v₀, v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc2 : c 2 = 0 := by
      by_contra h2ne; apply hv₂_not
      have hv2_in_S : v₂ ∈ S := by
        have heq : v₂ = (-(c 2)⁻¹ * c 0) • v₀ + (-(c 2)⁻¹ * c 1) • v₁ := by
          ext i; have hi := congr_fun hc i
          have hv0 : (![v₀, v₁, v₂] : Fin 3 → Qudit 3) 0 = v₀ := rfl
          have hv1 : (![v₀, v₁, v₂] : Fin 3 → Qudit 3) 1 = v₁ := rfl
          have hv2 : (![v₀, v₁, v₂] : Fin 3 → Qudit 3) 2 = v₂ := rfl
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            hv0, hv1, hv2] at hi ⊢
          apply mul_left_cancel₀ h2ne
          calc c 2 * v₂ i = -(c 0 * v₀ i + c 1 * v₁ i) := by linear_combination hi
            _ = c 2 * (-(c 2)⁻¹ * c 0 * v₀ i + -(c 2)⁻¹ * c 1 * v₁ i) := by
                rw [mul_add]; simp only [← mul_assoc, mul_neg, mul_inv_cancel₀ h2ne]; ring
        rw [heq]; exact S.add_mem (S.smul_mem _ hv₀S) (S.smul_mem _ hv₁S)
      exact ⟨hv2_in_S, hv₂Y⟩
    have hc0 : c 0 = 0 := by
      by_contra h0ne; apply hv₀_not
      have hv0_in_Y : v₀ ∈ Y := by
        have heq : v₀ = (-(c 0)⁻¹ * c 1) • v₁ := by
          ext i; have hi := congr_fun hc i
          simp only [Fin.sum_univ_three, hc2, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢
          field_simp [h0ne]; linear_combination hi
        rw [heq]; exact Y.smul_mem _ hv₁Y
      exact ⟨hv₀S, hv0_in_Y⟩
    have hc1 : c 1 = 0 := by
      simp only [Fin.sum_univ_three, hc0, hc2, zero_smul, zero_add, add_zero, Matrix.cons_val_one] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv₁_ne
    intro i; fin_cases i <;> assumption
  let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![v₀, v₁, v₂] j) i
  have hE : IsUnit E.det := isUnit_det_of_cols_li v₀ v₁ v₂ hli
  suffices hff1 : ∀ L : ℕ, IsFF1DOpenQ (localBasisOp3 h E) L by
    intro L; exact (isFF1DOpenQ_localBasisOp3_iff h E hE L).mp (hff1 L)
  have hdimK1 : Module.finrank ℂ (opKerQ (localBasisOp3 h E)) = 4 := by rw [finrank_opKerQ_localBasisOp3 h E hE, hdimK]
  have hdim3_1 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (localBasisOp3 h E) 3) := by rw [finrank_gs_localBasisOp3 h E hE 3]; exact hdim3
  have h5_1 : IsFF1DOpenQ (localBasisOp3 h E) 5 := (isFF1DOpenQ_localBasisOp3_iff h E hE 5).mpr h5
  have hboth1 : BothSing3 (localBasisOp3 h E) := bothSing3_localBasisOp3 E hE hboth
  -- `K1 ⊓ span{E01, E02, E11, E12}` has dim ≥ 3!
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E02 : TwoQudit 3 := fun p => if p = (0, 2) then 1 else 0
  let E11 : TwoQudit 3 := fun p => if p = (1, 1) then 1 else 0
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  let T4 : Submodule ℂ (TwoQudit 3) := Submodule.span ℂ {E01, E02, E11, E12}
  have h3_1 : 3 ≤ Module.finrank ℂ ↥(opKerQ (localBasisOp3 h E) ⊓ T4) := by
    let eE2 : TwoQudit 3 ≃ₗ[ℂ] TwoQudit 3 :=
      { toFun := (localBasisE2 E⁻¹).mulVecLin, invFun := (localBasisE2 E).mulVecLin,
        left_inv := fun M => by simp [Matrix.mulVec_mulVec, localBasisE2_mul_inv E hE],
        right_inv := fun M => by simp [Matrix.mulVec_mulVec, localBasisE2_inv_mul E hE],
        map_add' := map_add _, map_smul' := map_smul _ }
    have hE_col : ∀ j : Fin 3, E *ᵥ Pi.single j 1 = ![v₀, v₁, v₂] j := fun j => by
      ext i; simp [E, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hle : (opKerQ h ⊓ tensorSubspace S Y).map eE2.toLinearMap ≤ opKerQ (localBasisOp3 h E) ⊓ T4 := by
      rintro _ ⟨M, ⟨hMK, hMSY⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change localBasisE2 E⁻¹ *ᵥ M ∈ opKerQ (localBasisOp3 h E)
        rw [mem_opKerQ_localBasisOp3_iff]
        rw [Matrix.mulVec_mulVec, localBasisE2_mul_inv E hE, Matrix.one_mulVec]; exact hMK
      · -- Show `M' := localBasisE2 E⁻¹ *ᵥ M` vanishes outside `{(0,1), (0,2), (1,1), (1,2)}`!
        let M' := localBasisE2 E⁻¹ *ᵥ M
        have hM_eq : M = localBasisE2 E *ᵥ M' := by
          simp [M', Matrix.mulVec_mulVec, localBasisE2_mul_inv E hE]
        have hS_sp : S = Submodule.span ℂ {v₀, v₁} := by
          refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)) ?_).symm
          have hli2 : LinearIndependent ℂ ![v₀, v₁] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            have h3' := Fintype.linearIndependent_iff.mp hli ![g 0, g 1, 0] (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hg)
            intro i; fin_cases i; exact h3' 0; exact h3' 1
          have hset : Submodule.span ℂ {v₀, v₁} = Submodule.span ℂ (Set.range ![v₀, v₁]) := by
            congr 1; exact range_vec2 _ _
          rw [hset, finrank_span_eq_card hli2, hdimS]; simp
        have hY_sp : Y = Submodule.span ℂ {v₁, v₂} := by
          refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)) ?_).symm
          have hli2 : LinearIndependent ℂ ![v₁, v₂] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            have h3' := Fintype.linearIndependent_iff.mp hli ![0, g 0, g 1] (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hg)
            intro i; fin_cases i; exact h3' 1; exact h3' 2
          have hset : Submodule.span ℂ {v₁, v₂} = Submodule.span ℂ (Set.range ![v₁, v₂]) := by
            congr 1; exact range_vec2 _ _
          rw [hset, finrank_span_eq_card hli2, hdimY]; simp
        have hM'2 : ∀ b : Fin 3, M' (2, b) = 0 := fun b => by
          have hcol : ∀ j : Fin 3, (fun a => M (a, j)) ∈ S := ((mem_tensorSubspace_iff_slices S Y M).mp hMSY).1
          -- `E⁻¹ *ᵥ col_j(M)` has coord 2 equal to 0 for all `j`, and `M'(2, b) = ∑ j, E⁻¹ b j * (E⁻¹ *ᵥ col_j M) 2 = 0`!
          have hEinvS : ∀ w ∈ S, (E⁻¹ *ᵥ w) 2 = 0 := fun w hw => by
            rw [hS_sp, Submodule.mem_span_pair] at hw; rcases hw with ⟨α, β, rfl⟩
            have h0 : E⁻¹ *ᵥ v₀ = Pi.single 0 1 := by
              rw [show v₀ = E *ᵥ Pi.single 0 1 from (hE_col 0).symm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec]
            have h1 : E⁻¹ *ᵥ v₁ = Pi.single 1 1 := by
              rw [show v₁ = E *ᵥ Pi.single 1 1 from (hE_col 1).symm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1]; simp
          have hsum : M' (2, b) = ∑ j : Fin 3, E⁻¹ b j * (E⁻¹ *ᵥ (fun i => M (i, j))) 2 := by
            simp only [M', localBasisE2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
          rw [hsum]; exact Finset.sum_eq_zero fun j _ => by rw [hEinvS _ (hcol j), mul_zero]
        have hM'0 : ∀ a : Fin 3, M' (a, 0) = 0 := fun a => by
          have hrow : ∀ i : Fin 3, (fun b => M (i, b)) ∈ Y := ((mem_tensorSubspace_iff_slices S Y M).mp hMSY).2
          have hEinvY : ∀ w ∈ Y, (E⁻¹ *ᵥ w) 0 = 0 := fun w hw => by
            rw [hY_sp, Submodule.mem_span_pair] at hw; rcases hw with ⟨α, β, rfl⟩
            have h1 : E⁻¹ *ᵥ v₁ = Pi.single 1 1 := by
              rw [show v₁ = E *ᵥ Pi.single 1 1 from (hE_col 1).symm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec]
            have h2 : E⁻¹ *ᵥ v₂ = Pi.single 2 1 := by
              rw [show v₂ = E *ᵥ Pi.single 2 1 from (hE_col 2).symm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]; simp
          have hsum : M' (a, 0) = ∑ i : Fin 3, E⁻¹ a i * (E⁻¹ *ᵥ (fun j => M (i, j))) 0 := by
            simp only [M', localBasisE2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
          rw [hsum]; exact Finset.sum_eq_zero fun i _ => by rw [hEinvY _ (hrow i), mul_zero]
        have hM'_eq : M' = M' (0, 1) • E01 + M' (0, 2) • E02 + M' (1, 1) • E11 + M' (1, 2) • E12 := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
            simp [E01, E02, E11, E12, hM'0 0, hM'0 1, hM'0 2, hM'2 1, hM'2 2]
        change M' ∈ T4; rw [hM'_eq]
        exact T4.add_mem (T4.add_mem (T4.add_mem (T4.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
          (T4.smul_mem _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
          (T4.smul_mem _ (Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))))))
          (T4.smul_mem _ (Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))))
    have hfin := Submodule.finrank_mono hle
    rw [LinearEquiv.finrank_map_eq] at hfin; omega
  -- Work directly on `h1 := localBasisOp3 h E`!
  generalize h1_eq : localBasisOp3 h E = h1 at hdimK1 hdim3_1 h5_1 hboth1 h3_1 ⊢
  clear h1_eq E hE hli v₀ v₁ v₂ hv₀S hv₀_not hv₁S hv₁Y hv₁_ne hv₁_ne' hv₂Y hv₂_not hinf_pos hdim_inf hSY h3 hdimY hdimS Y S hboth h5 hdim3 hdimK h
  by_cases hE11_in : E11 ∈ opKerQ h1
  · have hten : tensorVecQ (Pi.single 1 1) (Pi.single 1 1) ∈ opKerQ h1 := by
      convert hE11_in using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, E11]
    exact (prodStateQ_ff_all_geometries h1 ⟨Pi.single 1 1, fun h0 => by have := congr_fun h0 1; simp at this, hten⟩).1
  -- Since `E11 ∉ K1 ⊓ T4`, projection `(0,1), (0,2), (1,2)` on `K1 ⊓ T4` (dim ≥ 3) is INJECTIVE, hence SURJECTIVE!
  let K3 := opKerQ h1 ⊓ T4
  let pr3 : K3 →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun M => ![M.val (0, 1), M.val (0, 2), M.val (1, 2)],
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp,
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hT4_eq : ∀ M ∈ T4, M = M (0, 1) • E01 + M (0, 2) • E02 + M (1, 1) • E11 + M (1, 2) • E12 := by
    intro M hM; refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ (rfl | rfl | rfl | rfl) <;> ext ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;> simp [E01, E02, E11, E12]
    · ext p; simp
    · rintro _ _ _ _ h1' h2'; ext p; have a := congr_fun h1' p; have b := congr_fun h2' p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a b ⊢; linear_combination a + b
    · rintro α _ _ h1'; ext p; have a := congr_fun h1' p
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at a ⊢; linear_combination α * a
  have hpr3_inj : Function.Injective pr3 := by
    rw [injective_iff_map_eq_zero]; intro M h0
    have e01 : M.val (0, 1) = 0 := congr_fun h0 0
    have e02 : M.val (0, 2) = 0 := congr_fun h0 1
    have e12 : M.val (1, 2) = 0 := congr_fun h0 2
    have hMeq := hT4_eq M.val M.2.2
    simp only [e01, e02, e12, zero_smul, zero_add, add_zero] at hMeq
    by_cases h11 : M.val (1, 1) = 0
    · apply Subtype.ext; change M.val = 0; rw [hMeq, h11, zero_smul]
    · exfalso; apply hE11_in
      have : E11 = (M.val (1, 1))⁻¹ • M.val := by
        conv_rhs => arg 2; rw [hMeq]
        rw [smul_smul, inv_mul_cancel₀ h11, one_smul]
      rw [this]; exact (opKerQ h1).smul_mem _ M.2.1
  have hpr3_surj : Function.Surjective pr3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker pr3
    rw [LinearMap.ker_eq_bot.mpr hpr3_inj, finrank_bot, add_zero] at hrn
    have hle3 : Module.finrank ℂ (LinearMap.range pr3) ≤ 3 := by
      have := Submodule.finrank_le (LinearMap.range pr3); simp at this; exact this
    have h3' : 3 ≤ Module.finrank ℂ K3 := h3_1
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by simp; omega))
  -- Extract `E01 + α E11, E02 + β E11, E12 + δ E11 ∈ opKerQ h1`!
  obtain ⟨M_a, hMa⟩ := hpr3_surj ![1, 0, 0]
  obtain ⟨M_b, hMb⟩ := hpr3_surj ![0, 1, 0]
  obtain ⟨M_d, hMd⟩ := hpr3_surj ![0, 0, 1]
  let α := M_a.val (1, 1); let β := M_b.val (1, 1); let δ := M_d.val (1, 1)
  have hMa_eq : M_a.val = E01 + α • E11 := by
    have h := hT4_eq M_a.val M_a.2.2
    have h0 : M_a.val (0, 1) = 1 := congr_fun hMa 0
    have h1' : M_a.val (0, 2) = 0 := congr_fun hMa 1
    have h2' : M_a.val (1, 2) = 0 := congr_fun hMa 2
    rw [h0, h1', h2'] at h; simpa [α] using h
  have hMb_eq : M_b.val = E02 + β • E11 := by
    have h := hT4_eq M_b.val M_b.2.2
    have h0 : M_b.val (0, 1) = 0 := congr_fun hMb 0
    have h1' : M_b.val (0, 2) = 1 := congr_fun hMb 1
    have h2' : M_b.val (1, 2) = 0 := congr_fun hMb 2
    rw [h0, h1', h2'] at h; simpa [β] using h
  have hMd_eq : M_d.val = E12 + δ • E11 := by
    have h := hT4_eq M_d.val M_d.2.2
    have h0 : M_d.val (0, 1) = 0 := congr_fun hMd 0
    have h1' : M_d.val (0, 2) = 0 := congr_fun hMd 1
    have h2' : M_d.val (1, 2) = 1 := congr_fun hMd 2
    rw [h0, h1', h2'] at h; simpa [δ, add_comm] using h
  -- Local basis change `E₂ = ![![1, 0, 0], ![α, 1, δ], ![0, 0, 1]]` (`det E₂ = 1`) maps `{M_a, M_d, M_b}` to `{E01, E12, E02 + (β - α*δ) E11}`!
  -- Wait: check exact sign! `(e₀ + α e₁) ⊗ (e₂ + δ e₁) = E02 + δ E01 + α E12 + α δ E11`.
  -- So `E₂ ⊗ E₂` applied to `E02 + (β + α δ) E11 - δ E01 - α E12` = `E02 + β E11`? Check:
  -- `(E02 + δ E01 + α E12 + α δ E11) - δ(E01 + α E11) - α(E12 + δ E11) + (β + α δ) E11 = E02 + β E11`!
  -- YES! `α δ - δ α - α δ + (β + α δ) = β`!!
  let E₂ : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![α, 1, δ], ![0, 0, 1]]
  have hE₂ : IsUnit E₂.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [E₂]
  suffices hff2 : ∀ L : ℕ, IsFF1DOpenQ (localBasisOp3 h1 E₂) L by
    intro L; exact (isFF1DOpenQ_localBasisOp3_iff h1 E₂ hE₂ L).mp (hff2 L)
  have hdimK2 : Module.finrank ℂ (opKerQ (localBasisOp3 h1 E₂)) = 4 := by rw [finrank_opKerQ_localBasisOp3 h1 E₂ hE₂, hdimK1]
  have hdim3_2 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (localBasisOp3 h1 E₂) 3) := by rw [finrank_gs_localBasisOp3 h1 E₂ hE₂ 3]; exact hdim3_1
  have h5_2 : IsFF1DOpenQ (localBasisOp3 h1 E₂) 5 := (isFF1DOpenQ_localBasisOp3_iff h1 E₂ hE₂ 5).mpr h5_1
  have hboth2 : BothSing3 (localBasisOp3 h1 E₂) := bothSing3_localBasisOp3 E₂ hE₂ hboth1
  have h01_2 : E01 ∈ opKerQ (localBasisOp3 h1 E₂) := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have heq : localBasisE2 E₂ *ᵥ E01 = M_a.val := by
      rw [hMa_eq]; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [localBasisE2, E₂, E01, E11, Matrix.mulVec, dotProduct]
    rw [heq]; exact M_a.2.1
  have h12_2 : E12 ∈ opKerQ (localBasisOp3 h1 E₂) := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have heq : localBasisE2 E₂ *ᵥ E12 = M_d.val := by
      rw [hMd_eq]; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [localBasisE2, E₂, E12, E11, Matrix.mulVec, dotProduct]
    rw [heq]; exact M_d.2.1
  let c : ℂ := β + α * δ
  have h02c_2 : E02 + c • E11 ∈ opKerQ (localBasisOp3 h1 E₂) := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have heq : localBasisE2 E₂ *ᵥ (E02 + c • E11) = M_b.val + δ • M_a.val + α • M_d.val := by
      rw [hMa_eq, hMb_eq, hMd_eq]; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [localBasisE2, E₂, E01, E02, E11, E12, c, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
    rw [heq]; exact (opKerQ h1).add_mem ((opKerQ h1).add_mem M_b.2.1 ((opKerQ h1).smul_mem _ M_a.2.1)) ((opKerQ h1).smul_mem _ M_d.2.1)
  by_cases hc : c = 0
  · -- `c = 0`: `E01, E02 ∈ K₂`, so `revOp h2` has `span{e₁, e₂} ⊗ e₀ ⊆ opKerQ (revOp h2)` → `x2_tensor_e0_ff (revOp h2)`!
    rw [hc, zero_smul, add_zero] at h02c_2
    let h2 := localBasisOp3 h1 E₂
    have hff_rev : ∀ L : ℕ, IsFF1DOpenQ (revOp h2) L := by
      let X12 : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (1 : Fin 3) (1 : ℂ), Pi.single 2 1}
      have hdimX12 : Module.finrank ℂ X12 = 2 := by
        have hli : LinearIndependent ℂ ![(Pi.single (1 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
          · simpa [Fin.sum_univ_two] using congr_fun hg 1
          · simpa [Fin.sum_univ_two] using congr_fun hg 2
        have hset : X12 = Submodule.span ℂ (Set.range ![(Pi.single (1 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 2 1 : Qudit 3)]) := by
          dsimp only [X12]; congr 1; exact range_vec2 _ _
        rw [hset, finrank_span_eq_card hli]; simp
      refine x2_tensor_e0_ff (revOp h2) (by rw [finrank_opKerQ_revOp_b4, hdimK2])
        (by rw [finrank_gs_revOp_b4]; exact hdim3_2)
        ((isFF1DOpenQ_revOp_iff h2 5).mpr h5_2)
        (bothSing3_revOp hboth2) X12 hdimX12 (Pi.single 0 1)
        (fun h0 => by have := congr_fun h0 0; simp at this) fun x hx => ?_
      rw [Submodule.mem_span_pair] at hx; rcases hx with ⟨r1, r2, rfl⟩
      rw [mem_opKerQ_revOp_iff]
      have heq : (fun p : Fin 3 × Fin 3 => tensorVecQ (r1 • Pi.single 1 1 + r2 • Pi.single 2 1) (Pi.single 0 1) (p.2, p.1)) =
          r1 • E01 + r2 • E02 := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, E01, E02]
      rw [heq]; exact (opKerQ h2).add_mem ((opKerQ h2).smul_mem _ h01_2) ((opKerQ h2).smul_mem _ h02c_2)
    intro L; exact (isFF1DOpenQ_revOp_iff _ L).mp (hff_rev L)
  · exact subspace_S_Y2_c_ne_ff (localBasisOp3 h1 E₂) hdimK2 hdim3_2 c hc h01_2 h12_2 h02c_2

/-- **Unified Complete Closure of Branch 4B (`dim K = 4, 4 ≤ g₃, BothSing3 h, IsFF1DOpenQ h 5`)**:
    Covers EVERY `g₃ ≥ 5` AND EVERY `(g₃ = 4, BOTH_SING)` qutrit rank-5 interaction unconditionally over `ℂ`! -/
theorem qutrit_dimK_four_g3_ge_four_both_sing_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (h5 : IsFF1DOpenQ h 5)
    (hboth : BothSing3 h) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  -- First note: for EVERY `z`, `dim Kz (opKerQ h) z ≥ 1` (because `BothSing3 h` gives nonzero `Φ ∈ ker cFirst(z)`,
  -- and any nonzero `c`-slice `Φ(·, ·, c)` lies in `Kz (opKerQ h) z`)!
  have hKz_pos : ∀ z : Qudit 3, 1 ≤ Module.finrank ℂ (Kz (opKerQ h) z) := fun z => by
    obtain ⟨Φ, hΦ, hΦne, hcF0⟩ := hboth.1 z
    have hex_c : ∃ c : Fin 3, (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) ≠ 0 := by
      by_contra hall; push Not at hall; apply hΦne; ext s
      have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
      rw [← hs]; exact congr_fun (hall (s 2)) (s 0, s 1)
    rcases hex_c with ⟨c, hc⟩
    have hmem : (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) ∈ Kz (opKerQ h) z :=
      ⟨sliceSpanL3_le_opKerQ h (Submodule.subset_span ⟨Φ, hΦ, c, rfl⟩), fun b => congr_fun hcF0 (b, c)⟩
    have h1 := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    rwa [finrank_span_singleton hc] at h1
  -- Case 1: `∀ z, 2 ≤ finrank (Kz (opKerQ h) z)` → apply `bounded_rank2_mat43_compression` to `F : z ↦ zᵀ * bK`!
  by_cases hcase1 : ∀ z : Qudit 3, 2 ≤ Module.finrank ℂ (Kz (opKerQ h) z)
  · let bK : Module.Basis (Fin 4) ℂ (opKerQ h) := Module.finBasisOfFinrankEq ℂ (opKerQ h) hdimK
    let F : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ :=
      { toFun := fun z => Matrix.of fun i b => ∑ a : Fin 3, z a * (bK i).val (a, b)
        map_add' := fun _ _ => by ext i b; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun α _ => by ext i b; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring }
    -- Check if `F` has a common right kernel `v ≠ 0` → `opKerQ h ≤ ℂ³ ⊗ v^⊥` → `revOp h` + `subspace_row_supp_le_two_ff`!
    by_cases hrker : ∃ v : Qudit 3, v ≠ 0 ∧ ∀ z : Qudit 3, F z *ᵥ v = 0
    · rcases hrker with ⟨v, hv_ne, hv_ker⟩
      let vf : Qudit 3 →ₗ[ℂ] ℂ :=
        { toFun := fun w => v ⬝ᵥ w
          map_add' := fun _ _ => dotProduct_add _ _ _
          map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      let Sv : Submodule ℂ (Qudit 3) := LinearMap.ker vf
      have hdimSv : Module.finrank ℂ Sv = 2 := by
        have hsurj : Function.Surjective vf := by
          have hex : ∃ b : Fin 3, v b ≠ 0 := by by_contra h0; push Not at h0; exact hv_ne (funext h0)
          rcases hex with ⟨b, hb⟩; intro c; refine ⟨(c * (v b)⁻¹) • Pi.single b 1, ?_⟩
          simp only [vf, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single b]
          · simp only [Pi.single_eq_same, mul_one]; field_simp [hb]
          · intro i _ hi; simp [hi]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hrn := LinearMap.finrank_range_add_finrank_ker vf
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn; simp at hrn; dsimp only [Sv]; omega
      have hsub_rev : opKerQ (revOp h) ≤ tensorSubspace Sv ⊤ := by
        intro M hM; rw [mem_opKerQ_revOp_iff] at hM
        rw [mem_tensorSubspace_iff_slices]; refine ⟨fun a => ?_, fun _ => trivial⟩
        change v ⬝ᵥ (fun b => M (b, a)) = 0
        have hM_rep : (fun p : Fin 3 × Fin 3 => M (p.2, p.1)) = ∑ i : Fin 4, bK.repr ⟨_, hM⟩ i • (bK i).val :=
          congr_arg Subtype.val (bK.sum_repr ⟨_, hM⟩).symm
        have hzero_i : ∀ i : Fin 4, ∑ b : Fin 3, v b * (bK i).val (a, b) = 0 := fun i => by
          have h1 := congr_fun (hv_ker (Pi.single a 1)) i
          simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Pi.zero_apply] at h1
          rw [← h1]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single a]; · simp [mul_comm]
          · intro a' _ ha'; simp [ha']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        calc v ⬝ᵥ (fun b => M (b, a))
            = ∑ b : Fin 3, v b * (∑ i : Fin 4, bK.repr ⟨_, hM⟩ i * (bK i).val (a, b)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hb := congr_fun hM_rep (a, b); simp [Finset.sum_apply] at hb; dsimp only; rw [hb]
          _ = ∑ i : Fin 4, bK.repr ⟨_, hM⟩ i * (∑ b : Fin 3, v b * (bK i).val (a, b)) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
          _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hzero_i i, mul_zero]
      have hff_rev := subspace_row_supp_le_two_ff (revOp h) Sv hdimSv hsub_rev ((isFF1DOpenQ_revOp_iff h 5).mpr h5)
      intro L; exact (isFF1DOpenQ_revOp_iff h L).mp (hff_rev L)
    · -- No common right kernel! Check `rank (F z) ≤ 2` and full 4D image → `bounded_rank2_mat43_compression`!
      push Not at hrker
      have hno_right : ∀ v : Qudit 3, (∀ z : Qudit 3, F z *ᵥ v = 0) → v = 0 := fun v hv => by
        by_contra hne; exact (hrker v hne).elim fun z hz => hz (hv z)
      have hF_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (F z).mulVecLin) ≤ 2 := fun z => by
        -- `rank (F z) = rank (F z)ᵀ = 4 - dim ker (F z)ᵀ`, and `Kz (opKerQ h) z ≃ ker (F z)ᵀ` has dim ≥ 2!
        let toKerT : Kz (opKerQ h) z →ₗ[ℂ] LinearMap.ker (F z)ᵀ.mulVecLin :=
          { toFun := fun M => ⟨fun i => bK.repr ⟨M.val, M.2.1⟩ i, by
              rw [LinearMap.mem_ker]; ext b
              have hM_rep := congr_arg Subtype.val (bK.sum_repr ⟨M.val, M.2.1⟩)
              have hsum : ((F z)ᵀ *ᵥ fun i => bK.repr ⟨M.val, M.2.1⟩ i) b = ∑ a : Fin 3, z a * M.val (a, b) := by
                simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                  Matrix.of_apply]
                have h1 : ∀ a : Fin 3, M.val (a, b) = ∑ i : Fin 4, bK.repr ⟨M.val, M.2.1⟩ i * (bK i).val (a, b) := fun a => by
                  have := congr_fun hM_rep (a, b)
                  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
                  exact this.symm
                simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
              rw [Matrix.mulVecLin_apply, hsum, M.2.2 b]; rfl⟩
            map_add' := fun M N => Subtype.ext (funext fun i => by
              change bK.repr (⟨M.val, M.2.1⟩ + ⟨N.val, N.2.1⟩) i = bK.repr ⟨M.val, M.2.1⟩ i + bK.repr ⟨N.val, N.2.1⟩ i
              rw [map_add, FunLike.coe_add, Pi.add_apply])
            map_smul' := fun α M => Subtype.ext (funext fun i => by
              change bK.repr (α • ⟨M.val, M.2.1⟩) i = α * bK.repr ⟨M.val, M.2.1⟩ i
              rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]) }
        have hinjT : Function.Injective toKerT := by
          rw [injective_iff_map_eq_zero]; intro M h0
          apply Subtype.ext
          exact congr_arg (Subtype.val : opKerQ h → TwoQudit 3) (bK.repr.injective (show bK.repr ⟨M.val, M.2.1⟩ = bK.repr 0 by
            rw [map_zero]; exact Finsupp.ext fun i => congr_fun (congr_arg Subtype.val h0) i))
        have hkerT_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker (F z)ᵀ.mulVecLin) :=
          (hcase1 z).trans (LinearMap.finrank_le_finrank_of_injective hinjT)
        -- Every `w ∈ range (F z)` is orthogonal to `ker (F z)ᵀ`, so `dim range (F z) ≤ 4 - dim ker (F z)ᵀ ≤ 2`!
        let KT := LinearMap.ker (F z)ᵀ.mulVecLin
        let evKT : (Fin 4 → ℂ) →ₗ[ℂ] Module.Dual ℂ KT :=
          { toFun := fun w =>
              { toFun := fun c => c.val ⬝ᵥ w
                map_add' := fun _ _ => add_dotProduct _ _ _
                map_smul' := fun _ _ => smul_dotProduct _ _ _ }
            map_add' := fun _ _ => LinearMap.ext fun _ => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, dotProduct_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, dotProduct_smul] }
        have hevKT_surj : Function.Surjective evKT := fun g => by
          obtain ⟨G, hG⟩ := g.exists_extend
          refine ⟨fun i => G (Pi.single i 1), LinearMap.ext fun c => ?_⟩
          have hc_exp : c.val = ∑ i : Fin 4, c.val i • Pi.single i (1 : ℂ) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          have hdot : c.val ⬝ᵥ (fun i => G (Pi.single i 1)) = G c.val := by
            conv_rhs => rw [hc_exp]
            rw [map_sum]; simp [dotProduct, map_smul]
          change c.val ⬝ᵥ (fun i => G (Pi.single i 1)) = g c
          rw [hdot]; exact LinearMap.congr_fun hG c
        have hle_ker : LinearMap.range (F z).mulVecLin ≤ LinearMap.ker evKT := by
          rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro c
          change c.val ⬝ᵥ (F z *ᵥ v) = 0
          have htr : c.val ⬝ᵥ (F z *ᵥ v) = ((F z)ᵀ *ᵥ c.val) ⬝ᵥ v := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          have hc0 : (F z)ᵀ *ᵥ c.val = 0 := c.2
          rw [htr, hc0, zero_dotProduct]
        have hrn := LinearMap.finrank_range_add_finrank_ker evKT
        rw [LinearMap.range_eq_top.mpr hevKT_surj, finrank_top, Subspace.dual_finrank_eq] at hrn
        have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
        have hmono := Submodule.finrank_mono hle_ker
        dsimp only [KT] at hrn
        omega
      have hfull_img : (⨆ z : Qudit 3, LinearMap.range (F z).mulVecLin) = ⊤ := by
        -- Orthogonal complement of `⨆ z, range (F z)` is `{ c : ∀ z, cᵀ (F z) = 0 } = { c : ∑ i, c i bK i = 0 } = 0`!
        let Simg := ⨆ z : Qudit 3, LinearMap.range (F z).mulVecLin
        by_contra hne
        have hlt : Module.finrank ℂ Simg < 4 := by
          have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne); simpa using h1
        let evS : (Fin 4 → ℂ) →ₗ[ℂ] (Simg →ₗ[ℂ] ℂ) :=
          { toFun := fun c =>
              { toFun := fun w => c ⬝ᵥ w.val
                map_add' := fun _ _ => dotProduct_add _ _ _
                map_smul' := fun _ _ => dotProduct_smul _ _ _ }
            map_add' := fun _ _ => LinearMap.ext fun _ => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_dotProduct]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_dotProduct] }
        have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evS) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker evS
          have hrg_le : Module.finrank ℂ (LinearMap.range evS) ≤ Module.finrank ℂ Simg := by
            have h1 := Submodule.finrank_le (LinearMap.range evS)
            rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h1; exact h1
          simp at hrn; omega
        rw [Module.finrank_pos_iff] at hker_pos
        obtain ⟨⟨c, hc⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker evS)
        have hsum0 : ∑ i : Fin 4, c i • bK i = 0 := Subtype.ext (by
          ext ⟨a, b⟩
          have hmem : F (Pi.single a 1) *ᵥ Pi.single b 1 ∈ Simg :=
            Submodule.mem_iSup_of_mem (Pi.single a 1) ⟨Pi.single b 1, rfl⟩
          have h0 : c ⬝ᵥ (F (Pi.single a 1) *ᵥ Pi.single b 1) = 0 :=
            LinearMap.congr_fun hc ⟨_, hmem⟩
          simp only [F, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec, Matrix.of_apply,
            Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
          change (∑ i : Fin 4, c i * (bK i).val (a, b)) = 0
          rw [← h0]; refine Finset.sum_congr rfl fun i _ => congr_arg _ ?_
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]; · simp
            · intro a' _ ha'; simp [ha']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro b' _ hb'; simp [Pi.single_apply, hb']
          · intro hm; exact absurd (Finset.mem_univ _) hm)
        exact hc_ne (Subtype.ext (funext (Fintype.linearIndependent_iff.mp bK.linearIndependent c hsum0)))
      -- Apply `bounded_rank2_mat43_compression`!
      obtain ⟨U, hdimU, k₀, hk₀_ne, hcomp⟩ := bounded_rank2_mat43_compression F hF_rk hno_right hfull_img
      -- Pick `v₀ ≠ 0` orthogonal to `U` (`dim U = 2`, so `U^⊥ = span{v₀}`), and show `ℂ³ ⊗ v₀ ⊆ opKerQ h` → `v₀ ⊗ v₀ ∈ opKerQ h`!
      let evU : (Fin 3 → ℂ) →ₗ[ℂ] (U →ₗ[ℂ] ℂ) :=
        { toFun := fun v =>
            { toFun := fun u => u.val ⬝ᵥ v
              map_add' := fun _ _ => add_dotProduct _ _ _
              map_smul' := fun _ _ => smul_dotProduct _ _ _ }
          map_add' := fun _ _ => LinearMap.ext fun _ => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, dotProduct_add]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, dotProduct_smul] }
      have hkerU_dim : Module.finrank ℂ (LinearMap.ker evU) = 1 := by
        have hsurj : Function.Surjective evU := by
          -- Dual of `U` has dim 2; every functional on `U` extends to `ℂ³`, represented by dotProduct!
          intro φ
          obtain ⟨Uc, hUc⟩ := Submodule.exists_isCompl U
          let extφ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
            φ.comp (LinearMap.fst ℂ U Uc) |>.comp (Submodule.prodEquivOfIsCompl U Uc hUc).symm.toLinearMap
          refine ⟨fun j => extφ (Pi.single j 1), LinearMap.ext fun u => ?_⟩
          have hu : u.val = ∑ j : Fin 3, u.val j • Pi.single j 1 := by
            ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
              simp [Fin.sum_univ_three]
          change u.val ⬝ᵥ (fun j => extφ (Pi.single j 1)) = φ u
          calc u.val ⬝ᵥ (fun j => extφ (Pi.single j 1))
              = extφ (∑ j : Fin 3, u.val j • Pi.single j 1) := by rw [map_sum]; simp [dotProduct, map_smul]
            _ = extφ u.val := by rw [← hu]
            _ = φ u := by simp [extφ]
        have hrn := LinearMap.finrank_range_add_finrank_ker evU
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap, Module.finrank_self,
          mul_one, hdimU] at hrn; simp at hrn; omega
      have hkerU_pos : 0 < Module.finrank ℂ (LinearMap.ker evU) := by omega
      rw [Module.finrank_pos_iff] at hkerU_pos
      obtain ⟨⟨v₀, hv₀U⟩, hv₀_ne'⟩ := exists_ne (0 : LinearMap.ker evU)
      have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀_ne' (Subtype.ext h0)
      have hkerU_eq : LinearMap.ker evU = Submodule.span ℂ {v₀} := by
        refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀U)) ?_).symm
        rw [finrank_span_singleton hv₀_ne, hkerU_dim]
      -- Subspace `K3 := { ∑ i, c i bK i | k₀ ⬝ᵥ c = 0 }` has dim 3 and lies inside `ℂ³ ⊗ v₀` (dim 3), so `K3 = ℂ³ ⊗ v₀`!
      let k0Fun : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun c => k₀ ⬝ᵥ c, map_add' := fun _ _ => dotProduct_add _ _ _, map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      have hk0_surj : Function.Surjective k0Fun := by
        have hex : ∃ i : Fin 4, k₀ i ≠ 0 := by by_contra h0; push Not at h0; exact hk₀_ne (funext h0)
        rcases hex with ⟨i, hi⟩; intro α; refine ⟨(α * (k₀ i)⁻¹) • Pi.single i 1, ?_⟩
        simp only [k0Fun, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, mul_one]; field_simp [hi]
        · intro j _ hj; simp [hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hker_k0_dim : Module.finrank ℂ (LinearMap.ker k0Fun) = 3 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker k0Fun
        rw [LinearMap.range_eq_top.mpr hk0_surj, finrank_top] at hrn; simp at hrn; omega
      let toK : (Fin 4 → ℂ) →ₗ[ℂ] TwoQudit 3 :=
        { toFun := fun c => ∑ i : Fin 4, c i • (bK i).val,
          map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib],
          map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
      have htoK_inj : Function.Injective toK := by
        rw [injective_iff_map_eq_zero]; intro c hc
        exact funext (Fintype.linearIndependent_iff.mp bK.linearIndependent c (Subtype.ext (by simpa [toK] using hc)))
      let K3 := (LinearMap.ker k0Fun).map toK
      have hK3_le_K : K3 ≤ opKerQ h := by
        rintro _ ⟨c, _, rfl⟩
        change (∑ i : Fin 4, c i • (bK i).val) ∈ opKerQ h
        exact Submodule.sum_mem _ fun i _ => (opKerQ h).smul_mem _ (bK i).2
      have hK3_le_ten : K3 ≤ tensorSubspace ⊤ (Submodule.span ℂ {v₀}) := by
        rintro _ ⟨c, hc, rfl⟩
        rw [mem_tensorSubspace_iff_slices]; refine ⟨fun _ => trivial, fun a => ?_⟩
        rw [← hkerU_eq, LinearMap.mem_ker]; apply LinearMap.ext; intro u
        -- `u ⬝ᵥ row_a(toK c) = c ⬝ᵥ (F e_a *ᵥ u) = 0` since `F e_a *ᵥ u ∈ span{k₀}` and `k₀ ⬝ᵥ c = 0`!
        have hm := hcomp (Pi.single a 1) u.val u.2
        rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
        have hcalc : u.val ⬝ᵥ (fun b => toK c (a, b)) = c ⬝ᵥ (F (Pi.single a 1) *ᵥ u.val) := by
          simp only [toK, F, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec, Matrix.of_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : ∀ i : Fin 4, (∑ b : Fin 3, (∑ a' : Fin 3, (Pi.single a (1 : ℂ) : Qudit 3) a' * (bK i).val (a', b)) * u.val b) =
              ∑ b : Fin 3, (bK i).val (a, b) * u.val b := fun i => Finset.sum_congr rfl fun b _ => by
            rw [Finset.sum_eq_single a]; · simp
            · intro a' _ ha'; simp [ha']
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
        change u.val ⬝ᵥ (fun b => toK c (a, b)) = 0
        rw [hcalc, ← hα, dotProduct_smul, dotProduct_comm, show k₀ ⬝ᵥ c = 0 from hc, smul_zero]
      have hdim_ten : Module.finrank ℂ (tensorSubspace (⊤ : Submodule ℂ (Qudit 3)) (Submodule.span ℂ {v₀})) = 3 := by
        let emb : Qudit 3 →ₗ[ℂ] TwoQudit 3 :=
          { toFun := fun x => tensorVecQ x v₀, map_add' := fun _ _ => by ext p; simp [tensorVecQ, add_mul],
            map_smul' := fun _ _ => by ext p; simp [tensorVecQ]; ring }
        have hinj : Function.Injective emb := by
          rw [injective_iff_map_eq_zero]; intro x hx
          have hex : ∃ b : Fin 3, v₀ b ≠ 0 := by by_contra h0; push Not at h0; exact hv₀_ne (funext h0)
          rcases hex with ⟨b, hb⟩; ext a; exact (mul_eq_zero.mp (congr_fun hx (a, b))).resolve_right hb
        have hrg : LinearMap.range emb = tensorSubspace ⊤ (Submodule.span ℂ {v₀}) := by
          ext M; constructor
          · rintro ⟨x, rfl⟩; rw [mem_tensorSubspace_iff_slices]
            exact ⟨fun _ => trivial, fun a => by rw [Submodule.mem_span_singleton]; exact ⟨x a, by ext b; simp [emb, tensorVecQ]⟩⟩
          · intro hM; have hrows := ((mem_tensorSubspace_iff_slices ⊤ (Submodule.span ℂ {v₀}) M).mp hM).2
            choose x hx using fun a => (Submodule.mem_span_singleton.mp (hrows a))
            exact ⟨x, by ext ⟨a, b⟩; simpa [emb, tensorVecQ] using congr_fun (hx a) b⟩
        rw [← hrg, LinearMap.finrank_range_of_inj hinj]; simp
      have hdimK3 : Module.finrank ℂ K3 = 3 := by
        have h1 := (Submodule.equivMapOfInjective toK htoK_inj (LinearMap.ker k0Fun)).finrank_eq
        rw [hker_k0_dim] at h1; exact h1.symm
      have hK3_eq : K3 = tensorSubspace ⊤ (Submodule.span ℂ {v₀}) :=
        Submodule.eq_of_le_of_finrank_eq hK3_le_ten (by rw [hdimK3, hdim_ten])
      have hv00 : tensorVecQ v₀ v₀ ∈ opKerQ h := by
        apply hK3_le_K; rw [hK3_eq, mem_tensorSubspace_iff_slices]
        exact ⟨fun _ => trivial, fun a => by rw [Submodule.mem_span_singleton]; exact ⟨v₀ a, by ext b; simp [tensorVecQ]⟩⟩
      exact (prodStateQ_ff_all_geometries h ⟨v₀, hv₀_ne, hv00⟩).1
  · -- Case 2: `∃ z₀, dim Kz (opKerQ h) z₀ = 1`!
    push Not at hcase1
    rcases hcase1 with ⟨z₀, hz₀_lt⟩
    have hz₀_eq1 : Module.finrank ℂ (Kz (opKerQ h) z₀) = 1 := by have := hKz_pos z₀; omega
    -- Subcase 2a: `∃ X (dim 2), ∃ v₀ ≠ 0, X ⊗ v₀ ⊆ opKerQ h` → `x2_tensor_e0_ff`!
    by_cases h2a : ∃ X : Submodule ℂ (Qudit 3), Module.finrank ℂ X = 2 ∧
        ∃ v₀ : Qudit 3, v₀ ≠ 0 ∧ ∀ x ∈ X, tensorVecQ x v₀ ∈ opKerQ h
    · rcases h2a with ⟨X, hdimX, v₀, hv₀, hXv⟩
      exact x2_tensor_e0_ff h hdimK hdim3 h5 hboth X hdimX v₀ hv₀ hXv
    · -- Subcase 2b: Every `N ∈ Kz (opKerQ h) z` (when `dim Kz = 1`) has rank `≤ 1` → `rank1_cramer_classify`!
      have hrk1 : ∀ z : Qudit 3, Module.finrank ℂ (Kz (opKerQ h) z) = 1 →
          ∀ N ∈ Kz (opKerQ h) z, ∃ u v : Qudit 3, N = tensorVecQ u v := by
        intro z hdimz N hN
        by_cases hN0 : N = 0
        · exact ⟨0, 0, by rw [hN0]; ext p; simp [tensorVecQ]⟩
        -- Since `BothSing3 h`, pick nonzero `Θ ∈ ker cFirst(z)`. Every `c`-slice of `Θ` lies in `Kz (opKerQ h) z = span{N}`!
        obtain ⟨Θ, hΘ, hΘne, hcF0⟩ := hboth.1 z
        have hKz_eq : Kz (opKerQ h) z = Submodule.span ℂ {N} := by
          refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hN)) ?_).symm
          rw [finrank_span_singleton hN0, hdimz]
        have hfac : ∀ c : Fin 3, ∃ α : ℂ, (fun p : Fin 3 × Fin 3 => Θ ![p.1, p.2, c]) = α • N := fun c => by
          have hmem : (fun p : Fin 3 × Fin 3 => Θ ![p.1, p.2, c]) ∈ Kz (opKerQ h) z :=
            ⟨sliceSpanL3_le_opKerQ h (Submodule.subset_span ⟨Θ, hΘ, c, rfl⟩), fun b => congr_fun hcF0 (b, c)⟩
          rw [hKz_eq, Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
        choose w hw using hfac
        have hw_ne : w ≠ 0 := fun h0 => hΘne (by
          ext s; have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
          rw [← hs]; have := congr_fun (hw (s 2)) (s 0, s 1)
          simp [h0] at this; exact this)
        -- Every row `r_a := fun b => N (a, b)` satisfies `r_a ⊗ w ∈ opKerQ h`!
        let RN : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fun a : Fin 3 => (fun b : Fin 3 => N (a, b)))
        have hRN_w : ∀ x ∈ RN, tensorVecQ x w ∈ opKerQ h := by
          intro x hx; refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨a, rfl⟩
            have heq : tensorVecQ (fun b => N (a, b)) w = (fun p : Fin 3 × Fin 3 => Θ ![a, p.1, p.2]) := by
              ext ⟨b, c⟩; have h1 := congr_fun (hw c) (a, b)
              simpa [tensorVecQ, mul_comm] using h1.symm
            rw [heq]; exact sliceSpanR3_le_opKerQ h (Submodule.subset_span ⟨Θ, hΘ, a, rfl⟩)
          · have heq : tensorVecQ (0 : Qudit 3) w = 0 := by ext p; simp [tensorVecQ]
            rw [heq]; exact (opKerQ h).zero_mem
          · intro x₁ x₂ _ _ h1 h2
            have heq : tensorVecQ (x₁ + x₂) w = tensorVecQ x₁ w + tensorVecQ x₂ w := by ext p; simp [tensorVecQ, add_mul]
            rw [heq]; exact (opKerQ h).add_mem h1 h2
          · intro α x₁ _ h1
            have heq : tensorVecQ (α • x₁) w = α • tensorVecQ x₁ w := by ext p; simp [tensorVecQ]; ring
            rw [heq]; exact (opKerQ h).smul_mem α h1
        -- `dim RN ≤ 1` (else `∃ X ≤ RN` of dim 2 with `X ⊗ w ⊆ opKerQ h`, contradicting `h2a`!)
        have hdimRN : Module.finrank ℂ RN ≤ 1 := by
          by_contra hgt; push Not at hgt
          let bRN := Module.finBasis ℂ RN
          let X : Submodule ℂ (Qudit 3) :=
            Submodule.span ℂ {(bRN ⟨0, by omega⟩).val, (bRN ⟨1, by omega⟩).val}
          have hliX : LinearIndependent ℂ ![(bRN ⟨0, by omega⟩).val, (bRN ⟨1, by omega⟩).val] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            have hdep : g 0 • bRN ⟨0, by omega⟩ + g 1 • bRN ⟨1, by omega⟩ = 0 := Subtype.ext (by
              simpa [Fin.sum_univ_two] using hg)
            have h1 := congr_arg bRN.repr hdep
            rw [map_add, map_smul, map_smul, map_zero, Module.Basis.repr_self, Module.Basis.repr_self] at h1
            intro i; fin_cases i
            · have := congr_arg (fun f => f ⟨0, by omega⟩) h1; simpa [Finsupp.single_apply] using this
            · have := congr_arg (fun f => f ⟨1, by omega⟩) h1; simpa [Finsupp.single_apply] using this
          have hdimX : Module.finrank ℂ X = 2 := by
            have hset : X = Submodule.span ℂ (Set.range ![(bRN ⟨0, by omega⟩).val, (bRN ⟨1, by omega⟩).val]) := by
              dsimp only [X]; congr 1; exact range_vec2 _ _
            rw [hset, finrank_span_eq_card hliX]; simp
          have hX_le : X ≤ RN := by rw [Submodule.span_le]; rintro _ (rfl | rfl); exact (bRN ⟨0, _⟩).2; exact (bRN ⟨1, _⟩).2
          exact h2a ⟨X, hdimX, w, hw_ne, fun x hx => hRN_w x (hX_le hx)⟩
        -- Since `N ≠ 0` and `dim RN ≤ 1`, `RN = span{v}` and `N = u ⊗ v`!
        have hex_a : ∃ a₀ : Fin 3, (fun b : Fin 3 => N (a₀, b)) ≠ 0 := by
          by_contra hall; push Not at hall; apply hN0; ext ⟨a, b⟩; exact congr_fun (hall a) b
        rcases hex_a with ⟨a₀, ha₀⟩
        let v : Qudit 3 := fun b => N (a₀, b)
        have hRN_eq : RN = Submodule.span ℂ {v} := by
          have hle : Submodule.span ℂ {v} ≤ RN := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨a₀, rfl⟩))
          have hge := Submodule.finrank_mono hle
          rw [finrank_span_singleton ha₀] at hge
          exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton ha₀]; omega)).symm
        have hrow : ∀ a : Fin 3, ∃ α : ℂ, (fun b : Fin 3 => N (a, b)) = α • v := fun a => by
          have hm : (fun b : Fin 3 => N (a, b)) ∈ Submodule.span ℂ {v} := hRN_eq ▸ Submodule.subset_span ⟨a, rfl⟩
          rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
        choose u hu using hrow
        exact ⟨u, v, by ext ⟨a, b⟩; simpa [tensorVecQ] using congr_fun (hu a) b⟩
      -- Apply `rank1_cramer_classify`!
      rcases rank1_cramer_classify (opKerQ h) hdimK ⟨z₀, hz₀_eq1⟩ hrk1 with
          ⟨S, hdimS, hsub⟩ | ⟨X, hdimX, v₀, hv₀, hXv⟩ | ⟨S, Y, hdimS, hdimY, h3⟩
      · exact subspace_row_supp_le_two_ff h S hdimS hsub h5
      · exact absurd ⟨X, hdimX, v₀, hv₀, hXv⟩ h2a
      · exact subspace_S_Y2_dim3_ff h hdimK hdim3 h5 hboth S Y hdimS hdimY h3


/-- **Corollary (`dim K = 4, g_3 ≥ 5`)**:
    For EVERY two-qutrit interaction `h` with `dim opKerQ h = 4`, `5 ≤ dim G_3(h)`, and
    `IsFF1DOpenQ h 5`, `∀ L, IsFF1DOpenQ h L`! -/
theorem qutrit_dimK_four_g3_ge_five_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hge5 : 5 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (h5 : IsFF1DOpenQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L :=
  qutrit_dimK_four_g3_ge_four_both_sing_ff h hdimK (by omega) h5
    (bothSing3_of_finrank_ge_five h hdimK hge5)

end PU2
