module

public import PU2.QuditBasic

@[expose] public section


/-!
# PU2.QuquartCert: Sparse Pure-Kernel Algebraic Certificate Engine for Ququarts (`d = 4`)

Provides pure-kernel, zero-`native_decide`, zero-axiom verification machinery for exact ququart
(`d = 4`) frustration-freeness witnesses and frustration proofs at high bond dimensions (`D ≤ 60`):

1. **Sparse Integer Graded Matrix Engine (`SparseRow`, `SparseMat`, `evalSparseGraded`)**:
   Represents graded right-multiplication matrices as sparse `(col, coeff)` row lists and verifies
   all open-chain bond identities `∑ c_{ab} M_i^{(a)} M_{i+1}^{(b)} = 0` in `O(D · nnz²)` kernel
   reductions via sorted sparse-row cancellation (`evalRelRow ... = []`), achieving >100× speedup
   over dense `O(D³)` matrix multiplication while remaining 100% pure-kernel `decide`.
2. **4-Way Radix-Trie Noncommutative Polynomial Checker (`Poly4`, `WordTrie4`, `satisfiesPoly4_of_cert`)**:
   Verifies homogeneous noncommutative Gröbner-basis derivations on `Fin 4` in `O(N · L)` time.
3. **Deglex Strong-Induction Frustration Engine (`state_eq_zero_of_gb_and_basis4`)**:
   Combines a finite Gröbner basis on `Fin 4` with a prefix-list step check (`B_0, …, B_L`) and
   empty/vanishing `B_L` to conclude `ψ = 0`.
-/

namespace PU2

/-! ### Part 1: Pure-Kernel Sparse Integer Graded Matrix Engine (`d = 4`) -/

/-- A sparse row vector represented as a list of `(column_index, integer_coeff)` pairs. -/
abbrev SparseRow := List (ℕ × ℤ)

/-- A sparse matrix represented as a list of sparse rows (row `i` is `M.getD i []`). -/
abbrev SparseMat := List SparseRow

/-- Linear functional evaluation of a `SparseRow` against any column-vector `v : ℕ → ℤ`. -/
def evalSparseRow (v : ℕ → ℤ) : SparseRow → ℤ
  | [] => 0
  | (j, c) :: rest => c * v j + evalSparseRow v rest

/-- Insert `(j, c)` into a sorted `SparseRow`, combining matching columns and dropping zeros. -/
def addSparseEntry (j : ℕ) (c : ℤ) : SparseRow → SparseRow
  | [] => if c == 0 then [] else [(j, c)]
  | (k, d) :: rest =>
    if j < k then
      if c == 0 then (k, d) :: rest else (j, c) :: (k, d) :: rest
    else if j == k then
      let s := c + d
      if s == 0 then rest else (k, s) :: rest
    else
      (k, d) :: addSparseEntry j c rest

lemma evalSparseRow_addSparseEntry (v : ℕ → ℤ) (j : ℕ) (c : ℤ) (r : SparseRow) :
    evalSparseRow v (addSparseEntry j c r) = c * v j + evalSparseRow v r := by
  induction r with
  | nil =>
    simp only [addSparseEntry, evalSparseRow]
    by_cases hc : c = 0
    · subst hc; simp [evalSparseRow]
    · simp [hc, evalSparseRow]
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    simp only [addSparseEntry]
    split_ifs with h1 h2 h3 h4
    · simp only [beq_iff_eq] at h2; subst h2; simp [evalSparseRow]
    · simp [evalSparseRow]
    · simp only [beq_iff_eq] at h3 h4; subst h3
      simp only [evalSparseRow]
      have : c * v j + (d * v j + evalSparseRow v tl) = (c + d) * v j + evalSparseRow v tl := by ring
      rw [this, h4, zero_mul, zero_add]
    · simp only [beq_iff_eq] at h3; subst h3
      simp only [evalSparseRow]; ring
    · simp only [evalSparseRow, ih]; ring

/-- Accumulate `c • r` into `acc` using `addSparseEntry`. -/
def addScaledSparseRow (c : ℤ) : SparseRow → SparseRow → SparseRow
  | [], acc => acc
  | (j, d) :: rest, acc => addScaledSparseRow c rest (addSparseEntry j (c * d) acc)

lemma evalSparseRow_addScaledSparseRow (v : ℕ → ℤ) (c : ℤ) (r : SparseRow) :
    ∀ acc : SparseRow,
      evalSparseRow v (addScaledSparseRow c r acc) = c * evalSparseRow v r + evalSparseRow v acc := by
  induction r with
  | nil => intro acc; simp [addScaledSparseRow, evalSparseRow]
  | cons hd tl ih =>
    rcases hd with ⟨j, d⟩
    intro acc
    simp only [addScaledSparseRow, ih, evalSparseRow_addSparseEntry, evalSparseRow]
    ring

/-- Multiply a sparse row `r` on the right by sparse matrix `B`, accumulating into `acc`. -/
def mulSparseRowMatAcc (B : SparseMat) : SparseRow → SparseRow → SparseRow
  | [], acc => acc
  | (j, c) :: rest, acc => mulSparseRowMatAcc B rest (addScaledSparseRow c (B.getD j []) acc)

/-- Multiply sparse row `r` on the right by sparse matrix `B`. -/
def mulSparseRowMat (r : SparseRow) (B : SparseMat) : SparseRow :=
  mulSparseRowMatAcc B r []

lemma evalSparseRow_mulSparseRowMatAcc (v : ℕ → ℤ) (B : SparseMat) (r : SparseRow) :
    ∀ acc : SparseRow,
      evalSparseRow v (mulSparseRowMatAcc B r acc) =
        evalSparseRow (fun j => evalSparseRow v (B.getD j [])) r + evalSparseRow v acc := by
  induction r with
  | nil => intro acc; simp [mulSparseRowMatAcc, evalSparseRow]
  | cons hd tl ih =>
    rcases hd with ⟨j, c⟩
    intro acc
    simp only [mulSparseRowMatAcc, ih, evalSparseRow_addScaledSparseRow, evalSparseRow]
    ring

lemma evalSparseRow_mulSparseRowMat (v : ℕ → ℤ) (r : SparseRow) (B : SparseMat) :
    evalSparseRow v (mulSparseRowMat r B) =
      evalSparseRow (fun j => evalSparseRow v (B.getD j [])) r := by
  simp [mulSparseRowMat, evalSparseRow_mulSparseRowMatAcc, evalSparseRow]

/-- Sparse row-matrix product `∑ (c, a, b) ∈ rel, c * (A a)[i] * (B b)`. -/
def evalRelSparseRowAcc (A B : Fin 4 → SparseMat) (i : ℕ) :
    List (ℤ × Fin 4 × Fin 4) → SparseRow → SparseRow
  | [], acc => acc
  | (c, a, b) :: rest, acc =>
    evalRelSparseRowAcc A B i rest
      (addScaledSparseRow c (mulSparseRowMat ((A a).getD i []) (B b)) acc)

/-- Sparse normal form of `∑ (c, a, b) ∈ rel, c * (A a)[i] * (B b)`. -/
def evalRelSparseRow (A B : Fin 4 → SparseMat) (i : ℕ) (rel : List (ℤ × Fin 4 × Fin 4)) : SparseRow :=
  evalRelSparseRowAcc A B i rel []

/-- Evaluate a relation list against any bilinear function `f : Fin 4 → Fin 4 → ℤ`. -/
def evalRelList4 (f : Fin 4 → Fin 4 → ℤ) : List (ℤ × Fin 4 × Fin 4) → ℤ
  | [] => 0
  | (c, a, b) :: rest => c * f a b + evalRelList4 f rest

lemma evalSparseRow_evalRelSparseRowAcc (v : ℕ → ℤ) (A B : Fin 4 → SparseMat) (i : ℕ)
    (rel : List (ℤ × Fin 4 × Fin 4)) :
    ∀ acc : SparseRow,
      evalSparseRow v (evalRelSparseRowAcc A B i rel acc) =
        evalRelList4 (fun a b => evalSparseRow (fun j => evalSparseRow v ((B b).getD j []))
          ((A a).getD i [])) rel + evalSparseRow v acc := by
  induction rel with
  | nil => intro acc; simp [evalRelSparseRowAcc, evalRelList4]
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b⟩
    intro acc
    simp only [evalRelSparseRowAcc, evalRelList4, ih, evalSparseRow_addScaledSparseRow,
      evalSparseRow_mulSparseRowMat]
    ring

lemma evalRelList4_eq_zero_of_sparse_nil {A B : Fin 4 → SparseMat} {i : ℕ}
    {rel : List (ℤ × Fin 4 × Fin 4)} (h : evalRelSparseRow A B i rel = []) (v : ℕ → ℤ) :
    evalRelList4 (fun a b => evalSparseRow (fun j => evalSparseRow v ((B b).getD j []))
      ((A a).getD i [])) rel = 0 := by
  have h1 := evalSparseRow_evalRelSparseRowAcc v A B i rel []
  rw [show evalRelSparseRowAcc A B i rel [] = [] from h] at h1
  simpa [evalSparseRow] using h1.symm

/-- Check that every column index appearing in a `SparseRow` is `< n`. -/
def rowBounded (n : ℕ) (r : SparseRow) : Prop :=
  ∀ p ∈ r, p.1 < n

lemma rowBounded_addSparseEntry {n j : ℕ} {c : ℤ} {r : SparseRow}
    (hj : j < n) (hr : rowBounded n r) : rowBounded n (addSparseEntry j c r) := by
  induction r with
  | nil =>
    intro p hp; simp only [addSparseEntry] at hp
    split_ifs at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact hj
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    have hk : k < n := hr (k, d) List.mem_cons_self
    have htl : rowBounded n tl := fun p hp => hr p (List.mem_cons_of_mem _ hp)
    intro p hp; simp only [addSparseEntry] at hp
    split_ifs at hp
    · exact hr p hp
    · rcases List.mem_cons.mp hp with rfl | hrest
      · exact hj
      · exact hr p hrest
    · exact htl p hp
    · rcases List.mem_cons.mp hp with rfl | hrest
      · exact hk
      · exact htl p hrest
    · rcases List.mem_cons.mp hp with rfl | hrest
      · exact hk
      · exact ih htl p hrest

lemma rowBounded_addScaledSparseRow {n : ℕ} {c : ℤ} {r : SparseRow}
    (hr : rowBounded n r) : ∀ {acc : SparseRow}, rowBounded n acc →
      rowBounded n (addScaledSparseRow c r acc) := by
  induction r with
  | nil => intro acc hacc; exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨j, d⟩
    intro acc hacc
    exact ih (fun p hp => hr p (List.mem_cons_of_mem _ hp))
      (rowBounded_addSparseEntry (hr (j, d) List.mem_cons_self) hacc)

/-- Boolean check that all entries of a `SparseMat` have column indices `< n`. -/
def matColBounded (n : ℕ) (M : SparseMat) : Bool :=
  M.all fun row => row.all fun p => decide (p.1 < n)

lemma matColBounded_row {n : ℕ} {M : SparseMat} (hM : matColBounded n M = true) (j : ℕ) :
    rowBounded n (M.getD j []) := by
  intro p hp
  by_cases hj : j < M.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hp
    simp only [matColBounded, List.all_eq_true, decide_eq_true_eq] at hM
    exact hM (M[j]'hj) (List.getElem_mem hj) p hp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at hp
    simp at hp

lemma rowBounded_mulSparseRowMat {n : ℕ} {r : SparseRow} {B : SparseMat}
    (hB : matColBounded n B = true) : rowBounded n (mulSparseRowMat r B) := by
  have hacc : ∀ (r' acc : SparseRow), rowBounded n acc → rowBounded n (mulSparseRowMatAcc B r' acc) := by
    intro r'
    induction r' with
    | nil => intro acc hacc; exact hacc
    | cons hd tl ih =>
      rcases hd with ⟨j, c⟩
      intro acc hacc
      exact ih _ (rowBounded_addScaledSparseRow (matColBounded_row hB j) hacc)
  exact hacc r [] (fun _ h => by simp at h)

/-- Prefix sparse row `e_0 · M_0(s_0) · … · M_{k-1}(s_{k-1})`. -/
def sparsePref {L : ℕ} (M : Fin L → Fin 4 → SparseMat) (s : Fin L → Fin 4) :
    ∀ (k : ℕ), k ≤ L → SparseRow
  | 0, _ => [(0, 1)]
  | k + 1, hk => mulSparseRowMat (sparsePref M s k (by omega)) (M ⟨k, by omega⟩ (s ⟨k, by omega⟩))

/-- Suffix column vector `M_{L-r}(s_{L-r}) · … · M_{L-1}(s_{L-1}) · τ`. -/
def sparseSuff {L : ℕ} (M : Fin L → Fin 4 → SparseMat) (τ : ℕ → ℤ) (s : Fin L → Fin 4) :
    ∀ (r : ℕ), r ≤ L → (ℕ → ℤ)
  | 0, _ => τ
  | r + 1, hr =>
    fun i => evalSparseRow (sparseSuff M τ s r (by omega)) ((M ⟨L - (r + 1), by omega⟩ (s ⟨L - (r + 1), by omega⟩)).getD i [])

/-- Sparse graded chain state amplitude `e_0 · M_0(s_0) · … · M_{L-1}(s_{L-1}) · τ` in `ℤ`. -/
def evalSparseGraded {L : ℕ} (M : Fin L → Fin 4 → SparseMat) (τ : ℕ → ℤ) (s : Fin L → Fin 4) : ℤ :=
  evalSparseRow τ (sparsePref M s L le_rfl)

lemma sparsePref_congr_lt {L : ℕ} (M : Fin L → Fin 4 → SparseMat) (s₁ s₂ : Fin L → Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ L), (∀ j : Fin L, j.val < k → s₁ j = s₂ j) →
      sparsePref M s₁ k hk = sparsePref M s₂ k hk
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    simp only [sparsePref]
    rw [sparsePref_congr_lt M s₁ s₂ k (by omega) (fun j hj => h j (by omega))]
    rw [h ⟨k, by omega⟩ (by dsimp; omega)]

lemma sparseSuff_congr_ge {L : ℕ} (M : Fin L → Fin 4 → SparseMat) (τ : ℕ → ℤ) (s₁ s₂ : Fin L → Fin 4) :
    ∀ (r : ℕ) (hr : r ≤ L), (∀ j : Fin L, L - r ≤ j.val → s₁ j = s₂ j) →
      sparseSuff M τ s₁ r hr = sparseSuff M τ s₂ r hr
  | 0, _, _ => rfl
  | r + 1, hr, h => by
    funext i
    simp only [sparseSuff]
    rw [sparseSuff_congr_ge M τ s₁ s₂ r (by omega) (fun j hj => h j (by omega))]
    rw [h ⟨L - (r + 1), by omega⟩ (by dsimp; omega)]

lemma evalSparseGraded_split {L : ℕ} (M : Fin L → Fin 4 → SparseMat) (τ : ℕ → ℤ) (s : Fin L → Fin 4) :
    ∀ (r : ℕ) (hr : r ≤ L),
      evalSparseGraded M τ s =
        evalSparseRow (sparseSuff M τ s r hr) (sparsePref M s (L - r) (by omega))
  | 0, _ => by simp [evalSparseGraded, sparseSuff]
  | r + 1, hr => by
    rw [evalSparseGraded_split M τ s r (by omega)]
    have hstep : L - r = (L - (r + 1)) + 1 := by omega
    have hcast : ∀ (a b : ℕ) (ha : a ≤ L) (hb : b ≤ L), a = b →
        sparsePref M s a ha = sparsePref M s b hb := by
      intro a b ha hb hab; subst hab; rfl
    rw [hcast (L - r) ((L - (r + 1)) + 1) (by omega) (by omega) hstep]
    simp only [sparsePref, evalSparseRow_mulSparseRowMat, sparseSuff]

lemma sparsePref_bounded {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : Fin L → Fin 4 → SparseMat)
    (hdim0 : 0 < dims 0)
    (hbnd : ∀ (k : Fin L) (a : Fin 4), matColBounded (dims k.succ) (M k a) = true)
    (s : Fin L → Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ L), rowBounded (dims ⟨k, by omega⟩) (sparsePref M s k hk)
  | 0, _ => fun p hp => by
    simp only [sparsePref, List.mem_singleton] at hp; subst hp; exact hdim0
  | k + 1, hk =>
    rowBounded_mulSparseRowMat (hbnd ⟨k, by omega⟩ (s ⟨k, by omega⟩))

lemma evalSparseRow_zero_of_bounded {n : ℕ} {r : SparseRow} {v : ℕ → ℤ}
    (hr : rowBounded n r) (hv : ∀ i < n, v i = 0) : evalSparseRow v r = 0 := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨j, c⟩
    simp only [evalSparseRow]
    rw [hv j (hr (j, c) List.mem_cons_self), mul_zero, zero_add]
    exact ih (fun p hp => hr p (List.mem_cons_of_mem _ hp))

lemma evalRelList4_evalSparseRow_comm {r : SparseRow} (f : Fin 4 → Fin 4 → ℕ → ℤ)
    (rel : List (ℤ × Fin 4 × Fin 4)) :
    evalRelList4 (fun a b => evalSparseRow (f a b) r) rel =
      evalSparseRow (fun i => evalRelList4 (fun a b => f a b i) rel) r := by
  induction r with
  | nil =>
    simp only [evalSparseRow]
    induction rel with
    | nil => rfl
    | cons hd tl ih => rcases hd with ⟨c, a, b⟩; simp [evalRelList4, ih]
  | cons hd tl ih =>
    rcases hd with ⟨j, d⟩
    simp only [evalSparseRow]
    rw [← ih]
    clear ih
    induction rel with
    | nil => simp [evalRelList4]
    | cons hd' tl' ih' =>
      rcases hd' with ⟨c, a, b⟩
      simp only [evalRelList4]
      rw [ih']; ring

/-- Boolean check that all rows `0 ≤ i < m` satisfy `evalRelSparseRow A B i rel = []`. -/
def checkBondRel4 (m : ℕ) (A B : Fin 4 → SparseMat) (rel : List (ℤ × Fin 4 × Fin 4)) : Bool :=
  (List.range m).all fun i => (evalRelSparseRow A B i rel).isEmpty

/-- **Master Sparse Graded Bond-Annihilation Theorem (`d = 4`)**:
    Pure-kernel check `checkBondRel4 (dims i) (M i) (M (i+1)) rel = true` plus column bounds
    implies `evalSparseGraded M τ` is annihilated by `rel` on bond `(i, i + 1)` for EVERY `t`! -/
theorem evalSparseGraded_bond_rel_zero {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : Fin L → Fin 4 → SparseMat) (τ : ℕ → ℤ)
    (hdim0 : 0 < dims 0)
    (hbnd : ∀ (k : Fin L) (a : Fin 4), matColBounded (dims k.succ) (M k a) = true)
    (i : Fin L) (hi : i.val + 1 < L)
    (rel : List (ℤ × Fin 4 × Fin 4))
    (hcheck : checkBondRel4 (dims i.castSucc) (M i) (M ⟨i.val + 1, hi⟩) rel = true)
    (t : Fin L → Fin 4) :
    evalRelList4 (fun a b => evalSparseGraded M τ (setTwoQ t i ⟨i.val + 1, hi⟩ a b)) rel = 0 := by
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  have hfactor : ∀ a b : Fin 4,
      evalSparseGraded M τ (setTwoQ t i ⟨i.val + 1, hi⟩ a b) =
        evalSparseRow
          (fun r => evalSparseRow (fun j => evalSparseRow (sparseSuff M τ t (L - (i.val + 2)) (by omega))
            ((M ⟨i.val + 1, hi⟩ b).getD j [])) ((M i a).getD r []))
          (sparsePref M t i.val (by omega)) := by
    intro a b
    let s := setTwoQ t i ⟨i.val + 1, hi⟩ a b
    rw [evalSparseGraded_split M τ s (L - i.val) (by omega)]
    have hLsub : L - (L - i.val) = i.val := by omega
    have hpref_cast : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L), k₁ = k₂ →
        sparsePref M s k₁ hk₁ = sparsePref M s k₂ hk₂ := by
      intro k₁ k₂ hk₁ hk₂ heq; subst heq; rfl
    rw [hpref_cast (L - (L - i.val)) i.val (by omega) (by omega) hLsub]
    rw [sparsePref_congr_lt M s t i.val (by omega) (fun j hj => by
      have h1 : j ≠ i := fun e => by rw [e] at hj; omega
      have h2 : j ≠ ⟨i.val + 1, hi⟩ := fun e => by rw [e] at hj; dsimp at hj; omega
      simp [s, setTwoQ, h1, h2])]
    have hsuff_cast : ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ ≤ L) (hr₂ : r₂ ≤ L), r₁ = r₂ →
        sparseSuff M τ s r₁ hr₁ = sparseSuff M τ s r₂ hr₂ := by
      intro r₁ r₂ hr₁ hr₂ heq; subst heq; rfl
    have hr1 : L - i.val = (L - (i.val + 1)) + 1 := by omega
    have hr2 : L - (i.val + 1) = (L - (i.val + 2)) + 1 := by omega
    rw [hsuff_cast (L - i.val) ((L - (i.val + 1)) + 1) (by omega) (by omega) hr1]
    simp only [sparseSuff]
    have hi_eq : (⟨L - ((L - (i.val + 1)) + 1), by omega⟩ : Fin L) = i := by
      apply Fin.ext; dsimp; omega
    have hsi : s i = a := setTwoQ_first t i ⟨i.val + 1, hi⟩ a b
    rw [hi_eq, hsi]
    congr 1; funext r
    rw [hsuff_cast (L - (i.val + 1)) ((L - (i.val + 2)) + 1) (by omega) (by omega) hr2]
    simp only [sparseSuff]
    have hi1_eq : (⟨L - ((L - (i.val + 2)) + 1), by omega⟩ : Fin L) = ⟨i.val + 1, hi⟩ := by
      apply Fin.ext; dsimp; omega
    have hsi1 : s ⟨i.val + 1, hi⟩ = b := setTwoQ_second t hne a b
    rw [hi1_eq, hsi1]
    congr 1; funext j
    rw [sparseSuff_congr_ge M τ s t (L - (i.val + 2)) (by omega) (fun k hk => by
      have h1 : k ≠ i := fun e => by rw [e] at hk; omega
      have h2 : k ≠ ⟨i.val + 1, hi⟩ := fun e => by rw [e] at hk; dsimp at hk; omega
      simp [s, setTwoQ, h1, h2])]
  have heq : evalRelList4 (fun a b => evalSparseGraded M τ (setTwoQ t i ⟨i.val + 1, hi⟩ a b)) rel =
      evalSparseRow (fun r => evalRelList4 (fun a b =>
        evalSparseRow (fun j => evalSparseRow (sparseSuff M τ t (L - (i.val + 2)) (by omega))
          ((M ⟨i.val + 1, hi⟩ b).getD j [])) ((M i a).getD r [])) rel)
        (sparsePref M t i.val (by omega)) := by
    have h1 : (fun a b => evalSparseGraded M τ (setTwoQ t i ⟨i.val + 1, hi⟩ a b)) =
        (fun a b => evalSparseRow (fun r => evalSparseRow (fun j =>
          evalSparseRow (sparseSuff M τ t (L - (i.val + 2)) (by omega))
            ((M ⟨i.val + 1, hi⟩ b).getD j [])) ((M i a).getD r []))
          (sparsePref M t i.val (by omega))) := by
      funext a b; exact hfactor a b
    rw [h1]
    exact evalRelList4_evalSparseRow_comm _ rel
  rw [heq]
  refine evalSparseRow_zero_of_bounded (sparsePref_bounded dims M hdim0 hbnd t i.val (by omega)) ?_
  intro r hr
  simp only [checkBondRel4, List.all_eq_true, List.mem_range, List.isEmpty_iff] at hcheck
  exact evalRelList4_eq_zero_of_sparse_nil (hcheck r hr) _

/-! ### Part 2: Reflective 4-Way Radix-Trie NC Polynomial & GB Frustration Engine (`d = 4`) -/

/-- A homogeneous noncommutative integer polynomial on 4 generators `Fin 4`. -/
abbrev Poly4 := List (ℤ × List (Fin 4))

/-- Patch a contiguous subword `u` into `s : Fin L → Fin 4` starting at index `p`. -/
def patchWord4 {L : ℕ} (s : Fin L → Fin 4) (p : ℕ) (u : List (Fin 4)) : Fin L → Fin 4 :=
  fun i => if h : p ≤ i.val ∧ i.val < p + u.length then u[i.val - p]'(by omega) else s i

/-- Evaluate `P : Poly4` on `ψ : QState 4 (Fin L)` at offset `p` and background `s`. -/
def evalPoly4 {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4) : Poly4 → ℂ
  | [] => 0
  | (c, u) :: rest => (c : ℂ) * ψ (patchWord4 s p u) + evalPoly4 ψ p s rest

lemma evalPoly4_append {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4) (P Q : Poly4) :
    evalPoly4 ψ p s (P ++ Q) = evalPoly4 ψ p s P + evalPoly4 ψ p s Q := by
  induction P with
  | nil => simp [evalPoly4]
  | cons hd tl ih => rcases hd with ⟨c, u⟩; simp only [List.cons_append, evalPoly4, ih, add_assoc]

def shiftScalePoly4 (c : ℤ) (l r : List (Fin 4)) (P : Poly4) : Poly4 :=
  P.map fun (a, u) => (c * a, l ++ u ++ r)

lemma patchWord4_shift {L : ℕ} (s : Fin L → Fin 4) (p : ℕ) (l u r : List (Fin 4)) :
    patchWord4 (patchWord4 s p (l ++ List.replicate u.length 0 ++ r)) (p + l.length) u =
      patchWord4 s p (l ++ u ++ r) := by
  funext i; simp only [patchWord4]
  by_cases hmid : p + l.length ≤ i.val ∧ i.val < p + l.length + u.length
  · have htot : p ≤ i.val ∧ i.val < p + (l ++ u ++ r).length := by simp; omega
    simp only [hmid, htot, and_self, ↓reduceDIte]
    have h1 : i.val - p < (l ++ u).length := by simp; omega
    rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
    congr 1; omega
  · simp only [hmid, ↓reduceDIte]
    by_cases htot : p ≤ i.val ∧ i.val < p + (l ++ u ++ r).length
    · have htot0 : p ≤ i.val ∧ i.val < p + (l ++ List.replicate u.length 0 ++ r).length := by
        simp at htot ⊢; omega
      simp only [htot, htot0, and_self, ↓reduceDIte]
      by_cases hleft : i.val < p + l.length
      · have h1 : i.val - p < l.length := by omega
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1,
          List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      · have hright : p + l.length + u.length ≤ i.val := by omega
        rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        congr 1; simp
    · have htot0 : ¬ (p ≤ i.val ∧ i.val < p + (l ++ List.replicate u.length 0 ++ r).length) := by
        simp at htot ⊢; omega
      simp only [htot, htot0, ↓reduceDIte]

def isHomog4 (deg : ℕ) (P : Poly4) : Bool :=
  P.all fun (_, u) => u.length == deg

lemma evalPoly4_shiftScale {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4)
    (deg : ℕ) (c : ℤ) (l r : List (Fin 4)) (P : Poly4) (hdeg : isHomog4 deg P = true) :
    evalPoly4 ψ p s (shiftScalePoly4 c l r P) =
      (c : ℂ) * evalPoly4 ψ (p + l.length) (patchWord4 s p (l ++ List.replicate deg 0 ++ r)) P := by
  induction P with
  | nil => simp [shiftScalePoly4, evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨a, u⟩
    simp only [isHomog4, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hdeg
    rcases hdeg with ⟨hu, htl⟩
    change ((c * a : ℤ) : ℂ) * ψ (patchWord4 s p (l ++ u ++ r)) +
        evalPoly4 ψ p s (shiftScalePoly4 c l r tl) = _
    simp only [evalPoly4]
    rw [ih htl, ← hu, patchWord4_shift, Int.cast_mul]; ring

/-- 4-way radix trie on `Fin 4` words for `O(N · L)` canonical polynomial normalization! -/
inductive WordTrie4
  | empty
  | node (val : ℤ) (c0 c1 c2 c3 : WordTrie4)
  deriving DecidableEq

def WordTrie4.mkNode (val : ℤ) (c0 c1 c2 c3 : WordTrie4) : WordTrie4 :=
  match val, c0, c1, c2, c3 with
  | 0, .empty, .empty, .empty, .empty => .empty
  | _, _, _, _, _ => .node val c0 c1 c2 c3

def WordTrie4.addWord (c : ℤ) : List (Fin 4) → WordTrie4 → WordTrie4
  | [], .empty => WordTrie4.mkNode c .empty .empty .empty .empty
  | [], .node v c0 c1 c2 c3 => WordTrie4.mkNode (v + c) c0 c1 c2 c3
  | a :: rest, .empty =>
    match a with
    | ⟨0, _⟩ => WordTrie4.mkNode 0 (WordTrie4.addWord c rest .empty) .empty .empty .empty
    | ⟨1, _⟩ => WordTrie4.mkNode 0 .empty (WordTrie4.addWord c rest .empty) .empty .empty
    | ⟨2, _⟩ => WordTrie4.mkNode 0 .empty .empty (WordTrie4.addWord c rest .empty) .empty
    | ⟨3, _⟩ => WordTrie4.mkNode 0 .empty .empty .empty (WordTrie4.addWord c rest .empty)
  | a :: rest, .node v c0 c1 c2 c3 =>
    match a with
    | ⟨0, _⟩ => WordTrie4.mkNode v (WordTrie4.addWord c rest c0) c1 c2 c3
    | ⟨1, _⟩ => WordTrie4.mkNode v c0 (WordTrie4.addWord c rest c1) c2 c3
    | ⟨2, _⟩ => WordTrie4.mkNode v c0 c1 (WordTrie4.addWord c rest c2) c3
    | ⟨3, _⟩ => WordTrie4.mkNode v c0 c1 c2 (WordTrie4.addWord c rest c3)

def WordTrie4.addPoly (acc : WordTrie4) : Poly4 → WordTrie4
  | [] => acc
  | (c, u) :: rest => WordTrie4.addPoly (WordTrie4.addWord c u acc) rest

def normPoly4 (P : Poly4) : WordTrie4 := WordTrie4.addPoly .empty P

def evalTrie4 {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4)
    (pref : List (Fin 4)) : WordTrie4 → ℂ
  | .empty => 0
  | .node v c0 c1 c2 c3 =>
    (v : ℂ) * ψ (patchWord4 s p pref) +
    evalTrie4 ψ p s (pref ++ [0]) c0 +
    evalTrie4 ψ p s (pref ++ [1]) c1 +
    evalTrie4 ψ p s (pref ++ [2]) c2 +
    evalTrie4 ψ p s (pref ++ [3]) c3

lemma evalTrie4_mkNode {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4)
    (pref : List (Fin 4)) (v : ℤ) (c0 c1 c2 c3 : WordTrie4) :
    evalTrie4 ψ p s pref (WordTrie4.mkNode v c0 c1 c2 c3) =
      (v : ℂ) * ψ (patchWord4 s p pref) +
      evalTrie4 ψ p s (pref ++ [0]) c0 +
      evalTrie4 ψ p s (pref ++ [1]) c1 +
      evalTrie4 ψ p s (pref ++ [2]) c2 +
      evalTrie4 ψ p s (pref ++ [3]) c3 := by
  cases v with
  | ofNat n =>
    cases n with
    | zero => cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp [WordTrie4.mkNode, evalTrie4]
    | succ _ => rfl
  | negSucc _ => rfl

lemma evalTrie4_addWord {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4)
    (c : ℤ) (u : List (Fin 4)) :
    ∀ (pref : List (Fin 4)) (t : WordTrie4),
      evalTrie4 ψ p s pref (WordTrie4.addWord c u t) =
        (c : ℂ) * ψ (patchWord4 s p (pref ++ u)) + evalTrie4 ψ p s pref t := by
  induction u with
  | nil =>
    intro pref t
    cases t with
    | empty => simp [WordTrie4.addWord, evalTrie4_mkNode, evalTrie4]
    | node v c0 c1 c2 c3 =>
      simp only [WordTrie4.addWord, evalTrie4_mkNode, evalTrie4, List.append_nil, Int.cast_add]; ring
  | cons a rest ih =>
    intro pref t
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    cases t with
    | empty =>
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp [WordTrie4.addWord, evalTrie4_mkNode, evalTrie4, ih, List.append_assoc]
    | node v c0 c1 c2 c3 =>
      rcases ha with rfl | rfl | rfl | rfl <;>
        (simp only [WordTrie4.addWord, evalTrie4_mkNode, evalTrie4, ih, List.append_assoc,
          List.cons_append, List.nil_append]; ring)

lemma evalTrie4_addPoly {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4) (P : Poly4) :
    ∀ acc : WordTrie4,
      evalTrie4 ψ p s [] (WordTrie4.addPoly acc P) =
        evalPoly4 ψ p s P + evalTrie4 ψ p s [] acc := by
  induction P with
  | nil => intro acc; simp [WordTrie4.addPoly, evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨c, u⟩
    intro acc
    simp only [WordTrie4.addPoly, evalPoly4, ih, evalTrie4_addWord, List.nil_append]; ring

lemma evalTrie4_normPoly {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4) (P : Poly4) :
    evalTrie4 ψ p s [] (normPoly4 P) = evalPoly4 ψ p s P := by
  simp [normPoly4, evalTrie4_addPoly, evalTrie4]

def WordTrie4.addShiftScale (c : ℤ) (l r : List (Fin 4)) : Poly4 → WordTrie4 → WordTrie4
  | [], acc => acc
  | (a, u) :: rest, acc =>
    WordTrie4.addShiftScale c l r rest (WordTrie4.addWord (c * a) (l ++ u ++ r) acc)

def WordTrie4.addComb (table : List (ℕ × Poly4)) :
    List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) → WordTrie4 → WordTrie4
  | [], acc => acc
  | (c, idx, l, r) :: rest, acc =>
    match table[idx]? with
    | some (_, P) => WordTrie4.addComb table rest (WordTrie4.addShiftScale c l r P acc)
    | none => WordTrie4.addComb table rest acc

def expandComb4 (table : List (ℕ × Poly4)) :
    List (ℤ × ℕ × List (Fin 4) × List (Fin 4)) → Poly4
  | [] => []
  | (c, idx, l, r) :: rest =>
    match table[idx]? with
    | some (_, P) => shiftScalePoly4 c l r P ++ expandComb4 table rest
    | none => expandComb4 table rest

lemma evalTrie4_addShiftScale {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4)
    (c : ℤ) (l r : List (Fin 4)) (P : Poly4) :
    ∀ acc : WordTrie4,
      evalTrie4 ψ p s [] (WordTrie4.addShiftScale c l r P acc) =
        evalPoly4 ψ p s (shiftScalePoly4 c l r P) + evalTrie4 ψ p s [] acc := by
  induction P with
  | nil => intro acc; simp [WordTrie4.addShiftScale, shiftScalePoly4, evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨a, u⟩; intro acc
    simp only [WordTrie4.addShiftScale, ih, evalTrie4_addWord, List.nil_append]
    change _ = ((c * a : ℤ) : ℂ) * ψ (patchWord4 s p (l ++ u ++ r)) +
      evalPoly4 ψ p s (shiftScalePoly4 c l r tl) + evalTrie4 ψ p s [] acc
    ring

lemma evalTrie4_addComb {L : ℕ} (ψ : QState 4 (Fin L)) (p : ℕ) (s : Fin L → Fin 4)
    (table : List (ℕ × Poly4)) (comb : List (ℤ × ℕ × List (Fin 4) × List (Fin 4))) :
    ∀ acc : WordTrie4,
      evalTrie4 ψ p s [] (WordTrie4.addComb table comb acc) =
        evalPoly4 ψ p s (expandComb4 table comb) + evalTrie4 ψ p s [] acc := by
  induction comb with
  | nil => intro acc; simp [WordTrie4.addComb, expandComb4, evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨c, idx, l, r⟩; intro acc
    simp only [WordTrie4.addComb, expandComb4]
    cases table[idx]? with
    | none => exact ih acc
    | some entry =>
      rcases entry with ⟨_, P⟩
      simp only [ih, evalTrie4_addShiftScale, evalPoly4_append]; ring

def SatisfiesPoly4 {L : ℕ} (ψ : QState 4 (Fin L)) (deg : ℕ) (P : Poly4) : Prop :=
  ∀ (p : ℕ), p + deg ≤ L → ∀ s : Fin L → Fin 4, evalPoly4 ψ p s P = 0

def validComb4 (deg : ℕ) (table : List (ℕ × Poly4))
    (comb : List (ℤ × ℕ × List (Fin 4) × List (Fin 4))) : Bool :=
  comb.all fun (_, idx, l, r) =>
    match table[idx]? with
    | some (d, P) => isHomog4 d P && (l.length + d + r.length == deg)
    | none => false

lemma evalPoly4_expandComb_zero {L : ℕ} (ψ : QState 4 (Fin L)) (deg : ℕ)
    (table : List (ℕ × Poly4))
    (htab : ∀ (idx d : ℕ) (P : Poly4), table[idx]? = some (d, P) → SatisfiesPoly4 ψ d P)
    (comb : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)))
    (hvalid : validComb4 deg table comb = true)
    (p : ℕ) (hp : p + deg ≤ L) (s : Fin L → Fin 4) :
    evalPoly4 ψ p s (expandComb4 table comb) = 0 := by
  induction comb with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, idx, l, r⟩
    simp only [validComb4, List.all_cons, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hhd, htl⟩
    simp only [expandComb4]
    cases hget : table[idx]? with
    | none => simp [hget] at hhd
    | some entry =>
      rcases entry with ⟨d, P⟩
      simp only [hget, Bool.and_eq_true, beq_iff_eq] at hhd
      rcases hhd with ⟨hhom, hlen⟩
      rw [evalPoly4_append, evalPoly4_shiftScale ψ p s d c l r P hhom]
      have hsat := htab idx d P hget (p + l.length) (by omega)
        (patchWord4 s p (l ++ List.replicate d 0 ++ r))
      rw [hsat, mul_zero, zero_add]
      exact ih htl

theorem satisfiesPoly4_of_cert {L : ℕ} (ψ : QState 4 (Fin L)) (deg : ℕ)
    (table : List (ℕ × Poly4))
    (htab : ∀ (idx d : ℕ) (P : Poly4), table[idx]? = some (d, P) → SatisfiesPoly4 ψ d P)
    (comb : List (ℤ × ℕ × List (Fin 4) × List (Fin 4)))
    (P_new : Poly4)
    (hvalid : validComb4 deg table comb = true)
    (hnorm : WordTrie4.addComb table comb .empty = normPoly4 P_new) :
    SatisfiesPoly4 ψ deg P_new := by
  intro p hp s
  rw [← evalTrie4_normPoly, ← hnorm, evalTrie4_addComb, evalTrie4, add_zero]
  exact evalPoly4_expandComb_zero ψ deg table htab comb hvalid p hp s

def listToFin4 (L : ℕ) (w : List (Fin 4)) : Fin L → Fin 4 :=
  fun i => w.getD i.val 0

/-- Base-4 lexicographic rank of a `Fin 4` word under letter weights `ord : Fin 4 → ℕ`. -/
def wordRank4 (ord : Fin 4 → ℕ) : List (Fin 4) → ℕ
  | [] => 0
  | a :: rest => ord a * 4 ^ rest.length + wordRank4 ord rest

lemma wordRank4_append (ord : Fin 4 → ℕ) (u v : List (Fin 4)) :
    wordRank4 ord (u ++ v) = wordRank4 ord u * 4 ^ v.length + wordRank4 ord v := by
  induction u with
  | nil => simp [wordRank4]
  | cons a rest ih =>
    simp only [List.cons_append, wordRank4, List.length_append, ih]
    rw [pow_add]; ring

def isValidRule4 (ord : Fin 4 → ℕ) : Poly4 → Bool
  | [] => false
  | (lc, lm) :: rest =>
    (lc != 0) && rest.all fun (_, u) => (u.length == lm.length) && decide (wordRank4 ord u < wordRank4 ord lm)

def endsWith4 (w lm : List (Fin 4)) : Bool :=
  (lm.length <= w.length) && (w.drop (w.length - lm.length) == lm)

lemma endsWith4_implies_contains {w lm : List (Fin 4)} (h : endsWith4 w lm = true) :
    ∃ p : ℕ, p + lm.length ≤ w.length ∧ (w.drop p).take lm.length = lm := by
  simp only [endsWith4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hlen, hdrop⟩
  refine ⟨w.length - lm.length, by omega, ?_⟩
  rw [hdrop, List.take_of_length_le le_rfl]

def checkPrefixStep4 (lms : List (List (Fin 4))) (Bprev Bcur : List (List (Fin 4))) : Bool :=
  Bprev.all fun w =>
    ([0, 1, 2, 3] : List (Fin 4)).all fun c =>
      let wc := w ++ [c]
      (wc ∈ Bcur) || lms.any (fun lm => endsWith4 wc lm)

lemma prefix_avoid_mem4 {lms : List (List (Fin 4))} {B : ℕ → List (List (Fin 4))} {L : ℕ}
    (hB0 : [] ∈ B 0)
    (hstep : ∀ k < L, checkPrefixStep4 lms (B k) (B (k + 1)) = true)
    (w : List (Fin 4)) (hw : w.length = L)
    (havoid : ∀ lm ∈ lms, ∀ p : ℕ, p + lm.length ≤ L → (w.drop p).take lm.length ≠ lm) :
    w ∈ B L := by
  have hpref : ∀ k ≤ L, w.take k ∈ B k := by
    intro k
    induction k with
    | zero => intro _; simpa using hB0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hchk := hstep k (by omega)
      simp only [checkPrefixStep4, List.all_eq_true] at hchk
      let c : Fin 4 := w[k]'(by omega)
      have hc_mem : c ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
        generalize c = x; fin_cases x <;> simp
      have hres := hchk (w.take k) hprev c hc_mem
      have htake : w.take (k + 1) = w.take k ++ [c] := by
        simp [c]
      rw [htake]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hres
      rcases hres with hmem | ⟨lm, hlm, hend⟩
      · exact hmem
      · exfalso
        obtain ⟨p, hp, hsub⟩ := endsWith4_implies_contains hend
        have hlen_t : (w.take k ++ [c]).length = k + 1 := by rw [← htake, List.length_take]; omega
        rw [← htake] at hsub
        have hsub' : (w.drop p).take lm.length = lm := by
          have h1 : ((w.take (k + 1)).drop p).take lm.length = (w.drop p).take lm.length := by
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
          rwa [h1] at hsub
        exact havoid lm hlm p (by omega) hsub'
  have := hpref L le_rfl
  rwa [List.take_of_length_le (by omega)] at this

/-- **Master Deglex Strong-Induction Frustration Theorem (`d = 4`)**:
    A valid Gröbner basis `rules : List Poly4` satisfied by `ψ : QState 4 (Fin L)` together with
    prefix lists `B 0, …, B L` and `∀ w ∈ B L, ψ (listToFin4 L w) = 0` forces `ψ = 0`! -/
theorem state_eq_zero_of_gb_and_basis4 {L : ℕ} (ord : Fin 4 → ℕ)
    (ψ : QState 4 (Fin L))
    (rules : List Poly4)
    (hrules_valid : ∀ P ∈ rules, isValidRule4 ord P = true)
    (hrules_sat : ∀ P ∈ rules, match P with
      | [] => True
      | (_, lm) :: _ => SatisfiesPoly4 ψ lm.length P)
    (B : ℕ → List (List (Fin 4)))
    (hB0 : [] ∈ B 0)
    (hstep : ∀ k < L, checkPrefixStep4 (rules.filterMap fun P => P.head?.map Prod.snd) (B k) (B (k + 1)) = true)
    (hbasis : ∀ w ∈ B L, ψ (listToFin4 L w) = 0) :
    ψ = 0 := by
  have hmain : ∀ (N : ℕ) (s : Fin L → Fin 4), wordRank4 ord (List.ofFn s) < N → ψ s = 0 := by
    intro N
    induction N with
    | zero => intro _ h; omega
    | succ N ih =>
      intro s hrank
      let w := List.ofFn s
      have hwlen : w.length = L := List.length_ofFn
      by_cases hhit : ∃ P ∈ rules, ∃ (lc : ℤ) (lm : List (Fin 4)) (tail : Poly4),
          P = (lc, lm) :: tail ∧ ∃ p : ℕ, p + lm.length ≤ L ∧ (w.drop p).take lm.length = lm
      · rcases hhit with ⟨P, hP, lc, lm, tail, rfl, p, hp, hsub⟩
        have hval := hrules_valid _ hP
        simp only [isValidRule4, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hval
        rcases hval with ⟨hlc, htail⟩
        have hsat := hrules_sat _ hP p hp s
        simp only [evalPoly4] at hsat
        have hpatch_lm : patchWord4 s p lm = s := by
          funext i; simp only [patchWord4]
          split_ifs with hi
          · have hget := congr_arg (fun l : List (Fin 4) => l[i.val - p]?) hsub
            have hlt1 : i.val - p < ((w.drop p).take lm.length).length := by rw [hsub]; omega
            have hlt2 : i.val - p < lm.length := by omega
            rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
            have h1 : ((w.drop p).take lm.length)[i.val - p]'hlt1 = s i := by
              rw [List.getElem_take, List.getElem_drop]
              simp only [w, List.getElem_ofFn]; congr 1; apply Fin.ext; dsimp; omega
            rw [h1] at hget
            exact (Option.some.inj hget).symm
          · rfl
        have htail_zero : evalPoly4 ψ p s tail = 0 := by
          clear hsat hP
          induction tail with
          | nil => rfl
          | cons hd tl iht =>
            rcases hd with ⟨c, u⟩
            have hu := htail (c, u) List.mem_cons_self
            dsimp only at hu
            rcases hu with ⟨hulen, hurank⟩
            simp only [evalPoly4]
            have hrank_lt : wordRank4 ord (List.ofFn (patchWord4 s p u)) < wordRank4 ord w := by
              let pref := w.take p
              let suff := w.drop (p + lm.length)
              have hw_eq : w = pref ++ lm ++ suff := by
                have h1 : w = w.take p ++ w.drop p := (List.take_append_drop p w).symm
                have h2 : w.drop p = (w.drop p).take lm.length ++ (w.drop p).drop lm.length :=
                  (List.take_append_drop lm.length (w.drop p)).symm
                rw [hsub, List.drop_drop] at h2
                rw [h1, h2, List.append_assoc]
              have hpu_eq : List.ofFn (patchWord4 s p u) = pref ++ u ++ suff := by
                apply List.ext_getElem
                · simp [pref, suff, hwlen, hulen]; omega
                · intro k hk1 hk2
                  simp only [List.getElem_ofFn, patchWord4]
                  by_cases h1 : k < p
                  · have hnot : ¬ (p ≤ k ∧ k < p + u.length) := by omega
                    simp only [hnot, ↓reduceDIte]
                    rw [List.getElem_append_left (by simp [pref, hwlen]; omega),
                      List.getElem_append_left (by simp [pref, hwlen]; omega)]
                    simp [pref, w]
                  · by_cases h2 : k < p + u.length
                    · have hyes : p ≤ k ∧ k < p + u.length := ⟨by omega, h2⟩
                      simp only [hyes, and_self, ↓reduceDIte]
                      rw [List.getElem_append_left (by simp [pref, hwlen, hulen]; omega),
                        List.getElem_append_right (by simp [pref, hwlen]; omega)]
                      congr 1; simp [pref, hwlen]; omega
                    · have hnot : ¬ (p ≤ k ∧ k < p + u.length) := by omega
                      simp only [hnot, ↓reduceDIte]
                      rw [List.getElem_append_right (by simp [pref, hwlen, hulen]; omega)]
                      simp only [pref, suff, w, List.length_append, List.length_take,
                        Nat.min_eq_left (by omega : p ≤ w.length), List.getElem_drop,
                        List.getElem_ofFn]
                      congr 1; apply Fin.ext; dsimp; omega
              rw [hpu_eq, hw_eq, wordRank4_append, wordRank4_append, wordRank4_append, wordRank4_append]
              have hpow : 0 < 4 ^ suff.length := by positivity
              rw [hulen]
              nlinarith
            have hψu : ψ (patchWord4 s p u) = 0 := ih _ (by dsimp [w] at hrank_lt; omega)
            rw [hψu, mul_zero, zero_add]
            exact iht (fun x hx => htail x (List.mem_cons_of_mem _ hx))
        rw [hpatch_lm, htail_zero, add_zero] at hsat
        exact (mul_eq_zero.mp hsat).resolve_left (Int.cast_ne_zero.mpr hlc)
      · have havoid : ∀ lm ∈ (rules.filterMap fun P => P.head?.map Prod.snd),
            ∀ p : ℕ, p + lm.length ≤ L → (w.drop p).take lm.length ≠ lm := by
          intro lm hlm p hp hsub
          rw [List.mem_filterMap] at hlm
          rcases hlm with ⟨P, hP, hhead⟩
          cases P with
          | nil => simp at hhead
          | cons hd tl =>
            rcases hd with ⟨lc, lm'⟩
            simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
            subst hhead
            exact hhit ⟨(lc, lm') :: tl, hP, lc, lm', tl, rfl, p, hp, hsub⟩
        have hmem : w ∈ B L := prefix_avoid_mem4 hB0 hstep w hwlen havoid
        have hfin : listToFin4 L w = s := by
          ext i; simp [listToFin4, w, List.getD_eq_getElem?_getD]
        rw [← hfin]
        exact hbasis w hmem
  ext s
  exact hmain (wordRank4 ord (List.ofFn s) + 1) s (Nat.lt_succ_self _)

end PU2
