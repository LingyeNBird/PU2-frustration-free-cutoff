module

public import PU2.QuditBasic

@[expose] public section


/-!
# PU2.QutritCert: Reflective Kernel-Checked Algebraic Certificates for Qutrit (`d = 3`) Bounds

Provides pure-kernel, zero-`native_decide`, zero-axiom verification machinery for exact qutrit
(`d = 3`) frustration-freeness witnesses and frustration proofs:

1. **Fast Kernel Integer Linear Algebra** (`sumFin`, `vecMat`, `matVec`, `matMul`, `dotInt`):
   Avoids `Finset.sum` (`Quot.lift` on `Multiset`) during kernel reduction so `decide` verifies
   exact graded right/left-multiplication matrix identities in milliseconds.
2. **Graded Chain States (`evalGraded`)**:
   - `evalGraded_bond_rel_zero`: verifies all open-chain bonds `(i, i + 1)` from integer matrix
     relations `∑ c_{ab} M_i^{(a)} M_{i+1}^{(b)} = 0`.
   - `evalGraded_wrap_rel_zero`: verifies periodic wrap-around bonds `(L - 1, 0)` from left-right
     associativity `Lm_k^{(b)} M_{k+1}^{(c)} = M_k^{(c)} Lm_{k+1}^{(b)}` and a single vector check
     `∑ c_{ab} Lm_{L-2}^{(b)} M_{L-1}^{(a)} τ = 0`.
3. **Reflective Noncommutative Polynomial Checker** (`evalPoly`, `normPoly`, `evalPoly_of_cert`):
   Verifies homogeneous noncommutative Gröbner-basis derivations and wrap-around dual certificates
   by canonical integer-polynomial normalization (`decide`).
4. **Prefix-List & Deglex Strong-Induction Frustration Engine** (`vanish_of_gb_and_basis`):
   Combines a finite Gröbner basis with a prefix-list step check (`B_0, ..., B_L`) and basis
   vanishing (`∀ w ∈ B_L, ψ w = 0`) to conclude `ψ = 0`.
-/

namespace PU2

/-! ### Part 1: Fast Kernel Integer Linear Algebra -/

/-- Tail-free structural sum over `Fin n` in `ℤ` for fast kernel reduction. -/
def sumFin : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

lemma sumFin_zero : ∀ n : ℕ, sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFin, sumFin_zero n]

lemma sumFin_congr : ∀ {n : ℕ} {f g : Fin n → ℤ}, (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin, h (Fin.last n), sumFin_congr (fun i => h i.castSucc)]

lemma sumFin_add : ∀ (n : ℕ) (f g : Fin n → ℤ),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, g => by
    simp only [sumFin, sumFin_add n]
    ring

lemma sumFin_mul_left : ∀ (n : ℕ) (c : ℤ) (f : Fin n → ℤ),
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, _, _ => by simp [sumFin]
  | n + 1, c, f => by
    simp only [sumFin, sumFin_mul_left n]
    ring

lemma sumFin_mul_right : ∀ (n : ℕ) (f : Fin n → ℤ) (c : ℤ),
    sumFin n (fun i => f i * c) = sumFin n f * c
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, c => by
    simp only [sumFin, sumFin_mul_right n]
    ring

lemma sumFin_comm : ∀ (m n : ℕ) (f : Fin m → Fin n → ℤ),
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => by simp [sumFin, sumFin_zero]
  | m + 1, n, f => by
    simp only [sumFin, sumFin_comm m n, sumFin_add]

/-- Row-vector times matrix product over `ℤ`. -/
def vecMat {m n : ℕ} (v : Fin m → ℤ) (M : Fin m → Fin n → ℤ) : Fin n → ℤ :=
  fun j => sumFin m (fun i => v i * M i j)

/-- Matrix times column-vector product over `ℤ`. -/
def matVec {m n : ℕ} (M : Fin m → Fin n → ℤ) (v : Fin n → ℤ) : Fin m → ℤ :=
  fun i => sumFin n (fun j => M i j * v j)

/-- Matrix multiplication over `ℤ`. -/
def matMul {m n p : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin n → Fin p → ℤ) : Fin m → Fin p → ℤ :=
  fun i j => sumFin n (fun r => A i r * B r j)

/-- Integer dot product over `Fin n`. -/
def dotInt {n : ℕ} (u v : Fin n → ℤ) : ℤ :=
  sumFin n (fun i => u i * v i)

lemma vecMat_assoc {m n p : ℕ} (v : Fin m → ℤ) (A : Fin m → Fin n → ℤ) (B : Fin n → Fin p → ℤ) :
    vecMat (vecMat v A) B = vecMat v (matMul A B) := by
  ext j
  simp only [vecMat, matMul]
  calc sumFin n (fun r => sumFin m (fun i => v i * A i r) * B r j)
      = sumFin n (fun r => sumFin m (fun i => (v i * A i r) * B r j)) :=
          sumFin_congr fun r => (sumFin_mul_right m _ _).symm
    _ = sumFin m (fun i => sumFin n (fun r => (v i * A i r) * B r j)) :=
          sumFin_comm n m _
    _ = sumFin m (fun i => sumFin n (fun r => v i * (A i r * B r j))) :=
          sumFin_congr fun i => sumFin_congr fun r => mul_assoc _ _ _
    _ = sumFin m (fun i => v i * sumFin n (fun r => A i r * B r j)) :=
          sumFin_congr fun i => sumFin_mul_left n _ _

lemma dotInt_vecMat {m n : ℕ} (u : Fin m → ℤ) (A : Fin m → Fin n → ℤ) (v : Fin n → ℤ) :
    dotInt (vecMat u A) v = dotInt u (matVec A v) := by
  simp only [dotInt, vecMat, matVec]
  calc sumFin n (fun j => sumFin m (fun i => u i * A i j) * v j)
      = sumFin n (fun j => sumFin m (fun i => (u i * A i j) * v j)) :=
          sumFin_congr fun j => (sumFin_mul_right m _ _).symm
    _ = sumFin m (fun i => sumFin n (fun j => (u i * A i j) * v j)) :=
          sumFin_comm n m _
    _ = sumFin m (fun i => sumFin n (fun j => u i * (A i j * v j))) :=
          sumFin_congr fun i => sumFin_congr fun j => mul_assoc _ _ _
    _ = sumFin m (fun i => u i * sumFin n (fun j => A i j * v j)) :=
          sumFin_congr fun i => sumFin_mul_left n _ _

lemma matVec_assoc {m n p : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin n → Fin p → ℤ) (v : Fin p → ℤ) :
    matVec A (matVec B v) = matVec (matMul A B) v := by
  ext i
  simp only [matVec, matMul]
  calc sumFin n (fun r => A i r * sumFin p (fun j => B r j * v j))
      = sumFin n (fun r => sumFin p (fun j => A i r * (B r j * v j))) :=
          sumFin_congr fun r => (sumFin_mul_left p _ _).symm
    _ = sumFin p (fun j => sumFin n (fun r => A i r * (B r j * v j))) :=
          sumFin_comm n p _
    _ = sumFin p (fun j => sumFin n (fun r => (A i r * B r j) * v j)) :=
          sumFin_congr fun j => sumFin_congr fun r => (mul_assoc _ _ _).symm
    _ = sumFin p (fun j => sumFin n (fun r => A i r * B r j) * v j) :=
          sumFin_congr fun j => sumFin_mul_right n _ _

/-! ### Part 2: Graded Integer Chain States (Open & Periodic) -/

/-- Prefix vector `e0 * M_0(s_0) * ... * M_{k-1}(s_{k-1})`. -/
def prefVec {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (s : Fin L → Fin 3) :
    ∀ (k : ℕ) (hk : k ≤ L), Fin (dims ⟨k, by omega⟩) → ℤ
  | 0, _ => e0
  | k + 1, hk =>
    vecMat (prefVec dims M e0 s k (by omega)) (M ⟨k, by omega⟩ (s ⟨k, by omega⟩))

/-- Suffix vector `M_{L-r}(s_{L-r}) * ... * M_{L-1}(s_{L-1}) * τ`. -/
def suffVecAux {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (τ : Fin (dims (Fin.last L)) → ℤ) (s : Fin L → Fin 3) :
    ∀ (r : ℕ) (hr : r ≤ L), Fin (dims ⟨L - r, by omega⟩) → ℤ
  | 0, _ => fun i => τ (Fin.cast (by congr 1) i)
  | r + 1, hr =>
    let k : Fin L := ⟨L - (r + 1), by omega⟩
    have hsucc : k.succ = ⟨L - r, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    have hcast : k.castSucc = ⟨L - (r + 1), by omega⟩ := Fin.ext rfl
    fun i =>
      matVec (M k (s k)) (fun j => suffVecAux dims M τ s r (by omega)
        (Fin.cast (by rw [hsucc]) j)) (Fin.cast (by rw [hcast]) i)

/-- Graded chain state amplitude `e0 * M_0(s_0) * ... * M_{L-1}(s_{L-1}) * τ` in `ℤ`. -/
def evalGraded {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (τ : Fin (dims (Fin.last L)) → ℤ) (s : Fin L → Fin 3) : ℤ :=
  dotInt (prefVec dims M e0 s L le_rfl) τ

/-- One materialized matrix-vector step `v * A` returning a `List ℤ` of length `n`. -/
def stepVec {m n : ℕ} (v : List ℤ) (A : Fin m → Fin n → ℤ) : List ℤ :=
  List.ofFn fun j : Fin n => sumFin m fun i => v.getD i.val 0 * A i j

/-- Materialized list-backed prefix vector `e0 * M_0(s_0) * ... * M_{k-1}(s_{k-1})`,
    evaluating in `O(L * D^2)` instead of exponential time during `decide`! -/
def prefList {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (s : Fin L → Fin 3) :
    ∀ (k : ℕ) (_hk : k ≤ L), List ℤ
  | 0, _ => List.ofFn e0
  | k + 1, hk =>
    stepVec (prefList dims M e0 s k (by omega)) (M ⟨k, by omega⟩ (s ⟨k, by omega⟩))

lemma prefList_getD {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (s : Fin L → Fin 3) :
    ∀ (k : ℕ) (hk : k ≤ L) (i : Fin (dims ⟨k, by omega⟩)),
      (prefList dims M e0 s k hk).getD i.val 0 = prefVec dims M e0 s k hk i
  | 0, _, i => by
    simp only [prefList, prefVec]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
    simp only [Option.getD_some, List.getElem_ofFn]
    rfl
  | k + 1, hk, j => by
    simp only [prefList, stepVec, prefVec, vecMat]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt)]
    simp only [Option.getD_some, List.getElem_ofFn, Fin.eta]
    exact sumFin_congr fun i => by rw [prefList_getD dims M e0 s k (by omega) i]

/-- Fast `O(L * D^2)` list-backed evaluator equal to `evalGraded` (for instant `decide` witness checks). -/
def evalGradedFast {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (τ : Fin (dims (Fin.last L)) → ℤ) (s : Fin L → Fin 3) : ℤ :=
  let v := prefList dims M e0 s L le_rfl
  sumFin (dims (Fin.last L)) fun i => v.getD i.val 0 * τ i

lemma evalGradedFast_eq {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (τ : Fin (dims (Fin.last L)) → ℤ) (s : Fin L → Fin 3) :
    evalGradedFast dims M e0 τ s = evalGraded dims M e0 τ s :=
  sumFin_congr fun i => by rw [prefList_getD dims M e0 s L le_rfl i]

lemma prefVec_congr_lt {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (s₁ s₂ : Fin L → Fin 3) :
    ∀ (k : ℕ) (hk : k ≤ L), (∀ i : Fin L, i.val < k → s₁ i = s₂ i) →
      prefVec dims M e0 s₁ k hk = prefVec dims M e0 s₂ k hk
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    simp only [prefVec]
    rw [prefVec_congr_lt dims M e0 s₁ s₂ k (by omega) (fun i hi => h i (by omega))]
    rw [h ⟨k, by omega⟩ (by dsimp; omega)]

lemma suffVecAux_congr_ge {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (τ : Fin (dims (Fin.last L)) → ℤ) (s₁ s₂ : Fin L → Fin 3) :
    ∀ (r : ℕ) (hr : r ≤ L), (∀ i : Fin L, L - r ≤ i.val → s₁ i = s₂ i) →
      suffVecAux dims M τ s₁ r hr = suffVecAux dims M τ s₂ r hr
  | 0, _, _ => rfl
  | r + 1, hr, h => by
    ext i
    simp only [suffVecAux]
    rw [suffVecAux_congr_ge dims M τ s₁ s₂ r (by omega) (fun j hj => h j (by omega))]
    rw [h ⟨L - (r + 1), by omega⟩ (by dsimp; omega)]

/-- Splitting `evalGraded` at any cut `L - r` (`r ≤ L`). -/
lemma evalGraded_split {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (τ : Fin (dims (Fin.last L)) → ℤ) (s : Fin L → Fin 3) :
    ∀ (r : ℕ) (hr : r ≤ L),
      evalGraded dims M e0 τ s =
        dotInt (prefVec dims M e0 s (L - r) (by omega)) (suffVecAux dims M τ s r hr)
  | 0, _ => by
    simp only [evalGraded, suffVecAux, Nat.sub_zero]
    rfl
  | r + 1, hr => by
    rw [evalGraded_split dims M e0 τ s r (by omega)]
    have hstep : L - r = (L - (r + 1)) + 1 := by omega
    have heq_pref : ∀ (a b : ℕ) (ha : a ≤ L) (hb : b ≤ L) (hab : a = b)
        (v : Fin (dims ⟨b, by omega⟩) → ℤ),
        dotInt (prefVec dims M e0 s b hb) v =
          dotInt (prefVec dims M e0 s a ha) (fun i => v (Fin.cast (by subst hab; rfl) i)) := by
      intro a b ha hb hab v; subst hab; rfl
    rw [heq_pref ((L - (r + 1)) + 1) (L - r) (by omega) (by omega) hstep.symm]
    simp only [prefVec, dotInt_vecMat]
    rfl

/-- Factoring `evalGraded` across bond `(i, i + 1)` as a bilinear form in `M i (s i) * M (i+1) (s (i+1))`. -/
lemma evalGraded_factor_bond {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (τ : Fin (dims (Fin.last L)) → ℤ)
    (i : Fin L) (hi : i.val + 1 < L) (t : Fin L → Fin 3) (a b : Fin 3) :
    evalGraded dims M e0 τ (setTwoQ t i ⟨i.val + 1, hi⟩ a b) =
      dotInt (vecMat (prefVec dims M e0 t i.val (by omega))
          (matMul (M i a) (M ⟨i.val + 1, hi⟩ b)))
        (fun j => suffVecAux dims M τ t (L - (i.val + 2)) (by omega)
          (Fin.cast (by congr 1; ext; dsimp; omega) j)) := by
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  let s := setTwoQ t i ⟨i.val + 1, hi⟩ a b
  have hs_split := evalGraded_split dims M e0 τ s (L - (i.val + 2)) (by omega)
  rw [hs_split]
  have hsub : L - (L - (i.val + 2)) = i.val + 2 := by omega
  have hpref_shift : ∀ (m : ℕ) (hm : m ≤ L) (heq : m = i.val + 2)
      (v : Fin (dims ⟨m, by omega⟩) → ℤ),
      dotInt (prefVec dims M e0 s m hm) v =
        dotInt (prefVec dims M e0 s (i.val + 2) (by omega))
          (fun j => v (Fin.cast (by subst heq; rfl) j)) := by
    intro m hm heq v; subst heq; rfl
  rw [hpref_shift (L - (L - (i.val + 2))) (by omega) hsub]
  have hp_eq : prefVec dims M e0 s i.val (by omega) = prefVec dims M e0 t i.val (by omega) := by
    refine prefVec_congr_lt dims M e0 s t i.val (by omega) fun k hk => ?_
    have hk1 : k ≠ i := fun e => by rw [e] at hk; omega
    have hk2 : k ≠ ⟨i.val + 1, hi⟩ := fun e => by rw [e] at hk; dsimp at hk; omega
    simp [s, setTwoQ, hk1, hk2]
  have hsuff_eq : suffVecAux dims M τ s (L - (i.val + 2)) (by omega) =
      suffVecAux dims M τ t (L - (i.val + 2)) (by omega) := by
    refine suffVecAux_congr_ge dims M τ s t (L - (i.val + 2)) (by omega) fun k hk => ?_
    have hk1 : k ≠ i := fun e => by rw [e] at hk; omega
    have hk2 : k ≠ ⟨i.val + 1, hi⟩ := fun e => by rw [e] at hk; dsimp at hk; omega
    simp [s, setTwoQ, hk1, hk2]
  have hsi : s i = a := setTwoQ_first t i ⟨i.val + 1, hi⟩ a b
  have hsi1 : s ⟨i.val + 1, hi⟩ = b := setTwoQ_second t hne a b
  simp only [prefVec, hp_eq, hsuff_eq, Fin.eta, hsi, hsi1, vecMat_assoc]
  rfl

/-- Sum of linear relation coefficients over a list of `(coeff, a, b)` triples. -/
def evalRelList (f : Fin 3 → Fin 3 → ℤ) : List (ℤ × Fin 3 × Fin 3) → ℤ
  | [] => 0
  | (c, a, b) :: rest => c * f a b + evalRelList f rest

lemma dotInt_evalRelList {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    (F : Fin 3 → Fin 3 → Fin m → Fin n → ℤ) (rel : List (ℤ × Fin 3 × Fin 3)) :
    evalRelList (fun a b => dotInt (vecMat u (F a b)) v) rel =
      dotInt (vecMat u (fun r c => evalRelList (fun a b => F a b r c) rel)) v := by
  induction rel with
  | nil =>
    simp only [evalRelList, dotInt, vecMat]
    have h0 : sumFin m (fun i => u i * 0) = 0 := by
      simp_rw [mul_zero]; exact sumFin_zero m
    simp_rw [h0, zero_mul]
    exact (sumFin_zero n).symm
  | cons head tail ih =>
    rcases head with ⟨coeff, a, b⟩
    simp only [evalRelList]
    rw [ih]
    simp only [dotInt, vecMat]
    have h1 : ∀ j : Fin n, sumFin m (fun i => u i * (coeff * F a b i j +
        evalRelList (fun a' b' => F a' b' i j) tail)) =
        coeff * sumFin m (fun i => u i * F a b i j) +
        sumFin m (fun i => u i * evalRelList (fun a' b' => F a' b' i j) tail) := by
      intro j
      calc sumFin m (fun i => u i * (coeff * F a b i j + evalRelList (fun a' b' => F a' b' i j) tail))
          = sumFin m (fun i => coeff * (u i * F a b i j) +
              u i * evalRelList (fun a' b' => F a' b' i j) tail) :=
              sumFin_congr fun i => by ring
        _ = sumFin m (fun i => coeff * (u i * F a b i j)) +
              sumFin m (fun i => u i * evalRelList (fun a' b' => F a' b' i j) tail) :=
              sumFin_add m _ _
        _ = coeff * sumFin m (fun i => u i * F a b i j) +
              sumFin m (fun i => u i * evalRelList (fun a' b' => F a' b' i j) tail) := by
              rw [sumFin_mul_left]
    simp_rw [h1, add_mul, sumFin_add, mul_assoc, sumFin_mul_left]

/-- **Open-chain bond annihilation from integer matrix identity**! -/
theorem evalGraded_bond_rel_zero {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (τ : Fin (dims (Fin.last L)) → ℤ)
    (i : Fin L) (hi : i.val + 1 < L) (rel : List (ℤ × Fin 3 × Fin 3))
    (hmat : ∀ r c, evalRelList (fun a b => matMul (M i a) (M ⟨i.val + 1, hi⟩ b) r c) rel = 0)
    (t : Fin L → Fin 3) :
    evalRelList (fun a b => evalGraded dims M e0 τ (setTwoQ t i ⟨i.val + 1, hi⟩ a b)) rel = 0 := by
  have heq : evalRelList (fun a b => evalGraded dims M e0 τ (setTwoQ t i ⟨i.val + 1, hi⟩ a b)) rel =
      evalRelList (fun a b => dotInt (vecMat (prefVec dims M e0 t i.val (by omega))
        (matMul (M i a) (M ⟨i.val + 1, hi⟩ b)))
        (fun j => suffVecAux dims M τ t (L - (i.val + 2)) (by omega)
          (Fin.cast (by congr 1; ext; dsimp; omega) j))) rel := by
    induction rel with
    | nil => rfl
    | cons hd tl _ =>
      rcases hd with ⟨c, a, b⟩
      simp only [evalRelList, evalGraded_factor_bond]
  rw [heq, dotInt_evalRelList]
  simp only [dotInt, vecMat]
  refine (sumFin_congr fun j => ?_).trans (sumFin_zero _)
  have h0 : sumFin (dims ⟨i.val, by omega⟩) (fun r => prefVec dims M e0 t i.val (by omega) r *
      evalRelList (fun a b => matMul (M i a) (M ⟨i.val + 1, hi⟩ b) r j) rel) = 0 := by
    simp_rw [hmat, mul_zero]
    exact sumFin_zero _
  rw [h0, zero_mul]

/-- Helper: left-right commutation pushes `Lm_0(b)` across `M_1(s_1) ... M_k(s_k)` to `Lm_k(b)`. -/
lemma prefVec_push_left {L : ℕ} (hL : 2 ≤ L) (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (Lm : ∀ k : Fin (L - 1), Fin 3 → Fin (dims ⟨k.val, by omega⟩) →
      Fin (dims ⟨k.val + 1, by omega⟩) → ℤ)
    (e0 : Fin (dims 0) → ℤ)
    (h0 : ∀ b : Fin 3, vecMat e0 (M ⟨0, by omega⟩ b) = vecMat e0 (Lm ⟨0, by omega⟩ b))
    (hcomm : ∀ (k : Fin (L - 2)) (b c : Fin 3),
      matMul (Lm ⟨k.val, by omega⟩ b) (M ⟨k.val + 1, by omega⟩ c) =
      matMul (M ⟨k.val, by omega⟩ c) (Lm ⟨k.val + 1, by omega⟩ b))
    (b : Fin 3) (t : Fin L → Fin 3) :
    ∀ (k : ℕ) (hk : k ≤ L - 2),
      let s := setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (t ⟨L - 1, by omega⟩) b
      let tShift : Fin L → Fin 3 := fun j =>
        if hj : j.val + 1 < L then t ⟨j.val + 1, hj⟩ else 0
      prefVec dims M e0 s (k + 1) (by omega) =
        vecMat (prefVec dims M e0 tShift k (by omega)) (Lm ⟨k, by omega⟩ b)
  | 0, _ => by
    simp only [prefVec]
    have hs0 : setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (t ⟨L - 1, by omega⟩) b ⟨0, by omega⟩ = b :=
      setTwoQ_second t (by intro e; have := congr_arg Fin.val e; dsimp at this; omega) _ _
    rw [hs0]
    exact h0 b
  | k + 1, hk => by
    have ih := prefVec_push_left hL dims M Lm e0 h0 hcomm b t k (by omega)
    dsimp only at ih ⊢
    conv_lhs => unfold prefVec
    rw [ih, vecMat_assoc]
    have hne1 : (⟨k + 1, by omega⟩ : Fin L) ≠ ⟨L - 1, by omega⟩ := by
      intro e; have := congr_arg Fin.val e; dsimp at this; omega
    have hne2 : (⟨k + 1, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ := by
      intro e; have := congr_arg Fin.val e; dsimp at this; omega
    have hsk : setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (t ⟨L - 1, by omega⟩) b ⟨k + 1, by omega⟩ =
        t ⟨k + 1, by omega⟩ := by
      simp [setTwoQ, hne1, hne2]
    rw [hsk, hcomm ⟨k, by omega⟩ b (t ⟨k + 1, by omega⟩), ← vecMat_assoc]
    have hlt : k + 1 < L := by omega
    simp [prefVec, hlt]

/-- Helper casting the domain/codomain of `M ⟨L - 1, _⟩` to match `Lm ⟨L - 2, _⟩` and `Fin.last L`. -/
def lastMatCast {L : ℕ} (hL : 2 ≤ L) (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (a : Fin 3) :
    Fin (dims ⟨L - 2 + 1, by omega⟩) → Fin (dims (Fin.last L)) → ℤ :=
  fun r c =>
    M ⟨L - 1, by omega⟩ a
      (Fin.cast (by congr 1; ext; dsimp; omega) r)
      (Fin.cast (by congr 1; ext; dsimp; omega) c)

/-- **Periodic wrap-around bond `(L - 1, 0)` annihilation from left-right commutation + vector check**! -/
theorem evalGraded_wrap_rel_zero {L : ℕ} (hL : 2 ≤ L) (dims : Fin (L + 1) → ℕ)
    (M : ∀ k : Fin L, Fin 3 → Fin (dims k.castSucc) → Fin (dims k.succ) → ℤ)
    (Lm : ∀ k : Fin (L - 1), Fin 3 → Fin (dims ⟨k.val, by omega⟩) →
      Fin (dims ⟨k.val + 1, by omega⟩) → ℤ)
    (e0 : Fin (dims 0) → ℤ) (τ : Fin (dims (Fin.last L)) → ℤ)
    (h0 : ∀ b : Fin 3, vecMat e0 (M ⟨0, by omega⟩ b) = vecMat e0 (Lm ⟨0, by omega⟩ b))
    (hcomm : ∀ (k : Fin (L - 2)) (b c : Fin 3),
      matMul (Lm ⟨k.val, by omega⟩ b) (M ⟨k.val + 1, by omega⟩ c) =
      matMul (M ⟨k.val, by omega⟩ c) (Lm ⟨k.val + 1, by omega⟩ b))
    (rel : List (ℤ × Fin 3 × Fin 3))
    (hvec : ∀ r : Fin (dims ⟨L - 2, by omega⟩),
      evalRelList (fun a b =>
        matVec (matMul (Lm ⟨L - 2, by omega⟩ b) (lastMatCast hL dims M a)) τ r) rel = 0)
    (t : Fin L → Fin 3) :
    evalRelList (fun a b =>
      evalGraded dims M e0 τ (setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b)) rel = 0 := by
  have hne : (⟨L - 1, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ := by
    intro e; have := congr_arg Fin.val e; dsimp at this; omega
  let tShift : Fin L → Fin 3 := fun j =>
    if hj : j.val + 1 < L then t ⟨j.val + 1, hj⟩ else 0
  have hfactor : ∀ a b : Fin 3,
      evalGraded dims M e0 τ (setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b) =
        dotInt (prefVec dims M e0 tShift (L - 2) (by omega))
          (matVec (matMul (Lm ⟨L - 2, by omega⟩ b) (lastMatCast hL dims M a)) τ) := by
    intro a b
    let s := setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b
    let s' := setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (t ⟨L - 1, by omega⟩) b
    have hLstep : L = (L - 1) + 1 := by omega
    have hstep : evalGraded dims M e0 τ s =
        dotInt (vecMat (prefVec dims M e0 s (L - 2 + 1) (by omega)) (lastMatCast hL dims M a)) τ := by
      have hsL : s ⟨L - 1, by omega⟩ = a := setTwoQ_first t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b
      have hcast_dot : ∀ (m : ℕ) (hm : m ≤ L) (heq : m = L) (v : Fin (dims (Fin.last L)) → ℤ),
          dotInt (prefVec dims M e0 s m hm) (fun j => v (Fin.cast (by subst heq; rfl) j)) =
            dotInt (prefVec dims M e0 s L le_rfl) v := by
        intro m hm heq v; subst heq; rfl
      rw [evalGraded, ← hcast_dot ((L - 1) + 1) (by omega) hLstep.symm τ]
      simp only [prefVec, hsL]
      have hL1 : L - 2 + 1 = L - 1 := by omega
      have h2 : ∀ (m : ℕ) (hm : m ≤ L) (h : m = L - 1),
          dotInt (vecMat (prefVec dims M e0 s (L - 1) (by omega)) (M ⟨L - 1, by omega⟩ a))
            (fun j => τ (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) j)) =
          dotInt (vecMat (prefVec dims M e0 s m hm)
            (fun r c => M ⟨L - 1, by omega⟩ a (Fin.cast (by subst h; rfl) r)
              (Fin.cast (by congr 1; apply Fin.ext; dsimp; omega) c))) τ := by
        intro m hm h; subst h
        have heq_dim : dims (⟨L - 1, by omega⟩ : Fin L).succ = dims (Fin.last L) := by
          congr 1; apply Fin.ext; dsimp; omega
        have hsum_eq : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (u : Fin n₁ → ℤ) (v : Fin n₂ → ℤ),
            (∀ i : Fin n₁, u i = v (Fin.cast hn i)) → sumFin n₁ u = sumFin n₂ v := by
          intro n₁ n₂ hn u v huv; subst hn; exact sumFin_congr huv
        simp only [dotInt, vecMat, Fin.cast_refl]
        refine hsum_eq _ _ heq_dim _ _ fun j => rfl
      exact h2 (L - 2 + 1) (by omega) hL1
    have hpref_same : prefVec dims M e0 s (L - 2 + 1) (by omega) =
        prefVec dims M e0 s' (L - 2 + 1) (by omega) := by
      refine prefVec_congr_lt dims M e0 s s' (L - 2 + 1) (by omega) fun j hj => ?_
      have hjne : j ≠ ⟨L - 1, by omega⟩ := fun e => by rw [e] at hj; dsimp at hj; omega
      simp [s, s', setTwoQ, hjne]
    have hpush := prefVec_push_left hL dims M Lm e0 h0 hcomm b t (L - 2) le_rfl
    dsimp only at hpush
    rw [hstep, hpref_same, hpush, vecMat_assoc, dotInt_vecMat]
  have heq : evalRelList (fun a b =>
      evalGraded dims M e0 τ (setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b)) rel =
      dotInt (prefVec dims M e0 tShift (L - 2) (by omega))
        (fun r => evalRelList (fun a b =>
          matVec (matMul (Lm ⟨L - 2, by omega⟩ b) (lastMatCast hL dims M a)) τ r) rel) := by
    clear hvec
    induction rel with
    | nil =>
      simp only [evalRelList, dotInt]
      simp_rw [mul_zero]
      exact (sumFin_zero _).symm
    | cons hd tl ih =>
      rcases hd with ⟨c, a, b⟩
      simp only [evalRelList]
      rw [hfactor a b, ih]
      simp only [dotInt]
      calc c * sumFin (dims ⟨L - 2, by omega⟩)
              (fun i => prefVec dims M e0 tShift (L - 2) (by omega) i *
                matVec (matMul (Lm ⟨L - 2, by omega⟩ b) (lastMatCast hL dims M a)) τ i) +
            sumFin (dims ⟨L - 2, by omega⟩)
              (fun i => prefVec dims M e0 tShift (L - 2) (by omega) i *
                evalRelList (fun a' b' =>
                  matVec (matMul (Lm ⟨L - 2, by omega⟩ b') (lastMatCast hL dims M a')) τ i) tl)
          = sumFin (dims ⟨L - 2, by omega⟩)
              (fun i => c * (prefVec dims M e0 tShift (L - 2) (by omega) i *
                matVec (matMul (Lm ⟨L - 2, by omega⟩ b) (lastMatCast hL dims M a)) τ i)) +
            sumFin (dims ⟨L - 2, by omega⟩)
              (fun i => prefVec dims M e0 tShift (L - 2) (by omega) i *
                evalRelList (fun a' b' =>
                  matVec (matMul (Lm ⟨L - 2, by omega⟩ b') (lastMatCast hL dims M a')) τ i) tl) := by
              rw [sumFin_mul_left]
        _ = sumFin (dims ⟨L - 2, by omega⟩)
              (fun i => c * (prefVec dims M e0 tShift (L - 2) (by omega) i *
                  matVec (matMul (Lm ⟨L - 2, by omega⟩ b) (lastMatCast hL dims M a)) τ i) +
                prefVec dims M e0 tShift (L - 2) (by omega) i *
                  evalRelList (fun a' b' =>
                    matVec (matMul (Lm ⟨L - 2, by omega⟩ b') (lastMatCast hL dims M a')) τ i) tl) :=
              (sumFin_add _ _ _).symm
        _ = sumFin (dims ⟨L - 2, by omega⟩)
              (fun i => prefVec dims M e0 tShift (L - 2) (by omega) i *
                (c * matVec (matMul (Lm ⟨L - 2, by omega⟩ b) (lastMatCast hL dims M a)) τ i +
                  evalRelList (fun a' b' =>
                    matVec (matMul (Lm ⟨L - 2, by omega⟩ b') (lastMatCast hL dims M a')) τ i) tl)) :=
              sumFin_congr fun i => by ring
  rw [heq]
  simp only [dotInt]
  simp_rw [hvec, mul_zero]
  exact sumFin_zero _

/-! ### Part 3: Reflective Noncommutative Polynomial Ideal Checker -/

/-- A homogeneous noncommutative integer polynomial on 3 generators `Fin 3`. -/
abbrev Poly3 := List (ℤ × List (Fin 3))

/-- Patch a contiguous subword `u` into `s : Fin L → Fin 3` starting at index `p`. -/
def patchWord {L : ℕ} (s : Fin L → Fin 3) (p : ℕ) (u : List (Fin 3)) : Fin L → Fin 3 :=
  fun i => if h : p ≤ i.val ∧ i.val < p + u.length then u[i.val - p]'(by omega) else s i

/-- Evaluate a polynomial `P : Poly3` on a state `ψ : QState 3 (Fin L)` at offset `p` and background `s`. -/
def evalPoly {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3) : Poly3 → ℂ
  | [] => 0
  | (c, u) :: rest => (c : ℂ) * ψ (patchWord s p u) + evalPoly ψ p s rest

lemma evalPoly_append {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3) (P Q : Poly3) :
    evalPoly ψ p s (P ++ Q) = evalPoly ψ p s P + evalPoly ψ p s Q := by
  induction P with
  | nil => simp [evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨c, u⟩
    simp only [List.cons_append, evalPoly, ih, add_assoc]

/-- Shift every word in `P` on the left by `l` and on the right by `r`, scaled by `c`. -/
def shiftScalePoly (c : ℤ) (l r : List (Fin 3)) (P : Poly3) : Poly3 :=
  P.map fun (a, u) => (c * a, l ++ u ++ r)

lemma patchWord_shift {L : ℕ} (s : Fin L → Fin 3) (p : ℕ) (l u r : List (Fin 3)) :
    patchWord (patchWord s p (l ++ List.replicate u.length 0 ++ r)) (p + l.length) u =
      patchWord s p (l ++ u ++ r) := by
  funext i
  simp only [patchWord]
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
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        congr 1; simp
    · have htot0 : ¬ (p ≤ i.val ∧ i.val < p + (l ++ List.replicate u.length 0 ++ r).length) := by
        simp at htot ⊢; omega
      simp only [htot, htot0, ↓reduceDIte]

/-- All terms in `P` have uniform degree `deg`. -/
def isHomog (deg : ℕ) (P : Poly3) : Bool :=
  P.all fun (_, u) => u.length == deg

lemma evalPoly_shiftScale {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3)
    (deg : ℕ) (c : ℤ) (l r : List (Fin 3)) (P : Poly3) (hdeg : isHomog deg P = true) :
    evalPoly ψ p s (shiftScalePoly c l r P) =
      (c : ℂ) * evalPoly ψ (p + l.length) (patchWord s p (l ++ List.replicate deg 0 ++ r)) P := by
  induction P with
  | nil => simp [shiftScalePoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨a, u⟩
    simp only [isHomog, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hdeg
    rcases hdeg with ⟨hu, htl⟩
    change ((c * a : ℤ) : ℂ) * ψ (patchWord s p (l ++ u ++ r)) +
        evalPoly ψ p s (shiftScalePoly c l r tl) = _
    simp only [evalPoly]
    rw [ih htl, ← hu, patchWord_shift, Int.cast_mul]
    ring

/-- 3-way radix trie on `Fin 3` words for `O(N * L)` canonical polynomial normalization!
    Zero-coefficient empty subtrees are trimmed by `mkNode`, so two `Poly3`s define the same
    formal linear combination of words iff their `WordTrie`s are structurally equal. -/
inductive WordTrie
  | empty
  | node (val : ℤ) (c0 c1 c2 : WordTrie)
  deriving DecidableEq

/-- Smart constructor trimming zero-valued empty subtrees to preserve canonical form. -/
def WordTrie.mkNode (val : ℤ) (c0 c1 c2 : WordTrie) : WordTrie :=
  match val, c0, c1, c2 with
  | 0, .empty, .empty, .empty => .empty
  | _, _, _, _ => .node val c0 c1 c2

/-- Add `(c, u)` into a `WordTrie` in `O(u.length)` steps. -/
def WordTrie.addWord (c : ℤ) : List (Fin 3) → WordTrie → WordTrie
  | [], .empty => WordTrie.mkNode c .empty .empty .empty
  | [], .node v c0 c1 c2 => WordTrie.mkNode (v + c) c0 c1 c2
  | a :: rest, .empty =>
    match a with
    | ⟨0, _⟩ => WordTrie.mkNode 0 (WordTrie.addWord c rest .empty) .empty .empty
    | ⟨1, _⟩ => WordTrie.mkNode 0 .empty (WordTrie.addWord c rest .empty) .empty
    | ⟨2, _⟩ => WordTrie.mkNode 0 .empty .empty (WordTrie.addWord c rest .empty)
  | a :: rest, .node v c0 c1 c2 =>
    match a with
    | ⟨0, _⟩ => WordTrie.mkNode v (WordTrie.addWord c rest c0) c1 c2
    | ⟨1, _⟩ => WordTrie.mkNode v c0 (WordTrie.addWord c rest c1) c2
    | ⟨2, _⟩ => WordTrie.mkNode v c0 c1 (WordTrie.addWord c rest c2)

/-- Accumulate a `Poly3` into a `WordTrie` tail-recursively. -/
def WordTrie.addPoly (acc : WordTrie) : Poly3 → WordTrie
  | [] => acc
  | (c, u) :: rest => WordTrie.addPoly (WordTrie.addWord c u acc) rest

/-- Canonical normal form of a `Poly3` as a trimmed 3-way `WordTrie` (`O(N * L)` time!). -/
def normPoly (P : Poly3) : WordTrie :=
  WordTrie.addPoly .empty P

/-- Evaluation of a `WordTrie` at offset `p` with accumulated prefix `pref`. -/
def evalTrie {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3)
    (pref : List (Fin 3)) : WordTrie → ℂ
  | .empty => 0
  | .node v c0 c1 c2 =>
    (v : ℂ) * ψ (patchWord s p pref) +
    evalTrie ψ p s (pref ++ [0]) c0 +
    evalTrie ψ p s (pref ++ [1]) c1 +
    evalTrie ψ p s (pref ++ [2]) c2

lemma evalTrie_mkNode {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3)
    (pref : List (Fin 3)) (v : ℤ) (c0 c1 c2 : WordTrie) :
    evalTrie ψ p s pref (WordTrie.mkNode v c0 c1 c2) =
      (v : ℂ) * ψ (patchWord s p pref) +
      evalTrie ψ p s (pref ++ [0]) c0 +
      evalTrie ψ p s (pref ++ [1]) c1 +
      evalTrie ψ p s (pref ++ [2]) c2 := by
  cases v with
  | ofNat n =>
    cases n with
    | zero =>
      cases c0 <;> cases c1 <;> cases c2 <;> simp [WordTrie.mkNode, evalTrie]
    | succ _ => rfl
  | negSucc _ => rfl

lemma evalTrie_addWord {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3)
    (c : ℤ) (u : List (Fin 3)) :
    ∀ (pref : List (Fin 3)) (t : WordTrie),
      evalTrie ψ p s pref (WordTrie.addWord c u t) =
        (c : ℂ) * ψ (patchWord s p (pref ++ u)) + evalTrie ψ p s pref t := by
  induction u with
  | nil =>
    intro pref t
    cases t with
    | empty => simp [WordTrie.addWord, evalTrie_mkNode, evalTrie]
    | node v c0 c1 c2 =>
      simp only [WordTrie.addWord, evalTrie_mkNode, evalTrie, List.append_nil, Int.cast_add]
      ring
  | cons a rest ih =>
    intro pref t
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    cases t with
    | empty =>
      rcases ha with rfl | rfl | rfl <;>
        simp [WordTrie.addWord, evalTrie_mkNode, evalTrie, ih, List.append_assoc]
    | node v c0 c1 c2 =>
      rcases ha with rfl | rfl | rfl <;>
        (simp only [WordTrie.addWord, evalTrie_mkNode, evalTrie, ih, List.append_assoc,
          List.cons_append, List.nil_append]; ring)

lemma evalTrie_addPoly {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3)
    (P : Poly3) :
    ∀ (acc : WordTrie),
      evalTrie ψ p s [] (WordTrie.addPoly acc P) =
        evalPoly ψ p s P + evalTrie ψ p s [] acc := by
  induction P with
  | nil => intro acc; simp [WordTrie.addPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨c, u⟩
    intro acc
    simp only [WordTrie.addPoly, evalPoly, ih, evalTrie_addWord, List.nil_append]
    ring

lemma evalTrie_normPoly {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3) (P : Poly3) :
    evalTrie ψ p s [] (normPoly P) = evalPoly ψ p s P := by
  simp [normPoly, evalTrie_addPoly, evalTrie]

/-- Tail-recursively add `c * l * P * r` into a `WordTrie` without building intermediate lists. -/
def WordTrie.addShiftScale (c : ℤ) (l r : List (Fin 3)) : Poly3 → WordTrie → WordTrie
  | [], acc => acc
  | (a, u) :: rest, acc =>
    WordTrie.addShiftScale c l r rest (WordTrie.addWord (c * a) (l ++ u ++ r) acc)

/-- Tail-recursively accumulate an open GB combination directly into a `WordTrie`. -/
def WordTrie.addComb (table : List (ℕ × Poly3)) :
    List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) → WordTrie → WordTrie
  | [], acc => acc
  | (c, idx, l, r) :: rest, acc =>
    match table[idx]? with
    | some (_, P) => WordTrie.addComb table rest (WordTrie.addShiftScale c l r P acc)
    | none => WordTrie.addComb table rest acc

/-- Tail-recursively add a single scaled wrap-around relation directly into a `WordTrie`. -/
def WordTrie.addWrapRel (c : ℤ) (u : List (Fin 3)) :
    List (ℤ × Fin 3 × Fin 3) → WordTrie → WordTrie
  | [], acc => acc
  | (rc, a, b) :: rest, acc =>
    WordTrie.addWrapRel c u rest (WordTrie.addWord (c * rc) (b :: u ++ [a]) acc)

/-- Tail-recursively accumulate wrap-around relations directly into a `WordTrie`. -/
def WordTrie.addWrapComb (rels : List (List (ℤ × Fin 3 × Fin 3))) :
    List (ℤ × ℕ × List (Fin 3)) → WordTrie → WordTrie
  | [], acc => acc
  | (c, ridx, u) :: rest, acc =>
    match rels[ridx]? with
    | some rel => WordTrie.addWrapComb rels rest (WordTrie.addWrapRel c u rel acc)
    | none => WordTrie.addWrapComb rels rest acc

/-- Expand a certificate list `(coeff, idx, left, right)` against a table of already-proved polynomials. -/
def expandComb (table : List (ℕ × Poly3)) :
    List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) → Poly3
  | [] => []
  | (c, idx, l, r) :: rest =>
    match table[idx]? with
    | some (_, P) => shiftScalePoly c l r P ++ expandComb table rest
    | none => expandComb table rest

lemma evalTrie_addShiftScale {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3)
    (c : ℤ) (l r : List (Fin 3)) (P : Poly3) :
    ∀ acc : WordTrie,
      evalTrie ψ p s [] (WordTrie.addShiftScale c l r P acc) =
        evalPoly ψ p s (shiftScalePoly c l r P) + evalTrie ψ p s [] acc := by
  induction P with
  | nil => intro acc; simp [WordTrie.addShiftScale, shiftScalePoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨a, u⟩
    intro acc
    simp only [WordTrie.addShiftScale, ih, evalTrie_addWord, List.nil_append]
    change _ = ((c * a : ℤ) : ℂ) * ψ (patchWord s p (l ++ u ++ r)) +
      evalPoly ψ p s (shiftScalePoly c l r tl) + evalTrie ψ p s [] acc
    ring

lemma evalTrie_addComb {L : ℕ} (ψ : QState 3 (Fin L)) (p : ℕ) (s : Fin L → Fin 3)
    (table : List (ℕ × Poly3)) (comb : List (ℤ × ℕ × List (Fin 3) × List (Fin 3))) :
    ∀ acc : WordTrie,
      evalTrie ψ p s [] (WordTrie.addComb table comb acc) =
        evalPoly ψ p s (expandComb table comb) + evalTrie ψ p s [] acc := by
  induction comb with
  | nil => intro acc; simp [WordTrie.addComb, expandComb, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨c, idx, l, r⟩
    intro acc
    simp only [WordTrie.addComb, expandComb]
    cases table[idx]? with
    | none => exact ih acc
    | some entry =>
      rcases entry with ⟨_, P⟩
      simp only [ih, evalTrie_addShiftScale, evalPoly_append]
      ring

/-- Predicate that a state `ψ` satisfies homogeneous polynomial `P` of degree `deg` on every window. -/
def SatisfiesPoly {L : ℕ} (ψ : QState 3 (Fin L)) (deg : ℕ) (P : Poly3) : Prop :=
  ∀ (p : ℕ), p + deg ≤ L → ∀ s : Fin L → Fin 3, evalPoly ψ p s P = 0

/-- Check that every shift `(c, idx, l, r)` in `comb` has valid `idx`, uniform degree, and total degree `deg`. -/
def validComb (deg : ℕ) (table : List (ℕ × Poly3))
    (comb : List (ℤ × ℕ × List (Fin 3) × List (Fin 3))) : Bool :=
  comb.all fun (_, idx, l, r) =>
    match table[idx]? with
    | some (d, P) => isHomog d P && (l.length + d + r.length == deg)
    | none => false

lemma evalPoly_expandComb_zero {L : ℕ} (ψ : QState 3 (Fin L)) (deg : ℕ)
    (table : List (ℕ × Poly3))
    (htab : ∀ (idx d : ℕ) (P : Poly3), table[idx]? = some (d, P) → SatisfiesPoly ψ d P)
    (comb : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)))
    (hvalid : validComb deg table comb = true)
    (p : ℕ) (hp : p + deg ≤ L) (s : Fin L → Fin 3) :
    evalPoly ψ p s (expandComb table comb) = 0 := by
  induction comb with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, idx, l, r⟩
    simp only [validComb, List.all_cons, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hhd, htl⟩
    simp only [expandComb]
    cases hget : table[idx]? with
    | none => simp [hget] at hhd
    | some entry =>
      rcases entry with ⟨d, P⟩
      simp only [hget, Bool.and_eq_true, beq_iff_eq] at hhd
      rcases hhd with ⟨hhom, hlen⟩
      rw [evalPoly_append, evalPoly_shiftScale ψ p s d c l r P hhom]
      have hsat := htab idx d P hget (p + l.length) (by omega)
        (patchWord s p (l ++ List.replicate d 0 ++ r))
      rw [hsat, mul_zero, zero_add]
      exact ih htl

/-- **Reflective GB Derivation Theorem**:
    If `validComb deg table comb = true` and `WordTrie.addComb table comb .empty = normPoly P_new`
    (both checked directly by `decide`), and every entry of `table` vanishes on `ψ`,
    then `P_new` vanishes on `ψ` at every window `p + deg ≤ L`! -/
theorem satisfiesPoly_of_cert {L : ℕ} (ψ : QState 3 (Fin L)) (deg : ℕ)
    (table : List (ℕ × Poly3))
    (htab : ∀ (idx d : ℕ) (P : Poly3), table[idx]? = some (d, P) → SatisfiesPoly ψ d P)
    (comb : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)))
    (P_new : Poly3)
    (hvalid : validComb deg table comb = true)
    (hnorm : WordTrie.addComb table comb .empty = normPoly P_new) :
    SatisfiesPoly ψ deg P_new := by
  intro p hp s
  rw [← evalTrie_normPoly, ← hnorm, evalTrie_addComb, evalTrie, add_zero]
  exact evalPoly_expandComb_zero ψ deg table htab comb hvalid p hp s

/-- Expand wrap-around relations `[(c, r_idx, mid_word)]` into length-`L` `Poly3` terms!
    For a periodic relation `rel` (`List (ℤ × Fin 3 × Fin 3)`) on bond `(L - 1, 0)` and
    middle word `u` (length `L - 2`), the wrap-around term is `∑ (a_c, a, b) ∈ rel, (c * a_c, b :: u ++ [a])`. -/
def expandWrapComb (rels : List (List (ℤ × Fin 3 × Fin 3))) :
    List (ℤ × ℕ × List (Fin 3)) → Poly3
  | [] => []
  | (c, ridx, u) :: rest =>
    match rels[ridx]? with
    | some rel =>
      (rel.map fun (rc, a, b) => (c * rc, b :: u ++ [a])) ++ expandWrapComb rels rest
    | none => expandWrapComb rels rest

lemma evalTrie_addWrapRel {L : ℕ} (ψ : QState 3 (Fin L)) (s : Fin L → Fin 3)
    (c : ℤ) (u : List (Fin 3)) (rel : List (ℤ × Fin 3 × Fin 3)) :
    ∀ acc : WordTrie,
      evalTrie ψ 0 s [] (WordTrie.addWrapRel c u rel acc) =
        evalPoly ψ 0 s (rel.map fun (rc, a, b) => (c * rc, b :: u ++ [a])) + evalTrie ψ 0 s [] acc := by
  induction rel with
  | nil => intro acc; simp [WordTrie.addWrapRel, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨rc, a, b⟩
    intro acc
    simp only [WordTrie.addWrapRel, List.map_cons, evalPoly, ih, evalTrie_addWord, List.nil_append]
    ring

lemma evalTrie_addWrapComb {L : ℕ} (ψ : QState 3 (Fin L)) (s : Fin L → Fin 3)
    (rels : List (List (ℤ × Fin 3 × Fin 3))) (wcomb : List (ℤ × ℕ × List (Fin 3))) :
    ∀ acc : WordTrie,
      evalTrie ψ 0 s [] (WordTrie.addWrapComb rels wcomb acc) =
        evalPoly ψ 0 s (expandWrapComb rels wcomb) + evalTrie ψ 0 s [] acc := by
  induction wcomb with
  | nil => intro acc; simp [WordTrie.addWrapComb, expandWrapComb, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨c, ridx, u⟩
    intro acc
    simp only [WordTrie.addWrapComb, expandWrapComb]
    cases rels[ridx]? with
    | none => exact ih acc
    | some rel =>
      simp only [ih, evalTrie_addWrapRel, evalPoly_append]
      ring

def validWrapComb (L : ℕ) (rels : List (List (ℤ × Fin 3 × Fin 3)))
    (wcomb : List (ℤ × ℕ × List (Fin 3))) : Bool :=
  wcomb.all fun (_, ridx, u) =>
    (ridx < rels.length) && (u.length + 2 == L)

/-- Convert a length-`L` list `w` to `Fin L → Fin 3` (padding with `0` if shorter). -/
def listToFin3 (L : ℕ) (w : List (Fin 3)) : Fin L → Fin 3 :=
  fun i => w.getD i.val 0

lemma patchWord_zero_full {L : ℕ} (s : Fin L → Fin 3) (w : List (Fin 3)) (hw : w.length = L) :
    patchWord s 0 w = listToFin3 L w := by
  funext i
  have hi : i.val < w.length := by omega
  simp [patchWord, listToFin3, hi, List.getD_eq_getElem?_getD]

lemma evalPoly_wrap_rel_zero {L : ℕ} (hL : 2 ≤ L) (ψ : QState 3 (Fin L))
    (rel : List (ℤ × Fin 3 × Fin 3))
    (hwrap : ∀ t : Fin L → Fin 3,
      (rel.map fun (rc, a, b) =>
        (rc : ℂ) * ψ (setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b)).sum = 0)
    (c : ℤ) (u : List (Fin 3)) (hu : u.length + 2 = L) (s : Fin L → Fin 3) :
    evalPoly ψ 0 s (rel.map fun (rc, a, b) => (c * rc, b :: u ++ [a])) = 0 := by
  have hne : (⟨L - 1, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ := by
    intro e; have := congr_arg Fin.val e; dsimp at this; omega
  let t0 : Fin L → Fin 3 := listToFin3 L (0 :: u ++ [0])
  have hpatch : ∀ a b : Fin 3,
      patchWord s 0 (b :: u ++ [a]) = setTwoQ t0 ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b := by
    intro a b
    have hlen : (b :: u ++ [a]).length = L := by simp; omega
    rw [patchWord_zero_full s _ hlen]
    funext i
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [listToFin3, setTwoQ_second _ hne]
    · by_cases hiL : i = ⟨L - 1, by omega⟩
      · subst hiL
        simp only [listToFin3, setTwoQ_first, List.getD_eq_getElem?_getD]
        have hlen1 : (b :: u).length = L - 1 := by simp; omega
        have hget : ((b :: u) ++ [a])[L - 1]'(by simp; omega) = a := by
          rw [List.getElem_append_right (by omega)]
          simp [hlen1]
        rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some, hget]
      · have hgt : 0 < i.val := by
          by_contra h; exact hi0 (Fin.ext (by dsimp; omega))
        have hlt : i.val < L - 1 := by
          have := i.isLt
          by_contra h; exact hiL (Fin.ext (by dsimp; omega))
        simp only [setTwoQ, hiL, hi0, ↓reduceIte, t0, listToFin3, List.getD_eq_getElem?_getD]
        have hb1 : i.val < ((b :: u) ++ [a]).length := by simp; omega
        have hb2 : i.val < ((0 :: u) ++ [0]).length := by simp; omega
        rw [List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem hb2]
        simp only [Option.getD_some]
        have hlt1 : i.val < (b :: u).length := by simp; omega
        have hlt2 : i.val < (0 :: u).length := by simp; omega
        rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.val ≠ 0)
        simp [hm]
  have hsum : ∀ (R : List (ℤ × Fin 3 × Fin 3)),
      evalPoly ψ 0 s (R.map fun (rc, a, b) => (c * rc, b :: u ++ [a])) =
      (c : ℂ) * (R.map fun (rc, a, b) =>
        (rc : ℂ) * ψ (setTwoQ t0 ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b)).sum := by
    intro R
    induction R with
    | nil => simp [evalPoly]
    | cons hd tl ih =>
      rcases hd with ⟨rc, a, b⟩
      simp only [List.map_cons, evalPoly, List.sum_cons, ih, hpatch, Int.cast_mul]
      ring
  rw [hsum rel, hwrap t0, mul_zero]

/-- **Reflective Periodic Dual Certificate Theorem**:
    Combines open GB relations (`table`, `comb`) and periodic wrap-around relations (`rels`, `wcomb`)
    to prove `ψ (listToFin3 L w) = 0` from a single `decide` check on `normPoly`! -/
theorem vanish_word_of_wrap_cert {L : ℕ} (hL : 2 ≤ L) (ψ : QState 3 (Fin L))
    (table : List (ℕ × Poly3))
    (htab : ∀ (idx d : ℕ) (P : Poly3), table[idx]? = some (d, P) → SatisfiesPoly ψ d P)
    (rels : List (List (ℤ × Fin 3 × Fin 3)))
    (hrels : ∀ (ridx : ℕ) (rel : List (ℤ × Fin 3 × Fin 3)), rels[ridx]? = some rel →
      ∀ t : Fin L → Fin 3,
        (rel.map fun (rc, a, b) =>
          (rc : ℂ) * ψ (setTwoQ t ⟨L - 1, by omega⟩ ⟨0, by omega⟩ a b)).sum = 0)
    (comb : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)))
    (wcomb : List (ℤ × ℕ × List (Fin 3)))
    (scale : ℤ) (w : List (Fin 3))
    (hscale : scale ≠ 0) (hwlen : w.length = L)
    (hvalid_open : validComb L table comb = true)
    (hvalid_wrap : validWrapComb L rels wcomb = true)
    (hnorm : WordTrie.addWrapComb rels wcomb (WordTrie.addComb table comb .empty) = normPoly [(scale, w)]) :
    ψ (listToFin3 L w) = 0 := by
  let s0 : Fin L → Fin 3 := fun _ => 0
  have hopen : evalPoly ψ 0 s0 (expandComb table comb) = 0 :=
    evalPoly_expandComb_zero ψ L table htab comb hvalid_open 0 (by omega) s0
  have hwrap : evalPoly ψ 0 s0 (expandWrapComb rels wcomb) = 0 := by
    clear hnorm hopen
    induction wcomb with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, ridx, u⟩
      simp only [validWrapComb, List.all_cons, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hvalid_wrap
      rcases hvalid_wrap with ⟨⟨hridx, hu⟩, htl⟩
      simp only [expandWrapComb]
      have hsome : rels[ridx]? = some (rels[ridx]'hridx) := List.getElem?_eq_getElem hridx
      rw [hsome, evalPoly_append,
        evalPoly_wrap_rel_zero hL ψ _ (hrels ridx _ hsome) c u hu s0, zero_add]
      exact ih htl
  have htot : evalTrie ψ 0 s0 [] (WordTrie.addWrapComb rels wcomb (WordTrie.addComb table comb .empty)) = 0 := by
    rw [evalTrie_addWrapComb, evalTrie_addComb, evalTrie, hopen, hwrap, add_zero, add_zero]
  rw [hnorm, evalTrie_normPoly] at htot
  simp only [evalPoly, add_zero, patchWord_zero_full s0 w hwlen] at htot
  have hsc : (scale : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hscale
  exact (mul_eq_zero.mp htot).resolve_left hsc

/-! ### Part 4: Deglex Strong-Induction & Prefix-List Frustration Engine -/

/-- Base-3 `deglex` rank of a word `w : List (Fin 3)` under letter weight `ord : Fin 3 → ℕ`
    (assuming `ord c < 3`). Strictly respects lexicographic order for equal-length words! -/
def wordRank (ord : Fin 3 → ℕ) : List (Fin 3) → ℕ
  | [] => 0
  | c :: cs => ord c * 3 ^ cs.length + wordRank ord cs

lemma wordRank_lt_pow (ord : Fin 3 → ℕ) (hord : ∀ c, ord c < 3) :
    ∀ w : List (Fin 3), wordRank ord w < 3 ^ w.length
  | [] => by simp [wordRank]
  | c :: cs => by
    simp only [wordRank, List.length_cons, pow_succ']
    have h1 := hord c
    have h2 := wordRank_lt_pow ord hord cs
    nlinarith

lemma wordRank_append (ord : Fin 3 → ℕ) (u v : List (Fin 3)) :
    wordRank ord (u ++ v) = wordRank ord u * 3 ^ v.length + wordRank ord v := by
  induction u with
  | nil => simp [wordRank]
  | cons c cs ih =>
    simp only [List.cons_append, wordRank, List.length_append, ih, pow_add]
    ring

/-- Check that `P = (lc, lm) :: tail` is a valid deglex-monic reduction rule (`lc ≠ 0`,
    uniform length `lm.length`, and every tail term has strictly smaller `wordRank ord`). -/
def isValidRule (ord : Fin 3 → ℕ) (P : Poly3) : Bool :=
  match P with
  | [] => false
  | (lc, lm) :: tail =>
    (lc != 0) && tail.all fun (_, u) => (u.length == lm.length) && (wordRank ord u < wordRank ord lm)

/-- Does `w` have `lm` as a suffix? -/
def endsWith3 (w lm : List (Fin 3)) : Bool :=
  lm.length ≤ w.length && (w.drop (w.length - lm.length) == lm)

/-- Does `w` contain any LM from `lms` as a contiguous subword? -/
def containsSubword (w lm : List (Fin 3)) : Bool :=
  (List.range (w.length + 1)).any fun p =>
    (p + lm.length ≤ w.length) && ((w.drop p).take lm.length == lm)

/-- Prefix-list step check: every 1-letter extension of `w ∈ B_k` either lands in `B_{k+1}`
    or ends with one of the forbidden LMs! -/
def checkPrefixStep (lms : List (List (Fin 3))) (Bk Bk1 : List (List (Fin 3))) : Bool :=
  Bk.all fun w =>
    ([0, 1, 2] : List (Fin 3)).all fun c =>
      let nw := w ++ [c]
      (nw ∈ Bk1) || lms.any (fun lm => endsWith3 nw lm)

lemma endsWith3_implies_contains {w lm : List (Fin 3)} (h : endsWith3 w lm = true) :
    ∃ p : ℕ, p + lm.length ≤ w.length ∧ (w.drop p).take lm.length = lm := by
  simp only [endsWith3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨w.length - lm.length, by omega, ?_⟩
  rw [h.2, List.take_of_length_le le_rfl]

lemma prefix_avoid_mem {lms : List (List (Fin 3))} {B : ℕ → List (List (Fin 3))}
    (hB0 : [] ∈ B 0)
    (hstep : ∀ k < L, checkPrefixStep lms (B k) (B (k + 1)) = true)
    (w : List (Fin 3)) (hw : w.length = L)
    (havoid : ∀ lm ∈ lms, ∀ p : ℕ, p + lm.length ≤ L → (w.drop p).take lm.length ≠ lm) :
    w ∈ B L := by
  have hpref : ∀ k ≤ L, w.take k ∈ B k := by
    intro k
    induction k with
    | zero => intro _; simpa using hB0
    | succ k ih =>
      intro hk
      have hprev : w.take k ∈ B k := ih (by omega)
      have hs := hstep k (by omega)
      simp only [checkPrefixStep, List.all_eq_true] at hs
      have hw' := hs (w.take k) hprev
      let c : Fin 3 := w[k]'(by omega)
      have hc_mem : c ∈ ([0, 1, 2] : List (Fin 3)) :=
        (by decide : ∀ x : Fin 3, x ∈ ([0, 1, 2] : List (Fin 3))) c
      have hres := hw' c hc_mem
      have htake : w.take (k + 1) = w.take k ++ [c] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        simp [c]
      rw [htake]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hres
      rcases hres with hmem | ⟨lm, hlm, hend⟩
      · exact hmem
      · exfalso
        obtain ⟨p, hp, hsub⟩ := endsWith3_implies_contains hend
        have hlen_t : (w.take k ++ [c]).length = k + 1 := by
          rw [← htake, List.length_take]; omega
        rw [← htake] at hsub
        have hsub' : (w.drop p).take lm.length = lm := by
          have h1 : ((w.take (k + 1)).drop p).take lm.length = (w.drop p).take lm.length := by
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
          rwa [h1] at hsub
        exact havoid lm hlm p (by omega) hsub'
  have := hpref L le_rfl
  rwa [List.take_of_length_le (by omega)] at this

/-- **Master Deglex Strong-Induction Frustration Theorem**:
    Given:
    1. A list `rules : List Poly3` of valid `deglex`-reducing relations satisfied by `ψ : QState 3 (Fin L)`
    2. Prefix lists `B 0, ..., B L` with `[] ∈ B 0` and each step verified by `checkPrefixStep`
    3. Every normal basis word `w ∈ B L` satisfies `ψ (listToFin3 L w) = 0`
    Then `ψ = 0`!! -/
theorem state_eq_zero_of_gb_and_basis {L : ℕ} (ord : Fin 3 → ℕ)
    (ψ : QState 3 (Fin L))
    (rules : List Poly3)
    (hrules_valid : ∀ P ∈ rules, isValidRule ord P = true)
    (hrules_sat : ∀ P ∈ rules, match P with
      | [] => True
      | (_, lm) :: _ => SatisfiesPoly ψ lm.length P)
    (B : ℕ → List (List (Fin 3)))
    (hB0 : [] ∈ B 0)
    (hstep : ∀ k < L, checkPrefixStep (rules.filterMap fun P => P.head?.map Prod.snd) (B k) (B (k + 1)) = true)
    (hbasis : ∀ w ∈ B L, ψ (listToFin3 L w) = 0) :
    ψ = 0 := by
  -- Strong induction on `wordRank ord (List.ofFn s)`!
  have hmain : ∀ (N : ℕ) (s : Fin L → Fin 3), wordRank ord (List.ofFn s) < N → ψ s = 0 := by
    intro N
    induction N with
    | zero => intro _ h; omega
    | succ N ih =>
      intro s hrank
      let w := List.ofFn s
      have hwlen : w.length = L := List.length_ofFn
      -- Either `w` contains some rule's LM, or `w` avoids all LMs (hence `w ∈ B L`)!
      by_cases hhit : ∃ P ∈ rules, ∃ (lc : ℤ) (lm : List (Fin 3)) (tail : Poly3),
          P = (lc, lm) :: tail ∧ ∃ p : ℕ, p + lm.length ≤ L ∧ (w.drop p).take lm.length = lm
      · rcases hhit with ⟨P, hP, lc, lm, tail, rfl, p, hp, hsub⟩
        have hval := hrules_valid _ hP
        simp only [isValidRule, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hval
        rcases hval with ⟨hlc, htail⟩
        have hsat := hrules_sat _ hP p hp s
        simp only [evalPoly] at hsat
        -- Note `patchWord s p lm = s` because `(List.ofFn s).drop p |>.take lm.length = lm`!
        have hpatch_lm : patchWord s p lm = s := by
          funext i
          simp only [patchWord]
          split_ifs with hi
          · have hget := congr_arg (fun l : List (Fin 3) => l[i.val - p]?) hsub
            have hlt1 : i.val - p < ((w.drop p).take lm.length).length := by
              rw [hsub]; omega
            have hlt2 : i.val - p < lm.length := by omega
            rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
            have h1 : ((w.drop p).take lm.length)[i.val - p]'hlt1 = s i := by
              rw [List.getElem_take, List.getElem_drop]
              simp only [w, List.getElem_ofFn]
              congr 1; apply Fin.ext; dsimp; omega
            rw [h1] at hget
            exact (Option.some.inj hget).symm
          · rfl
        -- Every tail term `(c, u)` has `wordRank ord (List.ofFn (patchWord s p u)) < wordRank ord w`!
        have htail_zero : evalPoly ψ p s tail = 0 := by
          clear hsat hP
          induction tail with
          | nil => rfl
          | cons hd tl iht =>
            rcases hd with ⟨c, u⟩
            have hu := htail (c, u) List.mem_cons_self
            dsimp only at hu
            rcases hu with ⟨hulen, hurank⟩
            simp only [evalPoly]
            have hrank_lt : wordRank ord (List.ofFn (patchWord s p u)) < wordRank ord w := by
              let pref := w.take p
              let suff := w.drop (p + lm.length)
              have hw_eq : w = pref ++ lm ++ suff := by
                have h1 : w = w.take p ++ w.drop p := (List.take_append_drop p w).symm
                have h2 : w.drop p = (w.drop p).take lm.length ++ (w.drop p).drop lm.length :=
                  (List.take_append_drop lm.length (w.drop p)).symm
                rw [hsub, List.drop_drop] at h2
                rw [h1, h2, List.append_assoc]
              have hpu_eq : List.ofFn (patchWord s p u) = pref ++ u ++ suff := by
                apply List.ext_getElem
                · simp [pref, suff, hwlen, hulen]; omega
                · intro k hk1 hk2
                  simp only [List.getElem_ofFn, patchWord]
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
              rw [hpu_eq, hw_eq, wordRank_append, wordRank_append, wordRank_append, wordRank_append]
              have hpow : 0 < 3 ^ suff.length := by positivity
              rw [hulen]
              nlinarith
            have hψu : ψ (patchWord s p u) = 0 := ih _ (by dsimp [w] at hrank_lt; omega)
            rw [hψu, mul_zero, zero_add]
            exact iht (fun x hx => htail x (List.mem_cons_of_mem _ hx))
        rw [hpatch_lm, htail_zero, add_zero] at hsat
        exact (mul_eq_zero.mp hsat).resolve_left (Int.cast_ne_zero.mpr hlc)
      · -- `w` avoids all LMs -> `w ∈ B L` -> `ψ s = 0`!
        have havoid : ∀ lm ∈ (rules.filterMap fun P => P.head?.map Prod.snd),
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
        have hmem : w ∈ B L := prefix_avoid_mem hB0 hstep w hwlen havoid
        have hfin : listToFin3 L w = s := by
          ext i; simp [listToFin3, w, List.getD_eq_getElem?_getD]
        rw [← hfin]
        exact hbasis w hmem
  ext s
  exact hmain (wordRank ord (List.ofFn s) + 1) s (Nat.lt_succ_self _)

end PU2
