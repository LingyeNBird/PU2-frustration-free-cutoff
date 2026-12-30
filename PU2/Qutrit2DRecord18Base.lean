module

public import PU2.Qutrit2DRecord18Windows
public import PU2.Qutrit2DRecord18Witness

@[expose] public section


/-!
# The plaquette and the strip boundary

A column is numbered by three times the upper digit plus the lower digit.
Index 8 is forbidden. We condition a horizontal edge on its two spectator
digits, giving four sets of nine equations on a pair of columns.
-/
namespace PU2.Record18

def colIndex (bot : Bool) (s d : ℕ) : ℕ := if bot then 3*s+d else 3*d+s

def probe (x : ℕ → ℂ) (a b : ℕ) : ℂ :=
  if a < 8 ∧ b < 8 then x (8*a+b) else 0

def readPair (x : ℕ → ℂ) (bot : Bool) (s t : ℕ) : TwoQudit 3 :=
  fun p => probe x (colIndex bot s p.1.val) (colIndex bot t p.2.val)

def term (c : ℤ) (a b : ℕ) : Row :=
  if a < 8 ∧ b < 8 then [(c,8*a+b)] else []

lemma act_term (x : ℕ → ℂ) (c : ℤ) (a b : ℕ) :
    act x (term c a b) = c * probe x a b := by
  unfold term probe
  split <;> simp [act]

def plaq (bot : Bool) (s t : ℕ) (k : Bool) : Row :=
  let e := fun c i j => term c (colIndex bot s i) (colIndex bot t j)
  if k then
    e (-30) 1 0 ++ e 6 1 1 ++ e (-125) 2 0 ++ e (-20) 2 1 ++ e 150 2 2
  else
    e 12 0 0 ++ e 12 0 1 ++ e 12 1 2 ++ e 10 2 0 ++ e (-8) 2 1 ++ e (-25) 2 2

lemma act_plaq (x : ℕ → ℂ) (bot : Bool) (s t : ℕ) (k : Bool)
    (h : readPair x bot s t ∈ opKerQ hH) : act x (plaq bot s t k) = 0 := by
  rw [memH] at h
  cases k
  · simp only [readPair, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl] at h
    norm_num [plaq, act_term]
    linear_combination h.1
  · simp only [readPair, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl] at h
    norm_num [plaq, act_term]
    linear_combination h.2

def baseCode (k j : ℕ) : Code :=
  Code.dot (Code.atom k)
    (plaq (j/9%2 == 1) (j/3%3) (j%3) (j/18 == 1))

lemma base_rep (x : ℕ → ℂ)
    (h : ∀ bot (s t : Fin 3), readPair x bot s.val t.val ∈ opKerQ hH) (k j : ℕ) :
    Code.Rep k x (baseCode k j) 0 := by
  have ht := h (j/9%2 == 1) ⟨j/3%3,by omega⟩ ⟨j%3,by omega⟩
  have he := Code.row_rep k x (plaq (j/9%2 == 1) (j/3%3) (j%3) (j/18 == 1))
  rw [act_plaq _ _ _ _ _ ht] at he
  exact he

/-- A code outside the qutrit column alphabet is not read. -/
def letter (i : ℕ) : Col := ⟨i%8, by omega⟩

def pairVec (φ : Word → ℂ) (u v : Word) (j : ℕ) :=
  φ (u.reverse ++ letter (j/8) :: letter j :: v)

def Strip (φ : Word → ℂ) : Prop :=
  ∀ u v bot (s t : Letter), readPair (pairVec φ u v) bot s.val t.val ∈ opKerQ hH

def singleVec (φ : Word → ℂ) : Slice :=
  fun u v i => φ (u.reverse ++ letter i :: v)

lemma pairAt (φ : Word → ℂ) (u v : Word) {a b : ℕ} (ha : a < 8) (hb : b < 8) :
    pairVec φ u v (8*a+b) = φ (u.reverse ++ ⟨a,ha⟩ :: ⟨b,hb⟩ :: v) := by
  simp only [pairVec,letter,Nat.mul_add_div (by decide : 0 < 8),Nat.div_eq_of_lt hb,
    Nat.add_zero,Nat.mod_eq_of_lt ha,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]

def reverseBase (p : Plan) (j : ℕ) := p.out (8*(j%8)+j/8)

lemma reverseBase_eq (p : Plan) (y : Col) {i : ℕ} (hi : i < 8) :
    reverseBase p (y.val*8+i) = p.out (8*i+y.val) := by
  unfold reverseBase
  rw [Nat.mul_comm y.val, Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt hi,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

lemma firstWindows {φ : Word → ℂ} (hs : Strip φ)
    {k m : ℕ} {p : Plan} (hp : p.Valid k 64 m (baseCode k)) :
    Windows 8 m p.out (reverseBase p) (singleVec φ)
      (fun u v => p.parameters (pairVec φ u v)) := by
  constructor
  · intro u v x i hi
    have he := hp.expand (base_rep _ (hs u v) k) _ (address_lt x hi)
    rw [Nat.mul_comm x.val 8, pairAt _ _ _ x.isLt hi] at he
    rw [Nat.mul_comm x.val 8]
    simpa [singleVec, letter, Nat.mod_eq_of_lt hi] using he
  · intro u v y i hi
    rw [reverseBase_eq p y hi]
    have hj : 8*i+y.val < 64 := by omega
    have he := hp.expand (base_rep _ (hs u v) k) _ hj
    rw [pairAt _ _ _ hi y.isLt] at he
    simpa [singleVec, letter, Nat.mod_eq_of_lt hi] using he
  · intro x i hi
    exact hp.out_bound (address_lt x hi)
  · intro y i hi
    rw [reverseBase_eq p y hi]
    exact hp.out_bound (by omega)

lemma strip_zero {φ : Word → ℂ} (hs : Strip φ)
    {k m : ℕ} {p : Plan} (hp : p.Valid k 64 m (baseCode k))
    (hz : Blocks 8 m p.out (reverseBase p) 16) (w : Word) (hw : w.length = 18) :
    φ w = 0 := by
  have h := firstWindows hs hp
  have h0 := h.propagate (hz _ _ h)
  cases w with
  | nil => contradiction
  | cons c v =>
    have he := h0 [] v (by simpa using hw) c.val c.isLt
    simpa [singleVec, letter, Nat.mod_eq_of_lt c.isLt] using he

lemma valid_full {p : Plan} {k n m : ℕ} {src : ℕ → Code}
    (h : runChecks (p.check k n m src) 0 n = true) : p.Valid k n m src := by
  intro i hi
  exact runChecks_sound h (Nat.zero_le _) (by omega)

lemma valid_chunk {f : ℕ → Bool} {s a b : ℕ}
    (h₁ : runChecks f s a = true) (h₂ : runChecks f (s+a) b = true) :
    runChecks f s (a+b) = true := by
  induction b with
  | zero => exact h₁
  | succ b ih =>
    rw [runChecks, Bool.and_eq_true] at h₂
    rw [Nat.add_succ, runChecks, Bool.and_eq_true, ← Nat.add_assoc]
    exact ⟨h₂.1, ih h₂.2⟩

end PU2.Record18
