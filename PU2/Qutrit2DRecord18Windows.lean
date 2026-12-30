module

public import PU2.Qutrit2DRecord18Elim

@[expose] public section


/-!
# Two-window intersection

We keep all exterior contexts, with the left context in reverse order.
Each window has two descriptions obtained by adjoining a letter to a
smaller window. Their equality produces the next system of equations.
The argument only needs parametrizations, never a choice of bases.
-/

namespace PU2.Record18

abbrev Col := Fin 8
abbrev Word := List Col
abbrev Slice := Word → Word → ℕ → ℂ
abbrev Table := ℕ → Row

/-- Overlapping windows, including their coefficient bounds. -/
structure Windows (a b : ℕ) (l r : Table) (f g : Slice) : Prop where
  left : ∀ u v (x : Col) i, i < a → act (g u v) (l (x.val*a+i)) = f (x :: u) v i
  right : ∀ u v (x : Col) i, i < a → act (g u v) (r (x.val*a+i)) = f u (x :: v) i
  boundL : ∀ (x : Col) i, i < a → ActBound b (l (x.val*a+i))
  boundR : ∀ (x : Col) i, i < a → ActBound b (r (x.val*a+i))

def Vanish (g : Slice) (b t : ℕ) : Prop :=
  ∀ u v, u.length + v.length = t → ∀ i, i < b → g u v i = 0

def Blocks (a b : ℕ) (l r : Table) (t : ℕ) : Prop :=
  ∀ f g, Windows a b l r f g → Vanish g b t

lemma end_blocks (a t : ℕ) (l r : Table) : Blocks a 0 l r t := by
  intro f g h u v he i hi
  exact False.elim (Nat.not_lt_zero _ hi)

lemma Windows.propagate {a b : ℕ} {l r : Table} {f g : Slice}
    (h : Windows a b l r f g) {t : ℕ} (hz : Vanish g b t) : Vanish f a (t+1) := by
  intro u v ht i hi
  cases u with
  | cons x u =>
    rw [← h.left u v x i hi]
    apply act_vanish
    intro e he
    exact hz u v (by simp only [List.length_cons] at ht; omega) _ (h.boundL x i hi e he)
  | nil =>
    cases v with
    | nil => simp at ht
    | cons y v =>
      rw [← h.right [] v y i hi]
      apply act_vanish
      intro e he
      exact hz [] v (by simpa using ht) _ (h.boundR y i hi e he)

/-- Index the unknowns by the added letter, then the smaller window index. -/
def joinVec (b : ℕ) (g : Slice) (u v : Word) (j : ℕ) : ℂ :=
  if j < 8*b then g u (⟨(j/b)%8,by omega⟩ :: v) (j%b)
  else g (⟨((j-8*b)/b)%8,by omega⟩ :: u) v ((j-8*b)%b)

lemma join_first {b i : ℕ} (hi : i < b) (g : Slice) (u v : Word) (y : Col) :
    joinVec b g u v (y.val*b+i) = g u (y::v) i := by
  have hb : 0 < b := by omega
  have he : y.val*b+i < 8*b := by
    have := Nat.mul_le_mul_right b y.isLt
    rw [Nat.succ_mul] at this
    omega
  unfold joinVec
  rw [ite_eq_left he]
  simp only [Nat.mul_comm y.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt hi, Nat.add_zero,
    Nat.mod_eq_of_lt y.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

lemma join_second {b i : ℕ} (hi : i < b) (g : Slice) (u v : Word) (x : Col) :
    joinVec b g u v ((8+x.val)*b+i) = g (x::u) v i := by
  have hb : 0 < b := by omega
  unfold joinVec
  rw [Nat.add_mul, add_assoc, ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left, Nat.mul_comm x.val b,
    Nat.mul_add_div hb, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mod_eq_of_lt x.isLt,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

def overlapAt (k a b : ℕ) (l r : Table) (x i y : ℕ) : Code :=
  (Code.dot (Code.atom k) (move (y*b) (l (x*a+i)))).plus
    ((Code.dot (Code.atom k) (move ((8+x)*b) (r (y*a+i)))).times (-1))

def overlap (k a b : ℕ) (l r : Table) (j : ℕ) : Code :=
  if a = 0 then Code.nil
  else overlapAt k a b l r ((j/8/a)%8) (j/8%a) (j%8)

lemma Windows.rep {a b : ℕ} {l r : Table} {f g : Slice} (h : Windows a b l r f g)
    (k : ℕ) (u v : Word) (j : ℕ) :
    Code.Rep k (joinVec b g u v) (overlap k a b l r j) 0 := by
  unfold overlap
  split
  · exact Code.nil_rep _ _
  next ha =>
    let x : Col := ⟨(j/8/a)%8, by omega⟩
    let y : Col := ⟨j%8, by omega⟩
    let i := j/8%a
    have hi : i < a := Nat.mod_lt _ (by omega)
    let z := joinVec b g u v
    let L := move (y.val*b) (l (x.val*a+i))
    let R := move ((8+x.val)*b) (r (y.val*a+i))
    have eL : act z L = f (x::u) (y::v) i := by
      rw [← h.left u (y::v) x i hi]
      unfold L
      rw [act_move]
      apply act_congr
      exact fun t ht => join_first (h.boundL x i hi t ht) g u v y
    have eR : act z R = f (x::u) (y::v) i := by
      rw [← h.right (x::u) v y i hi]
      unfold R
      rw [act_move]
      apply act_congr
      exact fun t ht => join_second (h.boundR y i hi t ht) g u v x
    have hr := (Code.row_rep k z L).plus ((Code.row_rep k z R).times (-1))
    rw [eL, eR, Int.cast_neg, Int.cast_one, neg_one_mul, add_neg_cancel] at hr
    exact hr

/-- The two blocks of coefficient rows output by the solver. -/
def nextL (b : ℕ) (p : Plan) (j : ℕ) := p.out (8*b+j)
def nextR (p : Plan) (j : ℕ) := p.out j

lemma address_lt (x : Col) {b i : ℕ} (hi : i < b) : x.val*b+i < 8*b := by
  have h := Nat.mul_le_mul_right b x.isLt
  rw [Nat.succ_mul] at h
  omega

lemma step_blocks {a b m k t : ℕ} {l r : Table} {p : Plan}
    (hp : p.Valid k (16*b) m (overlap k a b l r))
    (hz : Blocks b m (nextL b p) (nextR p) t) :
    Blocks a b l r (t+1) := by
  intro f g h
  let w : Slice := fun u v => p.parameters (joinVec b g u v)
  have hw : Windows b m (nextL b p) (nextR p) g w := by
    constructor
    · intro u v x i hi
      have hr : 8*b+(x.val*b+i) < 16*b := by have := address_lt x hi; omega
      have he := hp.expand (h.rep k u v) _ hr
      refine he.trans ?_
      rw [← add_assoc, ← Nat.add_mul]
      exact join_second hi g u v x
    · intro u v y i hi
      exact (hp.expand (h.rep k u v) _ (by have := address_lt y hi; omega :
          y.val*b+i < 16*b)).trans (join_first hi g u v y)
    · intro x i hi
      exact hp.out_bound (i := 8*b+(x.val*b+i)) (by have := address_lt x hi; omega)
    · intro y i hi
      exact hp.out_bound (i := y.val*b+i) (by have := address_lt y hi; omega)
  exact hw.propagate (hz g w hw)

/-! ## Compact encoding of sparse tables

Packing is purely a way of writing inputs. No correctness property of this
encoding is needed to use the checker. Each sparse term occupies 128 bits.
-/

def signed (n : ℕ) : ℤ := if n%2 = 0 then (n/2 : ℕ) else -((n/2 : ℕ) : ℤ)

def unpack : ℕ → ℕ → Row
  | 0, _ => []
  | n+1, x => (signed ((x%2^128)/4096),x%4096) :: unpack n (x/2^128)

def unrow (x : ℕ) := unpack (x%4096) (x/4096)

inductive Bin where
  | leaf : ℕ → Bin
  | fork : Bin → Bin → Bin

def Bin.atN : Bin → ℕ → ℕ
  | .leaf v, _ => v
  | .fork l r, i => if i%2 = 0 then l.atN (i/2) else r.atN (i/2)

def fieldN (n a w : ℕ) : ℕ := (n >>> a) % 2^w

def unpivot (x : ℕ) : Pivot :=
  ⟨fieldN x 0 12, signed (fieldN x 12 116),
    unpack (fieldN x 128 12) (x >>> 512), fieldN x 140 16,
    signed (fieldN x 156 116), signed (fieldN x 272 116),
    unpack (fieldN x 388 12) (x >>> (512 + 128 * (fieldN x 128 12)))⟩

def assemble (piv out pick : Bin) : Plan :=
  ⟨fun i => unpivot (piv.atN i), fun i => unrow (out.atN i), pick.atN⟩

end PU2.Record18
