module

public import PU2.OneDUndecidableGram

@[expose] public section


/-!
# Dense, row-major integer matrices

The input is a natural dimension and a square table of signed integers.
Each integer is a pair of naturals (positive part, negative part) with
at least one zero. The table has d² rows and d² columns, indexed by
ordered pairs in lexicographic order. Malformed tables have a total
zero-padded interpretation. The reduction always produces valid tables.
-/
namespace PU2.Sim
open Matrix
noncomputable section

abbrev SignedInt := ℕ × ℕ
abbrev Dense := ℕ × List (List SignedInt)

def integer (s : SignedInt) : ℤ := (s.1 : ℤ) - (s.2 : ℤ)

def reduced (a b : ℕ) : SignedInt := (a-b,b-a)

lemma reduced_ok (a b : ℕ) : (reduced a b).1 = 0 ∨ (reduced a b).2 = 0 := by
  simp only [reduced];omega

lemma integer_reduced (a b : ℕ) : integer (reduced a b) = (a : ℤ) - b := by
  unfold integer reduced;dsimp;omega

def pos (r : Row) (p : Index) : ℕ := if p=r.1 then 1 else 0

def neg (r : Row) (p : Index) : ℕ := if some p=r.2 then 1 else 0

def plus (p q : Index) (r : Row) := pos r p * pos r q + neg r p * neg r q
def minus (p q : Index) (r : Row) := pos r p * neg r q + neg r p * pos r q

def entry (l : List Row) (p q : Index) : SignedInt :=
  reduced (l.map (plus p q)).sum (l.map (minus p q)).sum

variable {d : ℕ}

lemma vec_int (r : Row) (p : IndexD d) :
    vec d r p = (pos r (number p) : ℂ) - neg r (number p) := by
  rcases r with ⟨x,_|y⟩ <;> simp [vec,basis,pos,neg]

lemma vec_star (r : Row) (p : IndexD d) : star (vec d r p) = vec d r p := by
  simp [vec_int]

lemma contribution (r : Row) (p q : IndexD d) :
    rankOneOpQ (vec d r) p q =
      (plus (number p) (number q) r : ℂ) - minus (number p) (number q) r := by
  simp only [rankOneOpQ,Matrix.of_apply,vec_star]
  rw [vec_int,vec_int,plus,minus]
  push_cast
  ring

lemma list_total (l : List Row) (f : Row → ℕ) :
    (l.map f).sum = ∑ k : Fin l.length, f (l.get k) := by
  calc
    _ = ((List.ofFn l.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn,List.sum_ofFn];rfl

theorem gram_entry (l : List Row) (p q : IndexD d) :
    gram d l p q = (integer (entry l (number p) (number q)) : ℂ) := by
  simp only [gram,sumRankOneOpQ,Matrix.sum_apply,contribution,entry,
    integer_reduced,list_total,Finset.sum_sub_distrib]
  push_cast
  rfl

theorem gram_integer (d : ℕ) (l : List Row) : ∀ p q, ∃ z : ℤ, gram d l p q = (z : ℂ) :=
  fun p q => ⟨_,gram_entry l p q⟩

namespace Dense

def Valid (x : Dense) : Prop :=
  x.2.length = x.1*x.1 ∧ ∀ row ∈ x.2, row.length = x.1*x.1 ∧
    ∀ s ∈ row, s.1=0 ∨ s.2=0

def offset (p : IndexD d) : ℕ := p.2.val + d*p.1.val

def coords (d i : ℕ) : Index := (i/d,i%d)

lemma offset_lt (p : IndexD d) : offset p < d*d := by
  have he := Nat.mul_le_mul_left d (show p.1.val+1 ≤ d from p.1.isLt)
  rw [Nat.mul_add,Nat.mul_one] at he
  unfold offset
  omega

lemma coords_offset (p : IndexD d) : coords d (offset p) = number p := by
  have hd := Nat.zero_lt_of_lt p.1.isLt
  simp [coords,offset,number,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt p.2.isLt,
    Nat.mod_eq_of_lt p.2.isLt]

/-- Total decoding of a finite integer table. -/
def read (x : Dense) : TwoQuditOp x.1 :=
  Matrix.of fun p q => (integer ((x.2.getD (offset p) []).getD (offset q) (0,0)) : ℂ)

lemma read_integer (x : Dense) : ∀ p q, ∃ z : ℤ, read x p q = (z : ℂ) :=
  fun _ _ => ⟨_,rfl⟩

def build (d : ℕ) (l : List Row) : Dense :=
  (d,(List.range (d*d)).map fun i =>
    (List.range (d*d)).map fun j => entry l (coords d i) (coords d j))

lemma valid_build (d : ℕ) (l : List Row) : Valid (build d l) := by
  refine ⟨by simp [build],?_⟩
  intro row hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  refine ⟨by simp [build],?_⟩
  intro s hs
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
  exact reduced_ok _ _

lemma range_get {α : Type} (n : ℕ) (f : ℕ → α) (z : α) (i : ℕ) (hi : i<n) :
    ((List.range n).map f).getD i z = f i := by simp [List.getD,hi]

theorem read_build (d : ℕ) (l : List Row) : read (build d l) = gram d l := by
  apply Matrix.ext
  intro (p : IndexD d) (q : IndexD d)
  refine Eq.trans ?_ (gram_entry l p q).symm
  change (integer (((build d l).2.getD (offset p) []).getD (offset q) (0,0)) : ℂ) = _
  simp only [build]
  rw [range_get _ _ _ _ (offset_lt p),range_get _ _ _ _ (offset_lt q),
    coords_offset,coords_offset]

end Dense
end
end PU2.Sim
