module

public import PU2.SignedMatchingLiftCyclic

@[expose] public section


/-!
# Two-site selector blocks

The two internal positions carry the same symbol and selector bit.
A bit can be changed by moving the neighboring head away from the join.
Only a facing pair of heads applies a parent equation.
-/
namespace PU2.MatchLift

open Classical

noncomputable section

inductive Cell (X : Type) where
  | P
  | Q
  | L (x : X) (a : Bool)
  | R (x : X) (a : Bool)

open Cell

variable {X : Type}

instance : Nonempty (Cell X) := ⟨P⟩

def splitCell (X : Type) : Cell X ≃ Bool × Option (X × Bool) where
  toFun
    | P => (false,none)
    | Q => (true,none)
    | L x a => (false,some (x,a))
    | R x a => (true,some (x,a))
  invFun
    | (false,none) => P
    | (true,none) => Q
    | (false,some (x,a)) => L x a
    | (true,some (x,a)) => R x a
  left_inv u := by cases u <;> rfl
  right_inv := by rintro ⟨(_|_),(_|⟨x,a⟩)⟩ <;> rfl

instance [Fintype X] : Fintype (Cell X) := Fintype.ofEquiv _ (splitCell X).symm

lemma card_cell [Fintype X] : Fintype.card (Cell X) = 4 * Fintype.card X + 2 := by
  rw [Fintype.card_congr (splitCell X)]
  simp
  ring

def payload : Cell X → Option X
  | P | Q => none
  | L x _ | R x _ => some x

def enter : Cell X → ℕ
  | P | L _ _ => 0
  | Q => 1
  | R _ _ => 2

def exit : Cell X → ℕ
  | Q | R _ _ => 0
  | L _ _ => 1
  | P => 2

def word (x : X) (a : Bool) := [L x a,Q]

def encode (u : List X) := u.flatMap (fun x => word x false)

@[simp] lemma encode_nil : encode ([] : List X) = [] := rfl
@[simp] lemma encode_cons (x : X) (u : List X) :
    encode (x::u) = L x false :: Q :: encode u := rfl
@[simp] lemma encode_append (u v : List X) : encode (u++v) = encode u ++ encode v :=
  List.flatMap_append

@[simp] lemma encode_length (u : List X) : (encode u).length = 2*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [encode_cons,List.length_cons,ih]
    omega

@[simp] lemma encode_payload (u : List X) : (encode u).filterMap payload = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [List.filterMap_cons,payload,ih]

namespace Selectors

variable {K : Law X} (S : Selectors K)

def bad : Pair (Cell X) → Prop
  | (R x _,L y _) => K.Van (x,y)
  | (a,b) => exit a ≠ enter b

def partner : Pair (Cell X) → Pair (Cell X)
  | (L x a,Q) => (P,R x a)
  | (P,R x a) => (L x a,Q)
  | (R x a,P) => (R x (!a),P)
  | (Q,L x a) => (Q,L x (!a))
  | (R x a,L y b) =>
      (R ((S.table (a ^^ b)).mate (x,y)).1 a,L ((S.table (a ^^ b)).mate (x,y)).2 b)
  | p => p

def factor : Pair (Cell X) → ℂ
  | (R x a,L y b) => (S.table (a ^^ b)).sign (x,y)
  | _ => 1

def blocks : Matching (Cell X) where
  ban := bad (K := K)
  mate := S.partner
  sign := S.factor
  inv := by
    rintro ⟨u,v⟩
    cases u <;> cases v <;> simp [partner]
    rw [Matching.inv _ _]
    exact ⟨rfl,rfl⟩
  invariant := by
    rintro ⟨u,v⟩
    cases u <;> cases v <;> simp [bad,partner,enter,exit]
    rename_i x a y b
    rw [← S.bans (a ^^ b),← S.bans (a ^^ b) (x,y),(S.table _).invariant]
  signs := by
    rintro ⟨u,v⟩
    cases u <;> cases v <;> first | exact Or.inl rfl | exact (S.table _).signs _
  same := by
    rintro ⟨u,v⟩
    cases u <;> cases v <;> simp [factor,partner,Matching.same]
  fixed := by
    rintro ⟨u,v⟩
    cases u <;> cases v <;> try exact fun _ => rfl
    rename_i x a y b
    intro he
    simp [partner] at he
    exact (S.table (a ^^ b)).fixed (x,y) (Prod.ext he.1 he.2)

lemma blocks_pos (hp : K.Positive) : S.blocks.Positive := by
  rintro ⟨u,v⟩
  cases u <;> cases v <;> first | rfl | exact S.pos hp _ _

variable {S} {f : Amp (Cell X)} (hf : S.blocks.law.State f)
include hf

lemma slide (u v : List (Cell X)) (x : X) (a : Bool) :
    f (u ++ L x a :: Q :: v) = f (u ++ P :: R x a :: v) := by
  simpa [blocks,partner,factor,List.append_assoc] using Matching.State_eq hf (L x a,Q) u v

lemma toggle_right (u v : List (Cell X)) (x y : X) (a b : Bool) :
    f (u ++ L x a :: Q :: L y b :: Q :: v) =
      f (u ++ L x a :: Q :: L y (!b) :: Q :: v) := by
  simpa [blocks,partner,factor,List.append_assoc] using Matching.State_eq hf (Q,L y b) (u++[L x a]) (Q::v)

lemma toggle_left (u v : List (Cell X)) (x y : X) (a b : Bool) :
    f (u ++ L x a :: Q :: L y b :: Q :: v) =
      f (u ++ L x (!a) :: Q :: L y b :: Q :: v) := by
  have he (c : Bool) :
      f (u ++ L x c :: Q :: L y b :: Q :: v) =
      f (u ++ P :: R x c :: P :: R y b :: v) := by
    rw [slide hf]
    simpa using slide hf (u++[P,R x c]) v y b
  rw [he,he]
  have hh : f ((u++[P]) ++ R x a :: P :: R y b :: v) =
      1 * f ((u++[P]) ++ R x (!a) :: P :: R y b :: v) :=
    Matching.State_eq hf (R x a,P) (u++[P]) (R y b::v)
  rw [one_mul,List.append_assoc,List.append_assoc] at hh
  exact hh

lemma free_pair (u v : List (Cell X)) (x y : X) (a b : Bool) :
    f (u ++ L x a :: Q :: L y b :: Q :: v) =
      f (u ++ L x false :: Q :: L y false :: Q :: v) := by
  have he : f (u ++ L x a :: Q :: L y b :: Q :: v) =
      f (u ++ L x false :: Q :: L y b :: Q :: v) := by
    cases a
    · rfl
    · exact toggle_left hf _ _ _ _ true _
  rw [he]
  cases b
  · rfl
  · exact toggle_right hf _ _ _ _ _ true

lemma expose (u v : List (Cell X)) (x y : X) (a : Bool) :
    f (u ++ L x false :: Q :: L y false :: Q :: v) =
      f (u ++ P :: R x a :: L y false :: Q :: v) :=
  (free_pair hf u v x y a false).symm.trans (slide hf u _ _ a)

/-- Decoding the complete blocks of any child solution gives a parent solution. -/
lemma projected : K.State (fun w => f (encode w)) := by
  intro u v
  rw [S.spec]
  intro a
  have eq (x y : X) : f (encode (u++x::y::v)) =
      f ((encode u ++ [P]) ++ R x a :: L y false :: Q :: encode v) := by
    simpa using expose hf (encode u) (encode v) x y a
  have hq := hf (encode u ++ [P]) (Q::encode v)
  constructor
  · rintro ⟨x,y⟩ hz
    dsimp only
    rw [eq]
    exact hq.1 (R x a,L y false) ((S.bans _ _).mp hz)
  · rintro ⟨x,y⟩ hz
    dsimp only
    rw [eq,eq]
    have he := hq.2 (R x a,L y false) (fun h => hz ((S.bans _ _).mpr h))
    simpa [blocks,factor,partner] using he

end Selectors

end

end PU2.MatchLift
