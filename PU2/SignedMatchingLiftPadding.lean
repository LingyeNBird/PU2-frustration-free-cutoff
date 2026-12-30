module

public import PU2.SignedMatchingLiftTable

@[expose] public section


/-!
# Even-dimensional padding of a complete matching

New letters commute with old letters and carry a separate bit. Three
consecutive new letters give opposite signs in the two orders of flips.
If the padding alphabet is nonempty it increases the open first zero by
exactly two.
-/
namespace PU2.MatchLift.Matching

noncomputable section
open Sum

abbrev Pad (X Y : Type) := X ⊕ Y × Bool

variable {X Y : Type} (M : Matching X)

def padMate : Pair (Pad X Y) → Pair (Pad X Y)
  | (inl x,inl y) => (inl (M.mate (x,y)).1,inl (M.mate (x,y)).2)
  | (inr p,inr q) => (inr p,inr (q.1,!q.2))
  | (a,b) => (b,a)

def padSign : Pair (Pad X Y) → ℂ
  | (inl x,inl y) => M.sign (x,y)
  | (inr p,inr _) => spin 1 0 p.2
  | _ => 1

def pad (Y : Type) : Matching (Pad X Y) where
  ban _ := False
  mate := M.padMate
  sign := M.padSign
  inv := by
    rintro ⟨(x|p),(y|q)⟩ <;> simp [padMate]
    rw [Matching.inv _ _]
    exact ⟨rfl,rfl⟩
  invariant _ := Iff.rfl
  signs := by
    rintro ⟨(x|p),(y|q)⟩
    · exact M.signs _
    · exact .inl rfl
    · exact .inl rfl
    · exact spin_sign _ _ _
  same := by
    rintro ⟨(x|p),(y|q)⟩ <;> simp [padMate,padSign,Matching.same]
  fixed := by
    rintro ⟨(x|p),(y|q)⟩ <;> simp [padMate,padSign]
    · exact fun a b => M.fixed _ (Prod.ext a b)
    · cases q; simp

lemma card_pad [Fintype X] [Fintype Y] :
    Fintype.card (Pad X Y) = Fintype.card X + 2 * Fintype.card Y := by
  simp [Pad,mul_comm]

variable {M}

theorem Complete.pad (h : M.Complete) (Y : Type) : (M.pad Y).Complete := by
  refine ⟨fun _ => id,?_⟩
  rintro ⟨(x|p),(y|q)⟩ <;> simp [Matching.pad,padMate]
  · exact fun a b => h.2 (x,y) (Prod.ext a b)
  · cases q; simp

def old : Pad X Y → Option X
  | inl x => some x
  | _ => none

def newBit : Pad X Y → Option Bool
  | inr p => some p.2
  | _ => none

def acceptPad : List Bool → Bool
  | [] | [_] | [false,_] => true
  | _ => false

lemma pad_change (u v : List Bool) (a b : Bool) :
    (if acceptPad (u++a::b::v) then (1:ℂ) else 0) =
    spin 1 0 a * (if acceptPad (u++a::(!b)::v) then 1 else 0) := by
  rcases u with _|⟨x,_|⟨y,u⟩⟩
  · cases a <;> cases v <;> simp [acceptPad,spin]
  · cases x <;> simp [acceptPad]
  · cases x <;> cases u <;> simp [acceptPad]

def padLift (g : Amp X) (w : List (Pad X Y)) : ℂ :=
  (if acceptPad (w.filterMap newBit) then 1 else 0) * g (w.filterMap old)

lemma pad_state {g : Amp X} (hg : M.law.State g) :
    (M.pad Y).law.State (padLift g) := by
  intro l r
  refine ⟨fun _ h => h.elim,?_⟩
  rintro ⟨(x|p),(y|q)⟩ _
  · have he := State_eq hg (x,y) (l.filterMap old) (r.filterMap old)
    simp only [pad,padMate,padSign,padLift,List.filterMap_append,List.filterMap_cons,
      old,newBit]
    rw [he,mul_left_comm]
  · simp [pad,padMate,padSign,padLift,List.filterMap_cons,old,newBit]
  · simp [pad,padMate,padSign,padLift,List.filterMap_cons,old,newBit]
  · simp only [pad,padMate,padSign,padLift,List.filterMap_append,List.filterMap_cons,
      old,newBit]
    rw [pad_change,mul_assoc]

@[simp] lemma old_map (u : List X) :
    (u.map (inl : X → Pad X Y)).filterMap old = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons,List.filterMap_cons]
    exact congrArg (List.cons x) ih

@[simp] lemma new_map (u : List X) :
    (u.map (inl : X → Pad X Y)).filterMap newBit = [] := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons,List.filterMap_cons]
    exact ih

lemma pad_live (Y : Type) {n} (h : M.law.Live n) : (M.pad Y).law.Live n := by
  obtain ⟨f,hf,w,rfl,hn⟩ := h
  refine ⟨_,pad_state hf,w.map inl,List.length_map _,?_⟩
  rw [padLift,new_map,old_map]
  simpa [acceptPad] using hn

lemma pad_live_two [Nonempty Y] {n} (h : M.law.Live n) : (M.pad Y).law.Live (n+2) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨f,hf,w,rfl,hn⟩ := h
  refine ⟨_,pad_state hf,inr (y,false)::inr (y,false)::w.map inl,by simp,?_⟩
  simp only [padLift,List.filterMap_cons,newBit,old,new_map,old_map]
  simpa [acceptPad] using hn

variable {f : Amp (Pad X Y)} (hf : (M.pad Y).law.State f)
include hf

lemma commute_new (l r : List (Pad X Y)) (p : Y × Bool) (x : X) :
    f (l ++ inr p :: inl x :: r) = f (l ++ inl x :: inr p :: r) := by
  simpa [pad,padMate,padSign] using State_eq hf (inr p,inl x) l r

lemma new_across (l r : List (Pad X Y)) (p : Y × Bool) (u : List X) :
    f (l ++ inr p :: (u.map inl ++ r)) = f (l ++ u.map inl ++ inr p :: r) := by
  induction u generalizing l with
  | nil => simp
  | cons x u ih =>
    rw [List.map_cons,List.cons_append,commute_new hf]
    have he := ih (l++[inl x])
    rw [List.append_assoc,List.append_assoc,List.append_assoc] at he
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using he

lemma sorted (w : List (Pad X Y)) :
    ∃ (u : List X) (v : List (Y × Bool)),
      f w = f (u.map inl ++ v.map inr) ∧ u.length + v.length = w.length := by
  induction w generalizing f with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons x w ih =>
    obtain ⟨u,v,he,hl⟩ := ih (hf.inside [x] [])
    simp only [List.singleton_append,List.append_nil] at he
    cases x with
    | inl x =>
      exact ⟨x::u,v,he,by simp only [List.length_cons];omega⟩
    | inr p =>
      exact ⟨u,p::v,he.trans (new_across hf [] _ _ _),by simp only [List.length_cons];omega⟩

lemma pad_three (l r : List (Pad X Y)) (x y z : Y) (a b c : Bool) :
    f (l ++ inr (x,a) :: inr (y,b) :: inr (z,c) :: r) = 0 := by
  let A := fun j k => f (l ++ inr (x,a) :: inr (y,j) :: inr (z,k) :: r)
  have h (j k) : A j k = spin 1 0 j * A j (!k) := by
    have he := State_eq hf (inr (y,j),inr (z,k)) (l++[inr (x,a)]) r
    rw [List.append_assoc,List.append_assoc] at he
    exact he
  have g (k) : A b k = spin 1 0 a * A (!b) k :=
    State_eq hf (inr (x,a),inr (y,b)) l (inr (z,k)::r)
  have hh := h (!b) c
  rw [spin_flip,neg_mul] at hh
  change A b c = 0
  linear_combination (h b c + g c + spin 1 0 b * g (!c) + spin 1 0 a * hh) / 2

lemma pad_restrict (hc : M.Complete) (r : List (Pad X Y)) :
    M.law.State (fun u => f (u.map inl ++ r)) := by
  intro a b
  refine ⟨?_,?_⟩
  · intro p h
    exact (hc.1 p h).elim
  · rintro ⟨x,y⟩ _
    simp only [List.map_append,List.map_cons,List.append_assoc,List.cons_append]
    exact State_eq hf (inl x,inl y) (a.map inl) (b.map inl++r)

omit hf in
theorem pad_upper (hc : M.Complete) {n} (h : (M.pad Y).law.Live n) : M.law.Live (n-2) := by
  obtain ⟨f,hf,w,rfl,hn⟩ := h
  obtain ⟨u,v,he,hl⟩ := sorted hf w
  have hv : v.length ≤ 2 := by
    rcases v with _|⟨x,_|⟨y,_|⟨z,v⟩⟩⟩ <;> simp
    exact hn (he.trans (pad_three hf _ _ x.1 y.1 z.1 x.2 y.2 z.2))
  have hh : M.law.Live u.length :=
    ⟨_,pad_restrict hf hc (v.map inr),u,rfl,he ▸ hn⟩
  exact hh.mono (by omega)

omit hf in
theorem pad_cut [Nonempty Y] (hc : M.Complete) {n} (hn : 1 ≤ n) (h : M.law.Cut n) :
    (M.pad Y).law.Cut (n+2) := by
  constructor
  · rw [show n+2-1=n-1+2 by omega]
    exact pad_live_two h.1
  · exact fun he => h.2 (by simpa using pad_upper hc he)

end

end PU2.MatchLift.Matching
