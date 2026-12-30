module

public import PU2.SignedMatchingLiftChild

@[expose] public section


/-!
# Support projection for the positive parent

At positive weight zero or one, forget the tag and bits existentially.
The parent equations are positive, so a support indicator is enough.
For a ring the projected support is rotation invariant. This handles
the join that was originally separated by the one auxiliary letter.
-/
namespace PU2.MatchLift

noncomputable section
open Letter Classical

variable {X : Type}

@[simp] lemma keep_aux (v : List (Aux X)) : (v.map aux).filterMap keep = [] := by
  induction v with
  | nil => rfl
  | cons q v ih =>
    rw [List.map_cons,List.filterMap_cons]
    exact ih

lemma split_bits (l r : List X) (x y : X) (u : List (Bit X))
    (he : u.map Prod.fst = l ++ x :: y :: r) :
    ∃ (a b : Bool) (v w : List (Bit X)), v.map Prod.fst = l ∧ w.map Prod.fst = r ∧
      u = v ++ (x,a) :: (y,b) :: w := by
  induction l generalizing u with
  | nil =>
    rcases u with _ | ⟨⟨x',a⟩,_|⟨⟨y',b⟩,w⟩⟩ <;> simp at he
    rcases he with ⟨rfl,rfl,rfl⟩
    exact ⟨a,b,[],w,rfl,rfl,rfl⟩
  | cons z l ih =>
    rcases u with _|⟨⟨z',d⟩,u⟩ <;> simp only [List.map_cons,List.cons_append] at he
    · contradiction
    obtain ⟨rfl,hu⟩ := List.cons.inj he
    obtain ⟨a,b,v,w,rfl,rfl,rfl⟩ := ih _ hu
    exact ⟨a,b,(z',d)::v,w,rfl,rfl,rfl⟩

namespace Matching

variable (M : Matching X) (c : Fin 3) (b : Bool) (ring : Prop) (n : ℕ)

def Seen (w : List X) : Prop :=
  ∃ f, M.Working c b f ∧ (ring → (M.child c b).law.Ring f) ∧
    ∃ z, z.length = n ∧ z.filterMap keep = w ∧ f z ≠ 0

def readout : Amp X := fun w => if M.Seen c b ring n w then 1 else 0

variable {M c b ring n} {l r : List X} {x y : X}

lemma Seen.gather {w : List X} (h : M.Seen c b ring n w) :
    ∃ f, M.Working c b f ∧ (ring → (M.child c b).law.Ring f) ∧
      ∃ u : List (Bit X), ∃ v : List (Aux X), u.length + v.length = n ∧
      u.map Prod.fst = w ∧ f (u.map phys ++ v.map aux) ≠ 0 := by
  obtain ⟨f,hf,hr,z,rfl,rfl,hn⟩ := h
  obtain ⟨u,v,he,hl,hk,_⟩ := collect hf z
  exact ⟨f,hf,hr,u,v,hl.symm,hk.symm,he ▸ hn⟩

lemma Seen.pair (h : M.Seen c b ring n (l++x::y::r)) :
    ∃ f, M.Working c b f ∧ (ring → (M.child c b).law.Ring f) ∧
    ∃ (L R : List (Letter X)) (a d : Bool), L.length + (R.length+1+1) = n ∧
      L.filterMap keep = l ∧ R.filterMap keep = r ∧ f (L ++ V x a :: V y d :: R) ≠ 0 := by
  obtain ⟨f,hf,hr,u,v,rfl,hu,hn⟩ := h.gather
  obtain ⟨a,d,z,w,rfl,rfl,rfl⟩ := split_bits l r x y u hu
  refine ⟨f,hf,hr,z.map phys,w.map phys ++ v.map aux,a,d,?_,keep_phys _,by rw [List.filterMap_append,keep_phys,keep_aux,List.append_nil],?_⟩
  · simp only [List.length_append,List.length_cons,List.length_map];omega
  · simpa [List.append_assoc,phys] using hn

lemma Seen.not_banned (h : M.Seen c b ring n (l++x::y::r)) (hc : c ≠ 0) (hn : 4 ≤ n) :
    ¬M.ban (x,y) := by
  obtain ⟨f,hf,_,L,R,a,d,hl,_,_,hne⟩ := h.pair
  exact fun hp => hne (created_zero hf hc L R x y a d hp (by omega))

lemma Seen.move (p : Pair X) (h : M.Seen c b ring n (l++p.1::p.2::r)) (hp : ¬ M.ban p) :
    M.Seen c b ring n (l++(M.mate p).1::(M.mate p).2::r) := by
  obtain ⟨f,hf,hr,L,R,a,d,hl,hL,hR,hne⟩ := h.pair
  let z := L ++ V (M.mate p).1 a :: V (M.mate p).2 (M.toggle b p d) :: R
  refine ⟨f,hf,hr,z,by simpa [z] using hl,by simp [z,keep,hL,hR],?_⟩
  rw [((M.child_state c b f).mp hf).1 _ _ _ _ _ _ hp] at hne
  exact right_ne_zero_of_mul hne

lemma Seen.turn (h : M.Seen c b True n (x::r)) : M.Seen c b True n (r++[x]) := by
  obtain ⟨f,hf,hr,u,v,hl,hu,hn⟩ := h.gather
  rcases u with _|⟨⟨y,a⟩,w⟩
  · contradiction
  obtain ⟨rfl,rfl⟩ := List.cons.inj hu
  let z := w.map phys ++ v.map aux
  obtain ⟨g,hg,hgn⟩ := (hr trivial).rotate z [V y a] hn
  refine ⟨g,hg.1,fun _ => hg,z++[V y a],?_,?_,hgn⟩
  · simp [z] at hl ⊢;omega
  · unfold z
    rw [List.filterMap_append,List.filterMap_append,keep_phys,keep_aux]
    simp [keep]

lemma Seen.rotate (u v : List X) (h : M.Seen c b True n (u++v)) :
    M.Seen c b True n (v++u) := by
  induction u generalizing v with
  | nil => simpa using h
  | cons a u ih =>
    have he := Seen.turn (x := a) (r := u++v) h
    rw [List.append_assoc] at he
    simpa [List.append_assoc] using ih (v++[a]) he

lemma readout_sym (M : Matching X) (c : Fin 3) (b : Bool) (n : ℕ) :
    Sym (M.readout c b True n) := by
  intro x r
  have he : M.Seen c b True n (x::r) ↔ M.Seen c b True n (r++[x]) :=
    ⟨Seen.turn,Seen.rotate r [x]⟩
  simp only [readout,he]

lemma readout_state (M : Matching X) (hp : M.Positive) (hc : c ≠ 0) (hn : 4 ≤ n)
    (b : Bool) (ring : Prop) : M.law.State (M.readout c b ring n) := by
  intro l r
  constructor
  · rintro ⟨x,y⟩ hx
    change M.readout c b ring n (l++x::y::r) = 0
    exact ite_eq_right (fun he => he.not_banned hc hn hx)
  · intro p ha
    have he : M.Seen c b ring n (l++p.1::p.2::r) ↔
        M.Seen c b ring n (l++(M.mate p).1::(M.mate p).2::r) := by
      refine ⟨fun h => h.move p ha,fun h => ?_⟩
      have ht := h.move (M.mate p) (mt (M.invariant p).mp ha)
      rwa [M.inv _] at ht
    simp only [readout,hp p,one_mul,he]

lemma residual {f : Amp (Letter X)} (hf : M.Working c b f) (hc : c ≠ 0)
    (hn : 4 ≤ n) (w : List (Letter X)) (hw : w.length = n) (he : f w ≠ 0) :
    (w.filterMap keep).length = n ∨ (w.filterMap keep).length = n-1 := by
  obtain ⟨u,v,_,hl,hk,hv⟩ := collect hf w
  have ht : weight w < 2 := lt_of_not_ge (fun ha => he (vanish hf hc w (by omega) ha))
  rw [hk,List.length_map]
  omega

lemma positive_upper (hp : M.Positive) (hc : c ≠ 0) (hn : 4 ≤ n)
    (h : (M.child c b).law.Live n) : M.law.Live (n-1) := by
  obtain ⟨f,hf,w,hw,he⟩ := h
  have hs : M.Seen c b False n (w.filterMap keep) := ⟨f,hf,False.elim,w,hw,rfl,he⟩
  have hh : M.law.Live (w.filterMap keep).length :=
    ⟨_,M.readout_state hp hc hn b False,_,rfl,by rw [readout,ite_eq_left hs];exact one_ne_zero⟩
  have := residual hf hc hn w hw he
  exact hh.mono (by omega)

theorem cyclic_iff [Nonempty X] (hp : M.Positive) (hc : c ≠ 0) (hn : 4 ≤ n) :
    (M.child c b).law.Cyclic n ↔ M.law.Cyclic n ∨ M.law.Cyclic (n-1) := by
  constructor
  · rintro ⟨f,hf,w,hw,he⟩
    have hs : M.Seen c b True n (w.filterMap keep) := ⟨f,hf.1,fun _ => hf,w,hw,rfl,he⟩
    have hh : M.law.Cyclic (w.filterMap keep).length :=
      ⟨_,(M.readout_state hp hc hn b True).ring_of_sym (M.readout_sym c b n),_,rfl,
        by rw [readout,ite_eq_left hs];exact one_ne_zero⟩
    rcases residual hf.1 hc hn w hw he with h|h
    · exact Or.inl (h ▸ hh)
    · exact Or.inr (h ▸ hh)
  · rintro (h|h)
    · exact cyclic_flat c b hp h
    · have hh := cyclic_aux c b hp h
      rwa [Nat.sub_add_cancel (by omega)] at hh

theorem open_iff [Nonempty X] (hp : M.Positive ∨ b = false) (hc : c ≠ 0) (hn : 4 ≤ n) :
    (M.child c b).law.Live n ↔ M.law.Live (n-1) := by
  constructor
  · intro h
    rcases hp with hp|rfl
    · exact positive_upper hp hc hn h
    · exact signed_upper hc hn h
  · intro h
    have hh := live_aux c b h
    rwa [Nat.sub_add_cancel (by omega)] at hh

end Matching

end

end PU2.MatchLift
