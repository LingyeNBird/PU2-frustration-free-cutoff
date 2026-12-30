module

public import PU2.SignedMatchingLiftNormalize

@[expose] public section


/-!
# Nonnegative rotation-invariant witnesses

For a law given by equalities and zero coordinates, take the union of
the supports of all cyclic solutions. For signed laws we retain the
rotation lemma without replacing a vector by its support.
-/
namespace PU2.MatchLift

noncomputable section

variable {X : Type} {K : Law X} {f : Amp X}

def Sym (f : Amp X) := ∀ x w, f (x::w) = f (w ++ [x])

lemma Sym.swap (hs : Sym f) (u v : List X) : f (u++v) = f (v++u) := by
  induction u generalizing v with
  | nil => simp
  | cons x u ih =>
    rw [List.cons_append,hs,List.append_assoc,ih,List.append_assoc,List.singleton_append]

lemma Law.State.ring_of_sym (hf : K.State f) (hs : Sym f) : K.Ring f := by
  refine ⟨hf,fun w => ?_⟩
  convert hf w [] using 1
  funext p
  rw [hs,List.append_assoc,List.singleton_append]

def turn (w : List X) : List X := match w with
  | [] => []
  | x::u => u ++ [x]

lemma Law.Ring.turn (hf : K.Ring f) : K.Ring (fun w => f (MatchLift.turn w)) := by
  constructor
  · rintro (_|⟨a,l⟩) r
    · exact hf.2 r
    · simpa only [List.cons_append,MatchLift.turn,List.append_assoc] using hf.1 l (r++[a])
  · intro r
    simpa only [MatchLift.turn,List.append_assoc,List.singleton_append] using hf.1 r []

lemma Law.Ring.rotate (hf : K.Ring f) (u v : List X) (hn : f (v++u) ≠ 0) :
    ∃ g, K.Ring g ∧ g (u++v) ≠ 0 := by
  induction u generalizing v f with
  | nil => exact ⟨_,hf,by simpa using hn⟩
  | cons x u ih =>
    obtain ⟨g,hg,hne⟩ := ih hf (v++[x]) (by simpa using hn)
    refine ⟨_,hg.turn,?_⟩
    simpa only [List.cons_append,MatchLift.turn,List.append_assoc] using hne

open Classical in
def Law.support (K : Law X) (w : List X) : ℂ :=
  if ∃ g, K.Ring g ∧ g w ≠ 0 then 1 else 0

lemma Law.support_sym (K : Law X) : Sym K.support := by
  intro x w
  have he : (∃ g, K.Ring g ∧ g (x::w) ≠ 0) ↔ (∃ g, K.Ring g ∧ g (w++[x]) ≠ 0) :=
    ⟨by rintro ⟨g,hg,hn⟩; exact hg.rotate w [x] hn,
     by rintro ⟨g,hg,hn⟩; exact hg.rotate [x] w hn⟩
  unfold Law.support
  split <;> rename_i hh
  · exact (ite_eq_left (he.mp hh)).symm
  · exact (ite_eq_right (mt he.mpr hh)).symm

lemma Law.Positive.cyclic (hp : K.Positive) : K.Ring K.support := by
  classical
  apply Law.State.ring_of_sym _ K.support_sym
  intro l r
  apply hp
  · intro p hvan
    apply ite_eq_right
    rintro ⟨g,hg,hn⟩
    exact hn (hvan _ (hg.1 l r))
  · intro p q he
    have hh (g : Amp X) (hg : K.Ring g) :
        g (l ++ p.1 :: p.2 :: r) = g (l ++ q.1 :: q.2 :: r) := he _ (hg.1 l r)
    have heq : (∃ g, K.Ring g ∧ g (l++p.1::p.2::r) ≠ 0) ↔
        (∃ g, K.Ring g ∧ g (l++q.1::q.2::r) ≠ 0) := by
      constructor
      · rintro ⟨g,hg,hg'⟩; exact ⟨g,hg,by rwa [← hh g hg]⟩
      · rintro ⟨g,hg,hg'⟩; exact ⟨g,hg,by rwa [hh g hg]⟩
    simp only [Law.support,heq]

theorem Law.Cyclic.symmetric {n : ℕ} (hc : K.Cyclic n) (hp : K.Positive) :
    ∃ f, K.State f ∧ Sym f ∧ ∃ w, w.length = n ∧ f w ≠ 0 := by
  obtain ⟨g,hg,w,hw,hn⟩ := hc
  refine ⟨_,hp.cyclic.1,K.support_sym,w,hw,?_⟩
  classical
  rw [Law.support,ite_eq_left (show ∃ g, K.Ring g ∧ g w ≠ 0 from ⟨g,hg,hn⟩)]
  exact one_ne_zero

lemma Matching.Positive.law_pos {M : Matching X} (hp : M.Positive) : M.law.Positive := by
  intro v hz he
  refine ⟨fun p h => hz p (fun _ hw => hw.1 p h),fun p h => ?_⟩
  rw [hp p,one_mul]
  refine he _ _ (fun w hw => ?_)
  have he' := hw.2 p h
  rwa [hp p,one_mul] at he'

lemma Matching.law_signed (M : Matching X) : M.law.Signed := by
  intro v hz he
  exact ⟨fun p h => hz p (fun _ hw => hw.1 p h),
    fun p h => he p _ _ (M.signs p) (fun _ hw => hw.2 p h)⟩

/-- Forget a signed correspondence by retaining only support; this is
valid when the target law is positive. -/
lemma Law.Positive.of_nz (hp : K.Positive) (u : Pair X → ℂ)
    (hv : ∀ p, K.Van p → u p = 0)
    (he : ∀ p q, (∀ w, K.ok w → w p = w q) → (u p ≠ 0 ↔ u q ≠ 0)) :
    K.ok (fun p => if u p = 0 then 0 else 1) := by
  apply hp
  · intro p h
    simp [hv p h]
  · intro p q h
    simp only [not_iff_not.mp (he p q h)]

end

end PU2.MatchLift
