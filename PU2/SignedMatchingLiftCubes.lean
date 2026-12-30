module

public import PU2.SignedMatchingLiftShort
public import PU2.SignedMatchingLiftTrim

@[expose] public section


/-!
# The second sign convention kills every single-letter cube

When the parent bans diagonal pairs, a physical triple and a reserved
auxiliary triple both have incompatible paths. For the selector system
the hypothesis is automatic by alternation of the two site types.
-/
namespace PU2.MatchLift

open Cell Letter

noncomputable section

variable {X : Type}

lemma Selectors.ban_self {K : Law X} (S : Selectors K) (x : Cell X) :
    S.blocks.ban (x,x) := by
  cases x <;> simp [blocks,bad,enter,exit]

namespace Matching

variable {M : Matching X} {f : Amp (Letter X)} {x : X}
    (hf : M.C₁.law.State f) (hx : M.ban (x,x))

include hf

lemma carry (t s : Fin 3) (a b d : Bool) :
    f [W t x a,W s x b,V x d] = f [V x d,W (t+1) x a,W (s+1) x b] :=
  (travel hf [W t x a] [] s x x b d).trans
    (travel hf [] [W (s+1) x b] t x x a d)

include hx

lemma create_a (a b d : Bool) :
    f [V x a,V x b,V x d] = f [V x d,W 1 x a,W 1 x b] :=
  (((M.child_state 1 true f).mp hf).2.1 [] [V x d] x x a b hx).trans
    (carry hf 0 0 a b d)

lemma create_b (a b d : Bool) :
    f [V x a,V x b,V x d] = f [W 2 x b,W 2 x d,V x a] :=
  (((M.child_state 1 true f).mp hf).2.1 [V x a] [] x x b d hx).trans
    (pass_two hf [] [] 0 0 x x x b d a)

lemma cube_v (a b d : Bool) : f [V x a,V x b,V x d] = 0 := by
  let A := fun i j => f [V x a,V x i,V x j]
  have g (j) : A b j = spin 1 1 a * A (!b) j := by
    unfold A
    rw [create_a hf hx a b j,create_a hf hx a (!b) j]
    exact flip hf [V x j] [] 1 1 x x a b (fun h => (by decide : (1:Fin 3) ≠ 0) h.1)
  have h (i j) : A i j = spin 1 2 i * A i (!j) := by
    unfold A
    rw [create_b hf hx a i j,create_b hf hx a i (!j)]
    exact flip hf [] [V x a] 2 2 x x i j (fun h => (by decide : (2:Fin 3) ≠ 0) h.1)
  have he := h (!b) d
  rw [spin_flip,neg_mul] at he
  change A b d = 0
  linear_combination (h b d + g d + spin 1 2 b * g (!d) + spin 1 1 a * he) / 2

lemma rotate_a (a b d : Bool) :
    f [W 0 x a,W 0 x b,W 0 x d] = f [W 1 x d,W 0 x a,W 0 x b] := by
  apply (unreserve hf [] [W 0 x d] 0 0 x x a b ⟨rfl,rfl,hx⟩).trans
  apply (back hf [V x a] [] 0 x x d b).trans
  apply (back hf [] [V x b] 2 x x d a).trans
  exact ((M.child_state 1 true f).mp hf).2.1 [W 1 x d] [] x x a b hx

lemma rotate_b (a b d : Bool) :
    f [W 0 x a,W 0 x b,W 0 x d] = f [W 0 x b,W 0 x d,W 2 x a] := by
  apply (unreserve hf [W 0 x a] [] 0 0 x x b d ⟨rfl,rfl,hx⟩).trans
  apply (travel hf [] [V x d] 0 x x a b).trans
  apply (travel hf [V x b] [] 1 x x a d).trans
  exact ((M.child_state 1 true f).mp hf).2.1 [] [W 2 x a] x x b d hx

lemma cube_w (t : Fin 3) (a b d : Bool) : f [W t x a,W t x b,W t x d] = 0 := by
  by_cases ht : t = 0
  · subst t
    have hg : f [W 0 x a,W 0 x b,W 0 x d] =
        spin 1 1 d * f [W 0 x (!a),W 0 x b,W 0 x d] := by
      rw [rotate_a hf hx a,rotate_a hf hx (!a)]
      exact flip hf [] [W 0 x b] 1 0 x x d a (fun h => (by decide : (1:Fin 3) ≠ 0) h.1)
    have he : f [W 0 x a,W 0 x b,W 0 x d] =
        spin 1 0 d * f [W 0 x (!a),W 0 x b,W 0 x d] := by
      rw [rotate_b hf hx a,rotate_b hf hx (!a)]
      exact flip hf [W 0 x b] [] 0 2 x x d a (fun h => (by decide : (2:Fin 3) ≠ 0) h.2.1)
    have hs : spin 1 0 d = -spin 1 1 d := by cases d <;> simp [spin]
    rw [hs,neg_mul] at he
    linear_combination (hg+he)/2
  · exact three hf [] _ _ _ _ _ _ _ _ _ (fun h => ht h.1) (fun h => ht h.1)

omit hx in
theorem no_cube (hb : ∀ x, M.ban (x,x)) (z : Letter X) (l r : List (Letter X)) :
    f (l ++ [z,z,z] ++ r) = 0 := by
  cases z with
  | V y a => exact cube_v (hf.inside l r) (hb y) a a a
  | W t y a => exact cube_w (hf.inside l r) (hb y) t a a a

end Matching

end

end PU2.MatchLift
