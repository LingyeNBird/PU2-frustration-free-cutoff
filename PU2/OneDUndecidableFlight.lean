module

public import PU2.OneDUndecidableReversals

@[expose] public section


/-!
# The invariant of an active pair

The output of a partially executed transaction is defined by its remaining
execution. It is independent of head position and of any overwritten data
that the remaining instructions will not read. Only a gate at the middle
seam can release the lease on the two blocks.
-/
namespace PU2.Sim
open Register Function
noncomputable section

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language}
  {t t' : Tape} {c : Control} {x y : Letter}

/-- A successful start may be read backwards from its output. There is
no premise that its original input passed the ban test. -/
lemma Verifier.backward (V : Verifier M B) (hv : Valid E B) (ht : t.Bounded E.N)
    (e : Exec E B B.start t (some t')) (a : Input ⟨E,B,t'⟩ x y) :
    Input ⟨E,B,t⟩ x y ∨
      ∃ u z, Input ⟨E,B,t⟩ u z ∧ Edge (E.up M) B u z x y := by
  have he := (V.run E t hv ht).unique e
  unfold verdict at he
  split at he
  · rename_i hw
    obtain ⟨u,z,x',y',hu,ho,_,hr⟩ := hw
    have e' : commit t = t' := Option.some.inj he
    subst t'
    have i : Input ⟨E,B,commit t⟩ x' y' := ⟨Rep.commit ho.1,Rep.commit ho.2⟩
    obtain ⟨rfl,rfl⟩ := a.unique i
    exact .inr ⟨u,z,hu,hr⟩
  split at he
  · have e' : t = t' := Option.some.inj he
    subst t';exact .inl a
  contradiction

/-- Stability obligations for a two-block working pair, with prescribed
output t'. The ambient language can include arbitrary fixed contexts. -/
structure FlightClosed (E : Env Q R) (B : ROM Q R) (S : Language)
    (c : Control) (t t' : Tape) : Prop where
  fit : t.Bounded E.N
  ctrl : c.Bounded E.N
  success : Exec E B c t (some t')
  move : ∀ p, S (inFlight c t p)
  change : ∀ (p : Pos) (c' : Control) (z : Cell), c'.Bounded E.N → z.Bounded E.N →
    Exec E B c' (update t p z) (some t') → S (inFlight c' (update t p z) p)
  gate : Gate B c → S (dock t)

namespace FlightClosed

variable (h : FlightClosed E B S c t t') (hl : M.halt E.regs.q = false)
include h

lemma active (s : Bool) : Range E.N B (.work s) c (half t s) :=
  Range.work s (h.fit.half s) h.ctrl h.success.good

lemma left_stationary (j : Site) :
    PointClosed E B (fun a => S (a ++ block (flat .q (half t true))))
      (.work false) j c (half t false) := by
  intro c' z hc hz he
  have e := Point.execute (false,j) he h.success
  have hs := h.change _ _ _ hc hz e
  simp only [inFlight,Bool.false_eq_true,ite_false,half_update,
    half_unchanged _ (by decide : true ≠ false)] at hs
  exact hs

lemma right_stationary (j : Site) :
    PointClosed E B (fun a => S (block (flat .p (half t false)) ++ a))
      (.work true) j c (half t true) := by
  intro c' z hc hz he
  have e := Point.execute (true,j) he h.success
  have hs := h.change _ _ _ hc hz e
  simp only [inFlight,ite_true,half_update,half_unchanged _ (by decide : false ≠ true)] at hs
  exact hs

lemma east_change (j : Site) (u v : Letter)
    (he : Swap E B (mark (.work false) j c (half t false) 63)
      (flat .q (half t true) 0) u v) :
    S (block (update (mark (.work false) j c (half t false)) 63 u) ++
      block (update (flat .q (half t true)) 0 v)) := by
  have hs := he.seam (mark_addr _ _ _ _ _)
  obtain ⟨hx,hu⟩ := hs.east (mark_end _ _ _ _)
  have hj := (mark_identify (n := .work false) hx).1
  subst j
  rw [mark_at] at hu
  rcases hu with ⟨hg,rfl,rfl⟩|⟨rfl,rfl⟩
  · have e := convert_last (.work false) .ready c rest (half t false) rfl
    have f := mark_first .ready rest (half t true)
    change update (mark (.work false) 63 c (half t false)) 63 (plain 63 .h (half t false 63)) = _ at e
    change update (flat .q _) 0 (plain 0 .h (half t true 0)) = _ at f
    change S (block (update (mark (.work false) 63 c (half t false)) 63 (plain 63 .h (half t false 63))) ++
      block (update (flat .q (half t true)) 0 (plain 0 .h (half t true 0))))
    rw [e,f]
    exact h.gate hg
  have e := unmark_last (.work false) c (half t false)
  have f := mark_first (.work true) c (half t true)
  change update (mark (.work false) 63 c (half t false)) 63 (plain 63 .p (half t false 63)) = _ at e
  change update (flat .q _) 0 ⟨0,.r,half t true 0,c⟩ = _ at f
  change S (block (update (mark (.work false) 63 c (half t false)) 63 (plain 63 .p (half t false 63))) ++
    block (update (flat .q (half t true)) 0 ⟨0,.r,half t true 0,c⟩))
  rw [e,f]
  exact h.move (true,0)

lemma west_change (j : Site) (u v : Letter)
    (he : Swap E B (flat .p (half t false) 63)
      (mark (.work true) j c (half t true) 0) u v) :
    S (block (update (flat .p (half t false)) 63 u) ++
      block (update (mark (.work true) j c (half t true)) 0 v)) := by
  obtain ⟨hy,hu,hv⟩ := (he.seam rfl).west rfl
  have hj := (mark_identify (n := .work true) hy).1
  subst j
  rw [mark_at] at hu hv
  subst u v
  have e := mark_last (.work false) c (half t false)
  have f := unmark_first (.work true) c (half t true)
  change update (flat .p _) 63 ⟨63,.a,half t false 63,c⟩ = _ at e
  change update (mark (.work true) 0 c (half t true)) 0 (plain 0 .q (half t true 0)) = _ at f
  change S (block (update (flat .p (half t false)) 63 ⟨63,.a,half t false 63,c⟩) ++
    block (update (mark (.work true) 0 c (half t true)) 0 (plain 0 .q (half t true 0))))
  rw [e,f]
  exact h.move (false,63)

include hl

lemma east (j : Site) : LocalAt M E B S (inFlight c t (false,j)) := by
  let F := mark (.work false) j c (half t false)
  let G := flat .q (half t true)
  change LocalAt M E B S (block F ++ block G)
  refine LocalAt.bond ?_ (LocalAt.flat (.inr rfl) (h.fit.half true) hl)
    ⟨?_,h.east_change j⟩
  · exact LocalAt.marked (h.active false) hl (fun k => h.move (false,k)) (h.left_stationary j)
  refine site_permit hl ((h.active false).site j 63)
    (flat_ok (.inr rfl) (h.fit.half true) 0) (.inr ⟨mark_addr _ _ _ _ _,rfl,?_⟩)
  exact .inr (.inl ⟨mark_end _ _ _ _,rfl⟩)

lemma west (j : Site) : LocalAt M E B S (inFlight c t (true,j)) := by
  let F := flat .p (half t false)
  let G := mark (.work true) j c (half t true)
  change LocalAt M E B S (block F ++ block G)
  refine LocalAt.bond (LocalAt.flat (.inl rfl) (h.fit.half false) hl) ?_
    ⟨?_,h.west_change j⟩
  · exact LocalAt.marked (h.active true) hl (fun k => h.move (true,k)) (h.right_stationary j)
  refine site_permit hl (flat_ok (.inl rfl) (h.fit.half false) 63)
    ((h.active true).site j 0) (.inr ⟨rfl,mark_addr _ _ _ _ _,?_⟩)
  exact .inr (.inr ⟨rfl,mark_start _ _ _ _⟩)

lemma localAt (p : Pos) : LocalAt M E B S (inFlight c t p) := by
  rcases p with ⟨_|_,j⟩
  · exact h.east hl j
  exact h.west hl j

end FlightClosed
end
end PU2.Sim
