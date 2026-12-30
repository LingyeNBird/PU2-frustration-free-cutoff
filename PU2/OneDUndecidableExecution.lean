module

public import PU2.OneDUndecidableMotion

@[expose] public section


/-!
# Executing the ROM using context equations

All positions of a working head have equal support. At its target, one
instruction is implemented by a single quadratic equation or a ban.
Induction on a complete execution therefore applies even to an arbitrary
partially executed interval found in a long word.
-/
namespace PU2.Sim
open Function Register

variable {t : Tape} {b : Bool}

lemma half_write (t : Tape) (s : Bool) (j : Site) (d : ℕ) :
    half (t.write (s,j) d) s = update (half t s) j ⟨d,(t (s,j)).p⟩ := by
  funext i
  by_cases h : i=j
  · subst i;simp [half,Tape.write]
  simp [half,Tape.write,h]

lemma half_other (t : Tape) {s : Bool} (h : b ≠ s) (j : Site) (d : ℕ) :
    half (t.write (s,j) d) b = half t b := by
  funext i
  simp [half,Tape.write,h]

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
variable {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language} {c c' : Control}
  {g k g' k' : Track} {x y u z : Letter}

namespace Stable

variable (h : Stable M E B S)
include h

lemma left (l : Word) : Stable M E B (fun w => S (l ++ w)) := by
  simpa using h.inside l []

lemma right (r : Word) : Stable M E B (fun w => S (w ++ r)) := by
  simpa using h.inside [] r

lemma site {F : Strip} (hw : S (block F)) (i : Site) : SiteOK E.N B (F i) := by
  rcases Adj.either i with ⟨j,a⟩|⟨j,a⟩
  · obtain ⟨_,hx,_,hs,_,_,ho,_⟩ := h.internal hw a
    exact ⟨hx,hs,ho⟩
  obtain ⟨_,_,hx,_,hs,_,_,ho⟩ := h.internal hw a
  exact ⟨hx,hs,ho⟩

lemma transport (ht : t.Bounded E.N) (hc : c.Bounded E.N) (p : Pos) :
    S (landing c t) ↔ S (inFlight c t p) := by
  rcases p with ⟨_|_,j⟩
  · exact (h.right (block (flat .q (half t true)))).slide
      (ht.half false) hc (m := .work false) (by simp [Mode.Uses]) 63 j
  exact (h.cross ht hc).trans ((h.left (block (flat .p (half t false)))).slide
    (ht.half true) hc (m := .work true) (by simp [Mode.Uses]) 0 j)

lemma stuck (ht : t.Bounded E.N) (hc : c.Bounded E.N) (p : Pos)
    (he : (B.line c.pc).head = .trap) : ¬ S (inFlight c t p) := by
  intro hw
  have hl := (h.transport ht hc p).mpr hw
  have ok := (h.right (block (flat .q (half t true)))).site
    (F := mark (.work false) 63 c (half t false)) hl 63
  rw [mark_at] at ok
  exact ok.sound (.inl rfl) he

lemma tick (hv : Valid E B) (ht : t.Bounded E.N) (hc : c.Bounded E.N) {p : Pos}
    (hp : B.target c = p) {d : ℕ} (hf : B.fire E c (t p) = .tick c' d) :
    S (inFlight c t p) ↔ S (inFlight c' (t.write p d) p) := by
  obtain ⟨hc',hd⟩ := hv.tick (ht p) hf
  have hz : (Cell.mk d (t p).p).Bounded E.N := ⟨hd,(ht _).2⟩
  rcases p with ⟨_|_,j⟩
  · simp only [inFlight,Bool.false_eq_true,ite_false,half_write,
      half_other _ (by decide : true ≠ false)]
    exact (h.right _).stationary (ht.half false) hc hc' hz (.tick false j _ _ _ _ hp hf)
  simp only [inFlight,ite_true,half_write,half_other _ (by decide : false ≠ true)]
  exact (h.left _).stationary (ht.half true) hc hc' hz (.tick true j _ _ _ _ hp hf)

/-- Every intermediate working interval is equivalent to its normal
form. The false alternative records a forced zero amplitude. -/
lemma execution (hv : Valid E B) {out : Option Tape} (he : Exec E B c t out)
    (ht : t.Bounded E.N) (hc : c.Bounded E.N) (p : Pos) :
    S (inFlight c t p) ↔ ∃ t', out = some t' ∧ S (dock t') := by
  induction he generalizing p with
  | reject he =>
    have hn := h.stuck ht hc p ((ROM.reject_iff _ _).mp he)
    simp [hn]
  | split he =>
    rw [← h.transport ht hc p,h.split ht hc ((ROM.split_iff _ _).mp he)]
    simp
  | @step c t c' d out he _ ih =>
    obtain ⟨hc',hd⟩ := hv.tick (ht _) he
    rw [← h.transport ht hc p,h.transport ht hc (B.target c),h.tick hv ht hc rfl he]
    exact ih (ht.write _ hd) hc' _

lemma normalize (hv : Valid E B) (ht : t.Bounded E.N) (hc : c.Bounded E.N)
    {p : Pos} (hw : S (inFlight c t p)) :
    ∃ t' : Tape, t'.Bounded E.N ∧ S (dock t') := by
  obtain ⟨out,he⟩ := ROM.terminates hv.safe E c t
  obtain ⟨t',ho,hs⟩ := (h.execution hv he ht hc p).mp hw
  exact ⟨t',he.preserves hv ht _ ho,hs⟩

lemma pair_canon (ht : t.Bounded E.N) :
    S (dock t) ↔ S (canon (lane t false false) ++ canon (lane t true false)) :=
  ((h.right (single 0 (half t true))).canonical (ht.half false) 63).trans
    ((h.left _).canonical (ht.half true) 0)

lemma prepared (ht : Prepared E.N g k t) :
    S (dock t) ↔ S (canon g ++ canon k) := by
  obtain ⟨hb,rfl,rfl⟩ := ht
  exact h.pair_canon hb

lemma decode (V : Verifier M B) (hv : Valid E B)
    (hg : g.Fits E.N) (hk : k.Fits E.N) (hw : S (canon g ++ canon k)) :
    ∃ x y, Rep E.N g x ∧ Rep E.N k y ∧ Permit M (E.up M) B x y := by
  refine V.recognize hv hg hk ?_
  intro t ht he
  have hs := (h.launch ht.1 hv).mp ((h.prepared ht).mpr hw)
  obtain ⟨t',hf,_⟩ := (h.execution hv he ht.1 hv.start center).mp hs
  contradiction

lemma parent (V : Verifier M B) (hv : Valid E B) (he : Edge (E.up M) B x y u z)
    (hg : g.Fits E.N) (hk : k.Fits E.N)
    (hx : Rep E.N g x) (hy : Rep E.N k y)
    (hu : Rep E.N g' u) (hz : Rep E.N k' z) (hp : Parallel g g') (hq : Parallel k k') :
    S (canon g ++ canon k) ↔ S (canon g' ++ canon k') := by
  obtain ⟨t,ht,hd,hr⟩ := V.realize hv he hg hk hx hy hu hz hp hq
  have ht' : Prepared E.N g' k' (commit t) := ⟨hr.preserves hv ht.1 _ rfl,hd⟩
  have hf := h.execution hv hr ht.1 hv.start center
  rw [← h.prepared ht,h.launch ht.1 hv,← h.prepared ht']
  simpa only [landing,Option.some.injEq,exists_eq_left'] using hf

end Stable
end PU2.Sim
