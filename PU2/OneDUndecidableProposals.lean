module

public import PU2.OneDUndecidableChecker

@[expose] public section


/-!
# Complete tests and complete transactions

Any two data tracks can be held fixed while auxiliary digits are chosen.
A deliberately invalid proposal tests for a ban, including a global halt.
A valid proposal implements a parent equation with either prescribed
endpoint, as long as the unused tails agree.
-/
namespace PU2.Sim
open Register
noncomputable section

def Track.Fits (N : ℕ) (g : Track) := ∀ i, g i < N

def Parallel (g h : Track) := ∀ i : Site, 10 ≤ i.val → g i = h i

lemma Parallel.symm {g h : Track} (e : Parallel g h) : Parallel h g := fun i hi => (e i hi).symm

def substitute (N : ℕ) (x : Letter) (g : Track) : Track :=
  fun i => if i.val < 10 then pack N x i else g i

lemma substitute_parallel (N : ℕ) (x : Letter) (g : Track) : Parallel g (substitute N x g) := by
  intro i hi
  rw [substitute,ite_eq_right (by omega : ¬ i.val < 10)]

lemma Rep.substitute {N : ℕ} {x : Letter} (hx : x.Bounded (N+1)) (g : Track) :
    Rep N (Sim.substitute N x g) x :=
  (pack_rep hx).transport fun i hi => by rw [Sim.substitute,ite_eq_left hi]

lemma Track.Fits.substitute {N : ℕ} (hn : 129 ≤ N) {g : Track} (hg : g.Fits N) (x : Letter) :
    (Sim.substitute N x g).Fits N := by
  intro i
  unfold Sim.substitute
  split
  · exact pack_lt hn _ _
  exact hg i

def Data (t : Tape) (g k : Track) := lane t false false = g ∧ lane t true false = k

def Prepared (N : ℕ) (g k : Track) (t : Tape) := t.Bounded N ∧ Data t g k

lemma Prepared.fits {N : ℕ} {g k : Track} {t : Tape} (h : Prepared N g k t) :
    g.Fits N ∧ k.Fits N := by
  obtain ⟨hb,rfl,rfl⟩ := h
  exact ⟨fun i => (hb (false,i)).1,fun i => (hb (true,i)).1⟩

def emptyTape (g k : Track) : Tape :=
  fun i => ⟨if i.1 then k i.2 else g i.2,0⟩

lemma prepare_empty {N : ℕ} {g k : Track} (hg : g.Fits N) (hk : k.Fits N) :
    Prepared N g k (emptyTape g k) := by
  have hp := lt_of_le_of_lt (Nat.zero_le _) (hg 0)
  refine ⟨?_,rfl,rfl⟩
  rintro ⟨_|_,j⟩
  · exact ⟨hg _,hp⟩
  exact ⟨hk _,hp⟩

variable {Q R : Type} {M : CPU Q R} {E : Env Q R} {B : ROM Q R}
  {x y u z : Letter} {g k g' k' : Track} {t : Tape}

lemma input_iff (hd : Data t g k) :
    Input (Q := Q) (R := R) ⟨E,B,t⟩ x y ↔ Rep E.N g x ∧ Rep E.N k y := by
  obtain ⟨rfl,rfl⟩ := hd
  rfl

lemma commit_matches {N : ℕ} {b : Bool} (ho : Rep N (lane t b true) x)
    (r : Rep N g x) (hp : Parallel (lane t b false) g) :
    lane (commit t) b false = g := by
  funext i
  rw [lane_commit]
  split
  · rename_i hi; exact (ho.payload hi).trans (r.payload hi).symm
  exact hp i (by omega)

/-- The source register required by the current instruction, if any. -/
def auxReg (M : CPU Q R) (q : Q) : Meta Q R → R
  | .ask _ (.pin j) => fromReg M q j
  | _ => M.input

lemma aux_correct {w : Window Q R} (s : Bool) (m : Meta Q R)
    (ha : w.atSlot (src s) = w.env.regs.val (auxReg M w.env.regs.q m)) : Needs M w s m := by
  cases m with
  | ask _ op => cases op <;> trivial
  | _ => trivial

variable [Fintype Q] [Fintype R]

def header (B : ROM Q R) (x : Letter) := (B.line x.c.pc).head.code

def old (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (x : Letter) :=
  E.regs.val (auxReg M E.regs.q (B.line x.c.pc).head)

/-- Five facts about the old state occupy positions 10 through 14 of
the left proposal. None is changed by a store instruction. -/
def withEvidence (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (x y : Letter)
    (payload : Track) (j : Site) : ℕ :=
  match j.val with
  | 10 => header B x
  | 11 => header B y
  | 12 => E.regs.val (M.probe E.regs.q)
  | 13 => old M E B x
  | 14 => old M E B y
  | _ => payload j

lemma evidence_small (h : Valid E B) (M : CPU Q R) (x y : Letter) {l : Track} (hl : l.Fits E.N) :
    Track.Fits E.N (withEvidence M E B x y l) := by
  have hv (j : R) : E.regs.val j < E.N := (Nat.lt_succ_self _).trans (h.regs j)
  have hh (x : Letter) : header B x < E.N :=
    (Meta.small _).trans_le h.large
  intro i
  unfold withEvidence
  split
  · exact hh x
  · exact hh y
  · exact hv _
  · exact hv _
  · exact hv _
  exact hl _

def preparedTape (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (x y : Letter)
    (g k l r : Track) : Tape
  | (false,i) => ⟨g i,withEvidence M E B x y l i⟩
  | (true,i) => ⟨k i,r i⟩

lemma prepared_valid (h : Valid E B) (M : CPU Q R) (x y : Letter) (hg : g.Fits E.N)
    (hk : k.Fits E.N) {l r : Track} (hl : l.Fits E.N) (hr : r.Fits E.N) :
    Prepared E.N g k (preparedTape M E B x y g k l r) := by
  refine ⟨?_,rfl,rfl⟩
  rintro ⟨_|_,i⟩
  · exact ⟨hg _,evidence_small h M x y hl i⟩
  exact ⟨hk _,hr _⟩

lemma prepared_evidence (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (x y : Letter)
    (g k l r : Track) :
    Evidence M ⟨E,B,preparedTape M E B x y g k l r⟩ x y :=
  ⟨rfl,⟨rfl,aux_correct _ _ rfl⟩,rfl,aux_correct _ _ rfl⟩

lemma prepared_output (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (x y : Letter)
    (g k : Track) {l r : Track} (hl : Rep E.N l u) (hr : Rep E.N r z) :
    Output ⟨E,B,preparedTape M E B x y g k l r⟩ u z := by
  refine ⟨hl.transport ?_,hr⟩
  intro i hi
  change l i = withEvidence M E B x y l i
  unfold withEvidence
  split <;> omega

variable [DecidableEq Q]

/-- Failure to find a rejection with *any* proposal implies that the
data encodes a permitted parent pair. -/
lemma Verifier.recognize (V : Verifier M B) (h : Valid E B) (hg : g.Fits E.N)
    (hk : k.Fits E.N) (ok : ∀ (t : Tape), Prepared E.N g k t → ¬Exec E B B.start t none) :
    ∃ x y, Rep E.N g x ∧ Rep E.N k y ∧ Permit M (E.up M) B x y := by
  have ex : ∃ x y, Rep E.N g x ∧ Rep E.N k y := by
    by_contra hn
    have a := prepare_empty hg hk
    apply ok _ a
    apply V.malformed h a.1
    intro x y ha
    exact hn ⟨x,y,(input_iff a.2).mp ha⟩
  obtain ⟨x,y,hx,hy⟩ := ex
  refine ⟨x,y,hx,hy,?_⟩
  by_contra hn
  let l : Track := fun _ => 64
  have hl : l.Fits E.N := fun _ => lt_of_lt_of_le (by decide : 64 < 129) h.size
  have a := prepared_valid h M x y hg hk hl hl
  apply ok _ a
  refine V.bad h a.1 ((input_iff a.2).mpr ⟨hx,hy⟩)
    (prepared_evidence M E B x y g k l l) ?_ hn
  intro u z ho
  have hz : 64 = z.j.val := (show Rep _ _ z from ho.2).addr
  omega

/-- Arbitrary compatible old and new encodings can be connected by a
single successful transaction. This also works when its target is banned. -/
lemma Verifier.realize (V : Verifier M B) (h : Valid E B)
    (he : Edge (E.up M) B x y u z)
    (hg : g.Fits E.N) (hk : k.Fits E.N)
    (hx : Rep E.N g x) (hy : Rep E.N k y)
    (hu : Rep E.N g' u) (hz : Rep E.N k' z) (hp : Parallel g g') (hq : Parallel k k') :
    ∃ t, Prepared E.N g k t ∧ Data (commit t) g' k' ∧
      Exec E B B.start t (some (commit t)) := by
  have a := prepared_valid h M x y hg hk (pack_lt h.size u) (pack_lt h.size z)
  have o := prepared_output M E B x y g k (pack_rep he.a') (pack_rep he.b')
  exact ⟨_,a,⟨commit_matches o.1 hu hp,commit_matches o.2 hz hq⟩,
    V.transact h a.1 ((input_iff a.2).mpr ⟨hx,hy⟩) o
      (prepared_evidence M E B x y g k _ _) he⟩

end
end PU2.Sim
