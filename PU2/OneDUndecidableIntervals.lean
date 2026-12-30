module

public import PU2.OneDUndecidableShapes
public import PU2.OneDUndecidableProjection

@[expose] public section


/-!
# Entry and exit ports for complete intervals

A word can start in the middle of a transaction. At most 63 symbols
are lost in finding address zero. If the next block is the second half
of a transaction, exactly one more full block is discarded.
-/
namespace PU2.Sim
open Register

def enter (F : Strip) := (F 0).role.left
def leave (F : Strip) := (F 63).role.right

def Begin (w : Word) := ∀ x r, w = x::r → x.j = 0 ∧ x.role.left = .pre

variable {F G : Strip} {w v : Word}

lemma Begin.addr (h : Begin w) : Initial 0 w := fun x r e => (h x r e).1

@[simp] lemma enter_mark (m : Mode) (i : Site) (c : Control) (b : Board) :
    enter (mark m i c b) = m.flag.left := mark_start _ _ _ _

@[simp] lemma leave_mark (m : Mode) (i : Site) (c : Control) (b : Board) :
    leave (mark m i c b) = m.flag.right := mark_end _ _ _ _

lemma focus_first (F : Strip) (v : Word) : ∃ r, block F ++ v = F 0::r := by
  obtain ⟨_,r,_,e⟩ := join_split F F
  exact ⟨r++v,by rw [e];rfl⟩

lemma begin_iff (h : (F 0).j=0) : Begin (block F ++ v) ↔ enter F = .pre := by
  obtain ⟨r,e⟩ := focus_first F v
  simp [Begin,e,h,enter]

lemma block_exists (w : Word) (hw : w.length = 64) : ∃ F, w = block F := by
  let F : Strip := fun i => w[i.val]'(by omega)
  refine ⟨F,?_⟩
  apply List.ext_getElem
  · simp [hw]
  intro i hi _
  exact (block_get F ⟨i,by omega⟩).symm

lemma front (w : Word) (hw : 64 ≤ w.length) : ∃ F r, w = block F ++ r := by
  obtain ⟨F,hF⟩ := block_exists (w.take 64) (by rw [List.length_take,min_eq_left hw])
  exact ⟨F,w.drop 64,by rw [← hF,List.take_append_drop]⟩

lemma Form.leaves (f : Form F) (he : enter F ≠ .pre) : leave F = .post := by
  cases f with
  | uniform k hk e =>
    rw [e] at he ⊢
    rcases hk with rfl|rfl
    · exact False.elim (he rfl)
    rfl
  | marked m i _ e =>
    rw [e,enter_mark] at he
    rw [e,leave_mark]
    cases m with
    | ready => exact False.elim (he rfl)
    | work s => cases s;exact False.elim (he rfl);rfl

lemma Form.entry (f : Form F) (he : enter F = .pre) :
    (∃ i b, F = mark .ready i rest b) ∨
    (∃ i c b, F = mark (.work false) i c b) ∨ (∃ b, F = flat .p b) := by
  cases f with
  | uniform k hk e =>
    rw [e] at he
    rcases hk with rfl|rfl
    · exact .inr (.inr ⟨_,e⟩)
    contradiction
  | marked m i hc e =>
    rw [e,enter_mark] at he
    cases m with
    | ready =>
      rw [hc rfl] at e
      exact .inl ⟨_,_,e⟩
    | work s =>
      cases s
      · exact .inr (.inl ⟨_,_,_,e⟩)
      contradiction

lemma Form.post (f : Form F) (he : enter F = .post) : ∃ b, F = flat .q b := by
  cases f with
  | uniform k hk e =>
    rw [e] at he
    rcases hk with rfl|rfl
    · contradiction
    exact ⟨_,e⟩
  | marked m i _ e =>
    rw [e,enter_mark] at he
    cases m with
    | ready => contradiction
    | work s => cases s <;> contradiction

lemma Form.west (f : Form F) (he : enter F = .west) :
    ∃ i c b, F = mark (.work true) i c b := by
  cases f with
  | uniform k hk e =>
    rw [e] at he
    rcases hk with rfl|rfl <;> contradiction
  | marked m i _ e =>
    rw [e,enter_mark] at he
    cases m with
    | ready => contradiction
    | work s =>
      cases s
      · contradiction
      exact ⟨_,_,_,e⟩

lemma post_pre {s : Port} (h : join .post s) : s=.pre := by simpa [join] using h
lemma east_post {s : Port} (h : join .east s) : s=.post := by simpa [join] using h
lemma pre_west {s : Port} (h : join .pre s) : s=.west := by simpa [join] using h

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language}

namespace Stable

variable (h : Stable M E B S)
include h

lemma first_block (hw : S (block F ++ v)) (hi : Initial 0 (block F ++ v)) : Full F := by
  obtain ⟨r,e⟩ := focus_first F v
  exact (h.right v).full hw (hi _ r e)

lemma border (hw : S (block F ++ v)) (hf : Full F) :
    ∀ x r, v=x::r → x.j=0 ∧ join (leave F) x.role.left := by
  intro x r e
  obtain ⟨l,_,a,_⟩ := join_split F F
  have eq : block F ++ v = l ++ F 63::x::r := by simp [a,e]
  exact shape_join (h _ hw l _ _ r eq).1.2.2.2.2.2.1 (hf.addr 63)

lemma successor (hw : S (block F ++ v)) (hf : Full F) (he : leave F = .post) :
    Begin v := by
  intro x r e
  obtain ⟨a,b⟩ := h.border hw hf x r e
  rw [he] at b
  exact ⟨a,post_pre b⟩

lemma align (hw : S w) (hl : 127 ≤ w.length) :
    ∃ l r, w=l++r ∧ l.length ≤ 127 ∧ Begin r := by
  obtain ⟨l,t,rfl,hh,hi⟩ := h.align_aux hw (by omega)
  rw [List.length_append] at hl
  obtain ⟨F,r,rfl⟩ := front t (by omega)
  have hf := (h.left l).first_block hw hi
  by_cases e : enter F = .pre
  · exact ⟨l,_,rfl,by omega,(begin_iff (hf.addr 0)).mpr e⟩
  exact ⟨l++block F,r,by rw [List.append_assoc],by simp;omega,
    (h.left l).successor hw hf (hf.classify.leaves e)⟩

lemma doubleBlock (hw : S (block F ++ (block G ++ v))) (hb : Begin (block F ++ (block G ++ v))) :
    Full F ∧ enter F = .pre ∧ Full G ∧ join (leave F) (enter G) := by
  have hf := h.first_block hw hb.addr
  have hb' := h.border hw hf
  obtain ⟨r,e⟩ := focus_first G v
  exact ⟨hf,(begin_iff (hf.addr 0)).mp hb,
    (h.left (block F)).first_block hw (fun x r e => (hb' x r e).1),(hb' _ r e).2⟩

lemma mark_bounds {m : Mode} {i : Site} {c : Control} {b : Board}
    (hw : S (block (mark m i c b))) : b.Fits E.N ∧ c.Bounded E.N := by
  refine ⟨fun j => ?_,?_⟩
  · have a := (h.site hw j).fit.1
    rwa [mark_cell] at a
  have a := (h.site hw i).fit
  rw [mark_at] at a
  exact a.2

lemma flat_bounds {k : Role} {b : Board} (hw : S (block (flat k b))) : b.Fits E.N :=
  fun j => (h.site hw j).fit.1

end Stable
end PU2.Sim
