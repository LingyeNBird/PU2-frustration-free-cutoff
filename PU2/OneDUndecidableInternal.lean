module

public import PU2.OneDUndecidableUpper

@[expose] public section


/-!
# Exhausting the equations inside one block

The local inverse analysis is needed for the lower bound. A marked block
can change internally only by sliding its unique head or by a stationary
step there, in either direction. Uniform passive intervals are inert.
-/
namespace PU2.Sim
open Function Register

variable {i j k : Site} {m n : Mode} {b : Board} {c : Control}

lemma Mode.injective : Injective Mode.flag := by
  intro m n h
  cases m with
  | ready =>
    cases n with
    | ready => rfl
    | work s => cases s <;> contradiction
  | work s =>
    cases n with
    | ready => cases s <;> contradiction
    | work u => cases s <;> cases u <;> first | rfl | contradiction

lemma Mode.no_before (m : Mode) : ¬Head m.before := by
  rintro ⟨n,e⟩
  have h := m.blank.1
  rw [e,n.active,not_not] at h
  subst n
  cases m with
  | ready => contradiction
  | work s => cases s <;> contradiction

lemma Mode.no_after (m : Mode) : ¬Head m.after := by
  rintro ⟨n,e⟩
  have h := m.blank.2.1
  rw [e,n.active,not_not] at h
  subst n
  cases m with
  | ready => contradiction
  | work s => cases s <;> contradiction

lemma mark_identify (h : (mark m k c b i).role=n.flag) : i=k ∧ m=n := by
  rcases lt_trichotomy i.val k.val with e|e|e
  · rw [mark_pre e] at h;exact False.elim (m.no_before ⟨n,h⟩)
  · have he := Fin.ext e
    subst i;rw [mark_at] at h;exact ⟨rfl,Mode.injective h⟩
  rw [mark_post e] at h;exact False.elim (m.no_after ⟨n,h⟩)

lemma mark_back (m : Mode) (c : Control) (b : Board) (h : Adj i j) :
    patch (mark m j c b) i j ⟨i,m.flag,b i,c⟩ (plain j m.after (b j)) =
      mark m i c b := by
  funext a
  by_cases e : a=i
  · subst a
    rw [patch,update_of_ne h.ne,update_self,mark_at]
  by_cases f : a=j
  · subst a;rw [patch,update_self,mark_post h.lt]
  rw [patch,update_of_ne f,update_of_ne e]
  exact (congrFun (mark_move m c b h) a |>.symm).trans
    (by rw [patch,update_of_ne f,update_of_ne e])

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language}
  {x y u v : Letter}

def Point (E : Env Q R) (B : ROM Q R) (x u : Letter) :=
  Unary E B x u ∨ Unary E B u x

lemma Point.frame (h : Point E B x u) : x.j=u.j ∧ x.role=u.role := by
  rcases h with h|h
  · exact h.frame
  exact ⟨h.frame.1.symm,h.frame.2.symm⟩

lemma Point.head (h : Point E B x u) : Head x.role := by
  have ha : x.role = .h ∨ x.role.active := by
    rcases h with h|h
    · exact h.head
    rw [← h.frame.2]
    exact h.head
  rcases ha with he|he|he
  · exact ⟨.ready,he⟩
  · exact ⟨.work false,he⟩
  exact ⟨.work true,he⟩

lemma Point.data (h : Point E B x u) (hx : x.role = .h) : x.z.d = u.z.d := by
  have hu := h.frame.2.symm.trans hx
  rcases h with h|h
  · cases h with
    | edit => rfl
    | tick s => cases s <;> contradiction
  cases h with
  | edit => rfl
  | tick s => cases s <;> contradiction

lemma Point.rest (h : Point E B x u) (hx : x.role = .h) : u.c = rest := by
  have hu := h.frame.2.symm.trans hx
  rcases h with h|h
  · cases h with
    | edit => rfl
    | tick s => cases s <;> contradiction
  cases h with
  | edit => rfl
  | tick s => cases s <;> contradiction

/-- Local changes are described relative to the original two cells. -/
lemma Swap.internal (h : Swap E B x y u v) (a : Adj x.j y.j) :
    (Point E B x u ∧ v=y) ∨ (Point E B y v ∧ u=x) ∨
    (∃ m : Mode, x.role = m.flag ∧ u = plain x.j m.before x.z ∧
      v = ⟨y.j,m.flag,y.z,x.c⟩) ∨
    (∃ m : Mode, y.role = m.flag ∧ u = ⟨x.j,m.flag,x.z,y.c⟩ ∧
      v = plain y.j m.after y.z) := by
  have hn : ¬Adj 63 0 := by unfold Adj;decide
  rcases h with h|h
  · cases h.step with
    | first _ hu => exact .inl ⟨.inl (by assumption),rfl⟩
    | second _ h => exact .inr (.inl ⟨.inl h,rfl⟩)
    | move m => exact .inr (.inr (.inl ⟨m,rfl,rfl,rfl⟩))
    | cross | launch | split => exact False.elim (hn a)
  cases h.step with
  | first _ hu => exact .inl ⟨.inr (by assumption),rfl⟩
  | second _ h => exact .inr (.inl ⟨.inr h,rfl⟩)
  | move m => exact .inr (.inr (.inr ⟨m,rfl,rfl,rfl⟩))
  | cross | launch | split => exact False.elim (hn a)

lemma Swap.touches (h : Swap E B x y u v) (a : Adj x.j y.j) :
    Head x.role ∨ Head y.role := by
  rcases h.internal a with ⟨e,_⟩|⟨e,_⟩|⟨m,e,_⟩|⟨m,e,_⟩
  · exact .inl e.head
  · exact .inr e.head
  · exact .inl ⟨m,e⟩
  exact .inr ⟨m,e⟩

lemma LocalAt.flat {s : Role} (ha : PlainRole s) (hb : b.Fits E.N)
    (hl : M.halt E.regs.q = false) : LocalAt M E B S (Sim.block (Sim.flat s b)) := by
  apply LocalAt.block
  intro i j hij
  refine ⟨flat_internal ha hb hl hij,?_⟩
  intro u v he
  have hn : ¬ Head s := by
    rcases ha with rfl|rfl
    · exact Mode.no_before .ready
    exact Mode.no_after .ready
  exact False.elim ((he.touches hij).elim hn hn)

def PointClosed (E : Env Q R) (B : ROM Q R) (S : Language)
    (m : Mode) (k : Site) (c : Control) (b : Board) :=
  ∀ (c' : Control) (z : Cell), c'.Bounded E.N → z.Bounded E.N →
    Point E B ⟨k,m.flag,b k,c⟩ ⟨k,m.flag,z,c'⟩ →
    S (block (mark m k c' (update b k z)))

lemma PointClosed.apply (h : PointClosed E B S m k c b)
    (e : Point E B (mark m k c b i) u) (hb : u.Bounded E.N) :
    S (block (update (mark m k c b) i u)) := by
  obtain ⟨n,hn⟩ := e.head
  obtain ⟨rfl,rfl⟩ := mark_identify hn
  rw [mark_at] at e
  have hu : u = ⟨i,m.flag,u.z,u.c⟩ := by
    have hj : i = u.j := e.frame.1
    have hr : m.flag = u.role := e.frame.2
    rw [hj,hr]
  have he := h u.c u.z hb.2 hb.1 (by rw [← hu];exact e)
  rw [hu,mark_update]
  exact he

lemma LocalAt.marked (hr : Range E.N B m c b) (hl : M.halt E.regs.q = false)
    (move : ∀ j, S (Sim.block (mark m j c b))) (stationary : PointClosed E B S m k c b) :
    LocalAt M E B S (Sim.block (mark m k c b)) := by
  apply LocalAt.block
  intro i j a
  refine ⟨hr.permit hl k a,?_⟩
  intro u v he
  have ha : Adj (mark m k c b i).j (mark m k c b j).j := by simpa only [mark_addr] using a
  rcases he.internal ha with ⟨p,rfl⟩|⟨p,rfl⟩|⟨n,p,rfl,rfl⟩|⟨n,p,rfl,rfl⟩
  · rw [patch_first a];exact stationary.apply p he.bound.1
  · rw [patch_second];exact stationary.apply p he.bound.2
  · obtain ⟨rfl,rfl⟩ := mark_identify p
    simp only [mark_addr,mark_cell,mark_at,mark_move _ _ _ a]
    exact move j
  obtain ⟨rfl,rfl⟩ := mark_identify p
  simp only [mark_addr,mark_cell,mark_at,mark_back _ _ _ a]
  exact move i

lemma LocalAt.ready (hb : b.Fits E.N) (hl : M.halt E.regs.q = false) (i : Site)
    (h : ∀ (b' : Board), b'.Fits E.N → b.track = b'.track →
      ∀ j, S (single j b')) : LocalAt M E B S (single i b) := by
  apply LocalAt.marked (Range.ready B hb) hl (h b hb rfl)
  intro c' z _ hz e
  have hc : c'=rest := e.rest rfl
  subst c'
  refine h _ (hb.update i hz) ?_ i
  funext j
  by_cases hj : j=i
  · subst j;unfold Board.track;rw [update_self];exact e.data rfl
  exact congrArg Cell.d (update_of_ne hj z b).symm

end PU2.Sim
