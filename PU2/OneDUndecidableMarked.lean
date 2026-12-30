module

public import PU2.OneDUndecidableBlocks

@[expose] public section


/-!
# The five shapes of a full block

A uniform P or Q block contains no head. In a marked block the mode
specifies the symbols on either side of the unique head. All three
marked shapes share the same slide and update formulas.
-/
namespace PU2.Sim
open Function Register

def Board.Fits (N : ℕ) (b : Board) := ∀ i, (b i).Bounded N

def Board.track (b : Board) : Track := fun i => (b i).d

def flat (k : Role) (b : Board) : Strip := fun j => plain j k (b j)

def mark (m : Mode) (i : Site) (c : Control) (b : Board) : Strip :=
  fun j => if j.val < i.val then plain j m.before (b j)
    else if i = j then ⟨j,m.flag,b j,c⟩ else plain j m.after (b j)

variable {N : ℕ} {i j k : Site} {m : Mode} {b : Board} {c : Control} {z : Cell}

lemma Adj.ne (h : Adj i j) : i ≠ j := by intro e;subst j;unfold Adj at h;omega
lemma Adj.lt (h : Adj i j) : i.val < j.val := by unfold Adj at h;omega

lemma Adj.either (i : Site) : (∃ j, Adj i j) ∨ (∃ j, Adj j i) := by
  by_cases h : i.val+1 < 64
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  exact .inr ⟨⟨i.val-1,by omega⟩,by unfold Adj;dsimp;omega⟩

lemma adj_induction {P : Site → Prop} (hz : P 0) (hs : ∀ i j, Adj i j → P i → P j) :
    ∀ i, P i := by
  rintro ⟨i,h⟩
  induction i with
  | zero => exact hz
  | succ i ih => exact hs ⟨i,by omega⟩ _ rfl (ih (by omega))

lemma rest_fit (h : 0 < N) : rest.Bounded N := ⟨h,h⟩

lemma plain_fit (h : 0 < N) (i : Site) (k : Role) (hz : z.Bounded N) :
    (plain i k z).Bounded N := ⟨hz,rest_fit h⟩

lemma Board.Fits.pos (h : b.Fits N) : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (h 0).1

lemma Board.Fits.track (h : b.Fits N) : b.track.Fits N := fun i => (h i).1

lemma Board.Fits.update (h : b.Fits N) (i : Site) (hz : z.Bounded N) :
    Board.Fits N (Function.update b i z) := by
  intro j
  by_cases e : j=i
  · subst j;rw [update_self];exact hz
  rw [update_of_ne e]
  exact h j

@[simp] lemma mark_at (m : Mode) (i : Site) (c : Control) (b : Board) :
    mark m i c b i = ⟨i,m.flag,b i,c⟩ := by simp [mark]

lemma mark_pre (h : j.val < i.val) (m : Mode) (c : Control) (b : Board) :
    mark m i c b j = plain j m.before (b j) := by simp [mark,h]

lemma mark_post (h : i.val < j.val) (m : Mode) (c : Control) (b : Board) :
    mark m i c b j = plain j m.after (b j) := by
  simp [mark,not_lt_of_ge h.le,show i ≠ j by intro e;subst j;omega]

@[simp] lemma mark_addr (m : Mode) (i : Site) (c : Control) (b : Board) (j : Site) :
    (mark m i c b j).j = j := by unfold mark;split_ifs <;> rfl

@[simp] lemma mark_cell (m : Mode) (i : Site) (c : Control) (b : Board) (j : Site) :
    (mark m i c b j).z = b j := by unfold mark;split_ifs <;> rfl

lemma mark_start (m : Mode) (i : Site) (c : Control) (b : Board) :
    (mark m i c b 0).role.left = m.flag.left := by
  by_cases h : i=0
  · subst i;rw [mark_at]
  rw [mark_pre (by have : i.val ≠ 0 := fun e => h (Fin.ext e);change 0 < i.val;omega)]
  exact m.glue.2.1

lemma mark_end (m : Mode) (i : Site) (c : Control) (b : Board) :
    (mark m i c b 63).role.right = m.flag.right := by
  by_cases h : i=63
  · subst i;rw [mark_at]
  rw [mark_post (by have : i.val ≠ 63 := fun e => h (Fin.ext e);change i.val < 63;omega)]
  exact m.glue.2.2.2

lemma mark_move (m : Mode) (c : Control) (b : Board) (h : Adj i j) :
    patch (mark m i c b) i j (plain i m.before (b i)) ⟨j,m.flag,b j,c⟩ =
      mark m j c b := by
  funext a
  by_cases e : a=i
  · subst a
    rw [patch,update_of_ne h.ne,update_self,mark_pre h.lt]
  by_cases f : a=j
  · subst a;rw [patch,update_self,mark_at]
  rw [patch,update_of_ne f,update_of_ne e]
  have hi : a.val ≠ i.val := fun hh => e (Fin.ext hh)
  have hj : a.val ≠ j.val := fun hh => f (Fin.ext hh)
  unfold Adj at h
  by_cases ha : a.val < i.val
  · rw [mark_pre ha,mark_pre (by omega)]
  rw [mark_post (by omega),mark_post (by omega)]

lemma mark_update (m : Mode) (i : Site) (c c' : Control) (b : Board) (z : Cell) :
    update (mark m i c b) i ⟨i,m.flag,z,c'⟩ = mark m i c' (update b i z) := by
  funext j
  by_cases h : j=i
  · subst j;rw [update_self,mark_at,update_self]
  simp [mark,h,Ne.symm h]

lemma mark_last (m : Mode) (c : Control) (b : Board) :
    update (flat m.before b) 63 ⟨63,m.flag,b 63,c⟩ = mark m 63 c b := by
  funext i
  by_cases e : i=63
  · subst i;rw [update_self,mark_at]
  have hn : i.val ≠ 63 := fun he => e (Fin.ext he)
  rw [update_of_ne e,mark_pre (by change i.val < 63;omega)]
  rfl

lemma mark_first (m : Mode) (c : Control) (b : Board) :
    update (flat m.after b) 0 ⟨0,m.flag,b 0,c⟩ = mark m 0 c b := by
  funext i
  by_cases e : i=0
  · subst i;rw [update_self,mark_at]
  have hn : i.val ≠ 0 := fun he => e (Fin.ext he)
  rw [update_of_ne e,mark_post (by change 0 < i.val;omega)]
  rfl

lemma unmark_last (m : Mode) (c : Control) (b : Board) :
    update (mark m 63 c b) 63 (plain 63 m.before (b 63)) = flat m.before b := by
  rw [← mark_last,update_idem]
  exact update_eq_self _ _

lemma unmark_first (m : Mode) (c : Control) (b : Board) :
    update (mark m 0 c b) 0 (plain 0 m.after (b 0)) = flat m.after b := by
  rw [← mark_first,update_idem]
  exact update_eq_self _ _

lemma patch_first {F : Strip} (ha : Adj i j) (x : Letter) :
    patch F i j x (F j) = update F i x := by
  unfold patch
  have h : F j = update F i x j := (update_of_ne ha.ne.symm _ _).symm
  exact (congrArg (update (update F i x) j) h).trans (update_eq_self _ _)

lemma patch_second {F : Strip} (i j : Site) (y : Letter) :
    patch F i j (F i) y = update F j y := by rw [patch,update_eq_self]

variable {Q R : Type} {M : CPU Q R} {E : Env Q R} {B : ROM Q R}

structure SiteOK (N : ℕ) (B : ROM Q R) (x : Letter) : Prop where
  fit : x.Bounded N
  sane : Sane x
  sound : Sound B x

lemma site_permit {x y : Letter} (h : M.halt E.regs.q = false)
    (a : SiteOK E.N B x) (b : SiteOK E.N B y) (s : Shape x y) :
    Permit M E B x y := ⟨h,a.fit,b.fit,a.sane,b.sane,s,a.sound,b.sound⟩

lemma plain_ok {k : Role} (hp : 0 < N) (hz : z.Bounded N) (ha : ¬k.active)
    (hd : i=0 → k ≠ .d) (he : i=63 → k ≠ .e) :
    SiteOK N B (plain i k z) :=
  ⟨plain_fit hp i k hz,⟨fun _ => rfl,hd,he⟩,fun h => False.elim (ha h)⟩

def PlainRole (k : Role) := k = .p ∨ k = .q

lemma flat_ok {k : Role} (hk : PlainRole k) (hb : b.Fits N) (j : Site) :
    SiteOK N B (flat k b j) := by
  apply plain_ok hb.pos (hb j) <;> rcases hk with rfl|rfl <;> simp [Role.active]

lemma flat_internal {k : Role} (hk : PlainRole k) (hb : b.Fits E.N)
    (h : M.halt E.regs.q = false) (hij : Adj i j) :
    Permit M E B (flat k b i) (flat k b j) := by
  refine site_permit h (flat_ok hk hb i) (flat_ok hk hb j) (.inl ⟨hij,?_⟩)
  rcases hk with rfl|rfl <;> rfl

structure Range (N : ℕ) (B : ROM Q R) (m : Mode) (c : Control) (b : Board) : Prop where
  board : b.Fits N
  ctrl : c.Bounded N
  uses : m.Uses c
  sound : m ≠ .ready → (B.line c.pc).head ≠ .trap

lemma Range.ready (B : ROM Q R) (hb : b.Fits N) : Range N B .ready rest b :=
  ⟨hb,rest_fit hb.pos,fun _ => rfl,fun h => False.elim (h rfl)⟩

lemma Range.work (s : Bool) (hb : b.Fits N) (hc : c.Bounded N)
    (h : (B.line c.pc).head ≠ .trap) : Range N B (.work s) c b :=
  ⟨hb,hc,by simp [Mode.Uses],fun _ => h⟩

lemma Range.site (h : Range N B m c b) (i j : Site) :
    SiteOK N B (mark m i c b j) := by
  rcases lt_trichotomy j.val i.val with he|he|he
  · rw [mark_pre he]
    refine plain_ok h.board.pos (h.board _) m.blank.1 (fun _ => m.blank.2.2.1) ?_
    intro e;subst j;change 63 < i.val at he;omega
  · obtain rfl := Fin.ext he
    rw [mark_at]
    have hp : ¬ m.flag.active → c=rest := by
      rw [m.active,not_not];exact h.uses
    refine ⟨⟨h.board _,h.ctrl⟩,⟨hp,?_,?_⟩,fun hh => h.sound (m.active.mp hh)⟩ <;>
      cases m with
      | ready => simp [Mode.flag]
      | work s => cases s <;> simp [Mode.flag,working]
  rw [mark_post he]
  refine plain_ok h.board.pos (h.board _) m.blank.2.1 ?_ (fun _ => m.blank.2.2.2)
  intro e;subst j;change i.val < 0 at he;omega

lemma mark_glue (m : Mode) (k : Site) (c : Control) (b : Board) (h : Adj i j) :
    (mark m k c b i).role.right = (mark m k c b j).role.left := by
  unfold Adj at h
  obtain ⟨a,d,e,f⟩ := m.glue
  rcases lt_trichotomy i.val k.val with hi|hi|hi
  · rw [mark_pre hi]
    by_cases he : j=k
    · subst j;rw [mark_at];exact a.symm.trans d
    have hn : j.val ≠ k.val := fun hh => he (Fin.ext hh)
    rw [mark_pre (by omega)];exact a.symm
  · obtain rfl := Fin.ext hi
    rw [mark_at,mark_post (by omega)]
    exact f.symm.trans e.symm
  rw [mark_post hi,mark_post (by omega)]
  exact e.symm

lemma Range.permit (hr : Range E.N B m c b) (h : M.halt E.regs.q = false)
    (k : Site) (ha : Adj i j) :
    Permit M E B (mark m k c b i) (mark m k c b j) :=
  site_permit h (hr.site _ _) (hr.site _ _)
    (.inl ⟨by simpa only [mark_addr] using ha,mark_glue _ _ _ _ ha⟩)

end PU2.Sim
