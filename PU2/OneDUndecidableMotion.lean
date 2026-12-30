module

public import PU2.OneDUndecidableMarked

@[expose] public section


/-!
# Motion, editing and the two-site launch

Throughout this file the support can be restricted to arbitrary fixed
outside contexts. The congruences use only bona fide quadratic equations,
even at the two ends of each block.
-/
namespace PU2.Sim
open Function Register

variable {N : ℕ} {m : Mode} {i j : Site} {c c' : Control} {b b' : Board}

lemma mark_fit (hc : c.Bounded N) (hb : b.Fits N) (m : Mode) (i j : Site) :
    (mark m i c b j).Bounded N := by
  unfold mark
  split_ifs
  · exact plain_fit hb.pos _ _ (hb _)
  · exact ⟨hb _,hc⟩
  exact plain_fit hb.pos _ _ (hb _)

def single (i : Site) (b : Board) : Word := block (mark .ready i rest b)

def zeroBoard (g : Track) : Board := fun i => ⟨g i,0⟩

lemma zeroBoard_fit {g : Track} (hg : g.Fits N) : (zeroBoard g).Fits N :=
  fun i => ⟨hg i,lt_of_le_of_lt (Nat.zero_le _) (hg i)⟩

def canon (g : Track) : Word := single 0 (zeroBoard g)

@[simp] lemma single_length (i : Site) (b : Board) : (single i b).length = 64 := block_length _
@[simp] lemma canon_length (g : Track) : (canon g).length = 64 := block_length _

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
variable {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language}

namespace Stable

variable (h : Stable M E B S)
include h

lemma adjacent (hb : b.Fits E.N) (hc : c.Bounded E.N) (hm : m.Uses c) (ha : Adj i j) :
    S (block (mark m i c b)) ↔ S (block (mark m j c b)) := by
  rw [← mark_move m c b ha]
  apply h.patch ha
  rw [mark_at,mark_post ha.lt]
  exact ⟨⟨hb i,hc⟩,plain_fit hb.pos _ _ (hb j),plain_fit hb.pos _ _ (hb i),
    ⟨hb j,hc⟩,.move m _ _ ha c hm _ _⟩

lemma slide (hb : b.Fits E.N) (hc : c.Bounded E.N) (hm : m.Uses c) (i j : Site) :
    S (block (mark m i c b)) ↔ S (block (mark m j c b)) := by
  have f : ∀ a : Site, S (block (mark m 0 c b)) ↔ S (block (mark m a c b)) :=
    adj_induction Iff.rfl (fun _ _ ha ih => ih.trans (h.adjacent hb hc hm ha))
  exact (f i).symm.trans (f j)

lemma stationary (hb : b.Fits E.N) (hc : c.Bounded E.N) (hc' : c'.Bounded E.N)
    {z : Cell} (hz : z.Bounded E.N)
    (he : Unary E B ⟨i,m.flag,b i,c⟩ ⟨i,m.flag,z,c'⟩) :
    S (block (mark m i c b)) ↔ S (block (mark m i c' (update b i z))) := by
  rw [← mark_update]
  rcases Adj.either i with ⟨j,ha⟩|⟨j,ha⟩
  · rw [← patch_first (F := mark m i c b) ha]
    apply h.patch ha
    have hj := mark_fit hc hb m i j
    have ea : Adj i (mark m i c b j).j := by simpa only [mark_addr] using ha
    rw [mark_at]
    exact ⟨⟨hb i,hc⟩,hj,⟨hz,hc'⟩,hj,.first ea he⟩
  · rw [← patch_second (F := mark m i c b) j i]
    apply h.patch ha
    have hj := mark_fit hc hb m i j
    have ea : Adj (mark m i c b j).j i := by simpa only [mark_addr] using ha
    rw [mark_at]
    exact ⟨hj,⟨hb i,hc⟩,hj,⟨hz,hc'⟩,.second ea he⟩

lemma single_slide (hb : b.Fits E.N) (i j : Site) : S (single i b) ↔ S (single j b) :=
  h.slide hb (rest_fit hb.pos) (m := .ready) (fun _ => rfl) i j

lemma edit (hb : b.Fits E.N) (i : Site) {z : Cell} (hz : z.Bounded E.N) (he : (b i).d=z.d) :
    S (single 0 b) ↔ S (single 0 (update b i z)) := by
  refine (h.single_slide hb 0 i).trans (Iff.trans ?_ (h.single_slide (hb.update i hz) i 0))
  apply h.stationary hb (rest_fit hb.pos) (rest_fit hb.pos) hz
  have hh : z = ⟨(b i).d,z.p⟩ := by rw [he]
  rw [hh]
  exact .edit i _ _ _

lemma rewrite_proposals (hb : b.Fits E.N) (hb' : b'.Fits E.N)
    (he : b.track = b'.track) : S (single 0 b) ↔ S (single 0 b') := by
  let mid (l : List Site) : Board := fun i => if i ∈ l then b' i else b i
  have ok (l : List Site) : (mid l).Fits E.N := by
    intro i
    unfold mid;split
    · exact hb' i
    exact hb i
  have step (l : List Site) : S (single 0 b) ↔ S (single 0 (mid l)) := by
    induction l with
    | nil => simp [mid]
    | cons i l ih =>
      have e : mid (i::l) = update (mid l) i (b' i) := by
        funext j
        by_cases hj : j=i
        · subst j;simp [mid]
        simp [mid,hj]
      rw [e]
      refine ih.trans (h.edit (ok l) i (hb' _) ?_)
      unfold mid
      split
      · rfl
      exact congrFun he i
  simpa [mid] using step Finset.univ.toList

lemma canonical (hb : b.Fits E.N) (i : Site) : S (single i b) ↔ S (canon b.track) :=
  (h.single_slide hb i 0).trans (h.rewrite_proposals hb (zeroBoard_fit hb.track) rfl)

end Stable

def half (t : Tape) (s : Bool) : Board := fun i => t (s,i)

lemma Tape.Bounded.half {t : Tape} (ht : t.Bounded N) (s : Bool) :
    (Sim.half t s).Fits N := fun i => ht (s,i)

def inFlight (c : Control) (t : Tape) (p : Pos) : Word :=
  if p.1 then block (flat .p (half t false)) ++ block (mark (.work true) p.2 c (half t true))
  else block (mark (.work false) p.2 c (half t false)) ++ block (flat .q (half t true))

@[simp] lemma flight_len (c : Control) (t : Tape) (p : Pos) :
    (inFlight c t p).length = 128 := by unfold inFlight;split <;> simp

def dock (t : Tape) : Word := single 63 (half t false) ++ single 0 (half t true)

def landing (c : Control) (t : Tape) := inFlight c t center

lemma convert_last (m n : Mode) (c c' : Control) (b : Board) (he : m.before=n.before) :
    update (mark m 63 c b) 63 ⟨63,n.flag,b 63,c'⟩ = mark n 63 c' b := by
  rw [← mark_last,update_idem,he,mark_last]

namespace Stable

variable {t : Tape} (h : Stable M E B S)
include h

lemma launch (ht : t.Bounded E.N) (hv : Valid E B) :
    S (dock t) ↔ S (landing B.start t) := by
  have a := ht.half false
  have b := ht.half true
  let F := mark .ready 63 rest (half t false)
  let G := mark .ready 0 rest (half t true)
  have he : Edge E B (F 63) (G 0) ⟨63,.a,half t false 63,B.start⟩
      (plain 0 .q (half t true 0)) := by
    unfold F G;rw [mark_at,mark_at]
    exact ⟨⟨a _,rest_fit a.pos⟩,⟨b _,rest_fit b.pos⟩,⟨a _,hv.start⟩,
      plain_fit b.pos _ _ (b _),.launch _ _⟩
  have hh := h.bond he
  have e := convert_last .ready (.work false) rest B.start (half t false) rfl
  have f := unmark_first .ready rest (half t true)
  change update F 63 ⟨63,.a,_,_⟩ = _ at e
  change update G 0 (plain 0 .q _) = _ at f
  rw [e,f] at hh
  exact hh

lemma split (ht : t.Bounded E.N) (hc : c.Bounded E.N) (hs : (B.line c.pc).head = .finish) :
    S (landing c t) ↔ S (dock t) := by
  have a := ht.half false
  have b := ht.half true
  let F := mark (.work false) 63 c (half t false)
  let G := flat .q (half t true)
  have he : Edge E B (F 63) (G 0) (plain 63 .h (half t false 63))
      (plain 0 .h (half t true 0)) := by
    unfold F;rw [mark_at]
    exact ⟨⟨a _,hc⟩,plain_fit b.pos _ _ (b _),plain_fit a.pos _ _ (a _),
      plain_fit b.pos _ _ (b _),.split _ _ _ hs⟩
  have hh := h.bond he
  have e := convert_last (.work false) .ready c rest (half t false) rfl
  have f := mark_first .ready rest (half t true)
  change update F 63 (plain 63 .h _) = _ at e
  change update G 0 (plain 0 .h _) = _ at f
  rw [e,f] at hh
  exact hh

lemma cross (ht : t.Bounded E.N) (hc : c.Bounded E.N) :
    S (landing c t) ↔ S (inFlight c t (true,0)) := by
  have a := ht.half false
  have b := ht.half true
  let F := mark (.work false) 63 c (half t false)
  let G := flat .q (half t true)
  have he : Edge E B (F 63) (G 0) (plain 63 .p (half t false 63))
      ⟨0,.r,half t true 0,c⟩ := by
    unfold F;rw [mark_at]
    exact ⟨⟨a _,hc⟩,plain_fit b.pos _ _ (b _),plain_fit a.pos _ _ (a _),
      ⟨b _,hc⟩,.cross _ _ _⟩
  have hh := h.bond he
  have e := unmark_last (.work false) c (half t false)
  have f := mark_first (.work true) c (half t true)
  change update F 63 (plain 63 .p _) = _ at e
  change update G 0 ⟨0,.r,_,_⟩ = _ at f
  rw [e,f] at hh
  exact hh

end Stable
end PU2.Sim
