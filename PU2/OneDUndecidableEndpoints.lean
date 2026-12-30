module

public import PU2.OneDUndecidableTiling

@[expose] public section


/-!
# Gluing adjacent pieces

The exterior ports of every piece are pre and post. Only a single ready
piece can present an H to a neighbor. Thus an ordinary boundary either
does nothing or replaces precisely two adjacent singles by a pair.
-/
namespace PU2.Sim
open Register
noncomputable section

variable {w v l r : Word} {x y : Letter} {F G : Strip}

lemma get_front {α : Type} {a b r : List α} {x : α} (ha : 0 < a.length)
    (e : a++b=x::r) : ∃ t, a=x::t ∧ r=t++b := by
  cases a with
  | nil => simp at ha
  | cons y a =>
    simp only [List.cons_append,List.cons.injEq] at e
    exact ⟨a,by rw [e.1],e.2.symm⟩

lemma get_rear {α : Type} {a b l : List α} {x : α} (hb : 0 < b.length)
    (e : a++b=l++[x]) : ∃ t, b=t++[x] ∧ l=a++t := by
  have he : b.reverse++a.reverse=x::l.reverse := by
    simpa using congrArg List.reverse e
  obtain ⟨t,ht,hr⟩ := get_front (by simpa using hb) he
  exact ⟨t.reverse,by simpa using congrArg List.reverse ht,
    by simpa using congrArg List.reverse hr⟩

lemma block_front (h : block F ++ block G = x::r) : F 0 = x := by
  obtain ⟨_,hh,_⟩ := get_front (by simp) h
  exact (update_start hh).1

lemma block_rear (h : block F ++ block G = l++[x]) : G 63 = x := by
  obtain ⟨_,hh,_⟩ := get_rear (by simp) h
  exact (update_end hh).1

variable {Q R : Type} {M : CPU Q R} {E : Env Q R} {B : ROM Q R}

structure Front (E : Env Q R) (B : ROM Q R) (x : Letter) : Prop where
  ok : SiteOK E.N B x
  addr : x.j=0
  port : x.role.left=.pre

structure Rear (E : Env Q R) (B : ROM Q R) (x : Letter) : Prop where
  ok : SiteOK E.N B x
  addr : x.j=63
  port : x.role.right=.post

lemma Rear.permit (a : Rear E B x) (b : Front E B y) (hl : M.halt E.regs.q=false) :
    Permit M E B x y :=
  site_permit hl a.ok b.ok (.inr ⟨a.addr,b.addr,.inl ⟨a.port,b.port⟩⟩)

variable [Fintype Q] [Fintype R] [DecidableEq Q]
  {S : Language} {a b p q : Word}

lemma Piece.front (h : Piece E B w l) (e : w = x::r) :
    Front E B x ∧ (x.role=.h → ∃ (b : Board) (y : Letter),
      b.Fits E.N ∧ Rep E.N b.track y ∧ w = single 0 b ∧ l = [y]) := by
  cases h with
  | @ready b y i hb hr =>
    have he := (update_start (F := mark .ready i rest b) e).1
    subst x
    exact ⟨⟨(Range.ready B hb).site i _,mark_addr _ _ _ _ _,mark_start _ _ _ _⟩,
      fun hh => ⟨b,y,hb,hr,by rw [← (mark_identify (n := .ready) hh).1],rfl⟩⟩
  | @pair c t t' y z pos ht hc he hi =>
    rcases pos with ⟨_|_,j⟩
    · have hx := block_front (F := mark (.work false) j c (half t false))
        (G := flat .q (half t true)) e
      subst x
      refine ⟨⟨(Range.work false (ht.half false) hc he.good).site j _,
        mark_addr _ _ _ _ _,mark_start _ _ _ _⟩,?_⟩
      intro hh
      have := (mark_identify (n := .ready) hh).2
      contradiction
    have hx := block_front (F := flat .p (half t false))
      (G := mark (.work true) j c (half t true)) e
    subst x
    exact ⟨⟨flat_ok (.inl rfl) (ht.half false) _,rfl,rfl⟩,by intro;contradiction⟩

lemma Piece.rear (h : Piece E B w l) (e : w = v++[x]) :
    Rear E B x ∧ (x.role=.h → ∃ (b : Board) (y : Letter),
      b.Fits E.N ∧ Rep E.N b.track y ∧ w = single 63 b ∧ l = [y]) := by
  cases h with
  | @ready b y i hb hr =>
    have he := (update_end (F := mark .ready i rest b) e).1
    subst x
    exact ⟨⟨(Range.ready B hb).site i _,mark_addr _ _ _ _ _,mark_end _ _ _ _⟩,
      fun hh => ⟨b,y,hb,hr,by rw [← (mark_identify (n := .ready) hh).1],rfl⟩⟩
  | @pair c t t' y z pos ht hc he hi =>
    rcases pos with ⟨_|_,j⟩
    · have hx := block_rear (F := mark (.work false) j c (half t false))
        (G := flat .q (half t true)) e
      subst x
      exact ⟨⟨flat_ok (.inr rfl) (ht.half true) _,rfl,rfl⟩,by intro;contradiction⟩
    have hx := block_rear (F := flat .p (half t false))
      (G := mark (.work true) j c (half t true)) e
    subst x
    refine ⟨⟨(Range.work true (ht.half true) hc he.good).site j _,
      mark_addr _ _ _ _ _,mark_end _ _ _ _⟩,?_⟩
    intro hh
    have := (mark_identify (n := .ready) hh).2
    contradiction

lemma Tiling.front (h : Tiling E B w l) (e : w = x::r) : Front E B x := by
  cases h with
  | nil => contradiction
  | cons p _ =>
    obtain ⟨_,e',_⟩ := get_front p.length.2 e
    exact (p.front e').1

lemma Tiling.rear (h : Tiling E B w l) (e : w = v++[x]) : Rear E B x := by
  induction h generalizing v with
  | nil => simp at e
  | @cons w u a b p t ih =>
    by_cases hu : u=[]
    · subst u;rw [List.append_nil] at e
      exact (p.rear e).1
    obtain ⟨_,e',_⟩ := get_rear (List.length_pos_iff.mpr hu) e
    exact ih e'

variable (V : Verifier M B) (hv : Valid E B) (hl : M.halt E.regs.q=false)

include V hv in
lemma Piece.merge (hp : Stable M (E.up M) B S) (hw : Piece E B w p) (hv' : Piece E B v q)
    (hs : S (p++q)) (ex : w = l++[x]) (ey : v = y::r)
    {u z : Letter} (he : Swap E B x y u z) : expand E B S (l ++ u::z::r) := by
  obtain ⟨hx,hx'⟩ := hw.rear ex
  obtain ⟨_,hy'⟩ := hv'.front ey
  obtain ⟨hh,hk,_⟩ := (he.seam hx.addr).ordinary hx.port
  obtain ⟨a,j,ha,hj,rfl,rfl⟩ := hx' hh
  obtain ⟨b,k,hb,hrep,rfl,rfl⟩ := hy' hk
  have ex' := (update_end (F := mark .ready 63 rest a) ex).1
  have ey' := (update_start (F := mark .ready 0 rest b) ey).1
  rw [mark_at] at ex' ey'
  subst x y
  exact expand.join V hv hp ha hb hj hrep hs ex ey he

include V hv hl in
lemma Tiling.localAt (h : Tiling E B w p) (hp : Stable M (E.up M) B S) (hs : S p) :
    LocalAt M E B (expand E B S) w := by
  induction h generalizing S with
  | nil => exact LocalAt.nil
  | @cons a b p q f t ih =>
    apply LocalAt.append
    · exact (f.localAt V hv (hp.right q) hl hs).mono (fun _ ha => expand.right t ha)
    · exact (ih (hp.left p) hs).mono (fun _ hb => expand.left f.tiling hb)
    intro l x y r ex ey
    refine ⟨(f.rear ex).1.permit (t.front ey) hl,?_⟩
    intro u z he
    cases t with
    | nil => contradiction
    | @cons d g j k f' t' =>
      obtain ⟨r',ey',rfl⟩ := get_front f'.length.2 ey
      have hs' : S ((p++j)++k) := by simpa using hs
      have hk := Piece.merge V hv (hp.right k) f f' hs' ex ey' he
      simpa using expand.right (S := S) t' hk

include V hv hl in
theorem expand.stable (hp : Stable M (E.up M) B S) : Stable M E B (expand E B S) := by
  rintro w ⟨l,h,hs⟩
  exact h.localAt V hv hl hp hs

end
end PU2.Sim
