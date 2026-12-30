module

public import PU2.OneDUndecidableEndpoints

@[expose] public section


/-!
# The two maximal collars

The left fragment is 63 D symbols followed by 64 Q symbols. The right
fragment is 64 P symbols followed by 63 E symbols. All their digits are
zero. The end address prohibitions are respected, and the attachment
seams cannot participate in any equation.
-/
namespace PU2.Sim
open Register

def dummy (k : Role) (i : Site) := plain i k ⟨0,0⟩

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language}
  {w v a b l r : Word} {x y u z : Letter}

structure Quiet (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (x y : Letter) : Prop where
  permit : Permit M E B x y
  inert : ∀ u z, ¬Swap E B x y u z

structure Rigid (M : CPU Q R) (E : Env Q R) (B : ROM Q R)
    (w : Word) (x y : Letter) : Prop where
  first : ∃ r, w=x::r
  last : ∃ l, w=l++[y]
  closed : LocalAt M E B (fun _ => False) w

namespace Rigid

lemma one (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (x : Letter) :
    Rigid M E B [x] x x := ⟨⟨[],rfl⟩,⟨[],rfl⟩,LocalAt.one x⟩

lemma start (h : Rigid M E B w x y) (e : w=z::r) : x=z := by
  obtain ⟨_,he⟩ := h.first
  exact (List.cons.inj (he.symm.trans e)).1

lemma stop (h : Rigid M E B w x y) (e : w=l++[z]) : y=z := by
  obtain ⟨p,he⟩ := h.last
  have eq : y::p.reverse = z::l.reverse := by
    simpa using congrArg List.reverse (he.symm.trans e)
  exact (List.cons.inj eq).1

lemma glue (h : Rigid M E B w x y) (g : Rigid M E B v u z) (e : Quiet M E B y u) :
    Rigid M E B (w++v) x z := by
  constructor
  · obtain ⟨r,hr⟩ := h.first
    exact ⟨r++v,by rw [hr];rfl⟩
  · obtain ⟨l,hl⟩ := g.last
    exact ⟨w++l,by rw [hl,List.append_assoc]⟩
  apply LocalAt.append h.closed g.closed
  intro l s t r hw hv
  obtain rfl := h.stop hw
  obtain rfl := g.start hv
  exact ⟨e.permit,fun _ _ he => e.inert _ _ he⟩

end Rigid

lemma rigid_run (i j : Site) (hij : i.val ≤ j.val) (f : Strip)
    (h : ∀ n m : Site, i.val ≤ n.val → m.val ≤ j.val → Adj n m → Quiet M E B (f n) (f m)) :
    ∃ w : Word, Rigid M E B w (f i) (f j) ∧ w.length+i.val=j.val+1 := by
  by_cases he : i=j
  · subst j
    exact ⟨_,Rigid.one _ _ _ _,by simp;omega⟩
  have hh : i.val ≠ j.val := fun e => he (Fin.ext e)
  let k : Site := ⟨i.val+1,by omega⟩
  have hk : k.val=i.val+1 := rfl
  obtain ⟨w,hw,hlen⟩ := rigid_run k j (by omega) f
    (fun n m hn hm a => h n m (by omega) hm a)
  exact ⟨_,(Rigid.one M E B (f i)).glue hw (h i k le_rfl (by omega) rfl),
    by simp only [List.length_append,List.length_cons,List.length_nil];omega⟩
termination_by j.val-i.val

omit [Fintype Q] [Fintype R] [DecidableEq Q] in
lemma dummy_ok {s : Role} {i : Site} (hp : 0 < E.N) (hs : ¬Head s)
    (hd : i=0 → s≠.d) (he : i=63 → s≠.e) : SiteOK E.N B (dummy s i) :=
  plain_ok hp ⟨hp,hp⟩ (nohead _ hs).2 hd he

lemma dummy_run (hp : 0 < E.N) (hl : M.halt E.regs.q=false)
    (B : ROM Q R) (s : Role) (hs : ¬Head s) (i j : Site) (hij : i.val ≤ j.val)
    (hd : i=0 → s≠.d) (he : j=63 → s≠.e) :
    ∃ w : Word, Rigid M E B w (dummy s i) (dummy s j) ∧ w.length+i.val=j.val+1 := by
  apply rigid_run i j hij (dummy s)
  intro n m hn hm a
  have e : n.val < m.val := a.lt
  have ho (k : Site) (hk : i.val ≤ k.val) (hj : k.val ≤ j.val) :
      SiteOK E.N B (dummy s k) := by
    apply dummy_ok hp hs
    · intro ez;subst k;change i.val ≤ 0 at hk;exact hd (Fin.ext (by change i.val=0;omega))
    intro ez;subst k;change 63 ≤ j.val at hj;exact he (Fin.ext (by change j.val=63;omega))
  refine ⟨site_permit hl (ho n hn (by omega)) (ho m (by omega) hm)
    (.inl ⟨a,(nohead _ hs).1.symm⟩),?_⟩
  intro u z h
  exact (h.touches a).elim hs hs

lemma left_collar (hp : 0 < E.N) (hl : M.halt E.regs.q=false) (B : ROM Q R) :
    ∃ w : Word, Rigid M E B w (dummy .d 1) (dummy .q 63) ∧ w.length = 127 := by
  have hd : ¬Head .d := Mode.no_after (.work false)
  have hq : ¬Head .q := Mode.no_after .ready
  obtain ⟨w,hw,hn⟩ := dummy_run hp hl B .d hd 1 63 (by decide) (by simp) (by simp)
  obtain ⟨v,hv,hm⟩ := dummy_run hp hl B .q hq 0 63 (by decide) (by simp) (by simp)
  have e : Quiet M E B (dummy .d 63) (dummy .q 0) := by
    refine ⟨site_permit hl (dummy_ok hp hd (by simp) (by simp)) (dummy_ok hp hq
      (by simp) (by simp)) (.inr ⟨rfl,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩),?_⟩
    intro u z h
    rcases (h.seam rfl).left_head with h|h|h <;> contradiction
  change w.length+1=63+1 at hn
  change v.length+0=63+1 at hm
  exact ⟨_,hw.glue hv e,by rw [List.length_append];omega⟩

lemma right_collar (hp : 0 < E.N) (hl : M.halt E.regs.q=false) (B : ROM Q R) :
    ∃ w : Word, Rigid M E B w (dummy .p 0) (dummy .e 62) ∧ w.length = 127 := by
  have he : ¬Head .e := Mode.no_before (.work true)
  have hp' : ¬Head .p := Mode.no_before .ready
  obtain ⟨w,hw,hn⟩ := dummy_run hp hl B .p hp' 0 63 (by decide) (by simp) (by simp)
  obtain ⟨v,hv,hm⟩ := dummy_run hp hl B .e he 0 62 (by decide) (by simp) (by simp)
  have e : Quiet M E B (dummy .p 63) (dummy .e 0) := by
    refine ⟨site_permit hl (dummy_ok hp hp' (by simp) (by simp)) (dummy_ok hp he
      (by simp) (by simp)) (.inr ⟨rfl,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩),?_⟩
    intro u z h
    rcases (h.seam rfl).right_head with h|h|h <;> contradiction
  change w.length+0=63+1 at hn
  change v.length+0=62+1 at hm
  exact ⟨_,hw.glue hv e,by rw [List.length_append];omega⟩

def pad (l r : Word) (S : Language) : Language := fun v => ∃ w, S w ∧ v = l ++ (w ++ r)

theorem collar_stable (hp : 0 < E.N) (hl : M.halt E.regs.q=false)
    (ha : Rigid M E B a (dummy .d 1) (dummy .q 63))
    (hb : Rigid M E B b (dummy .p 0) (dummy .e 62))
    (hs : Stable M E B S)
    (front : ∀ y r, S (y::r) → Front E B y)
    (rear : ∀ l x, S (l++[x]) → Rear E B x) :
    Stable M E B (pad a b S) := by
  rintro v ⟨w,hw,rfl⟩
  have hp' : Front E B (dummy .p 0) :=
    ⟨dummy_ok hp (Mode.no_before .ready) (by simp) (by simp),rfl,rfl⟩
  have hq : Rear E B (dummy .q 63) :=
    ⟨dummy_ok hp (Mode.no_after .ready) (by simp) (by simp),rfl,rfl⟩
  apply LocalAt.append (ha.closed.mono (fun _ h => h.elim))
  · apply LocalAt.append
    · exact (hs w hw).mono (fun t ht => ⟨t,ht,rfl⟩)
    · exact hb.closed.mono (fun _ h => h.elim)
    intro l x y r ex ey
    obtain rfl := hb.start ey
    have hr := rear l x (ex ▸ hw)
    refine ⟨hr.permit hp' hl,?_⟩
    intro u z he
    have he' := ((he.seam hr.addr).ordinary hr.port).2.1
    contradiction
  intro l x y r ex ey
  obtain rfl := ha.stop ex
  have hy : Front E B y := by
    by_cases e : w=[]
    · subst w
      have h := hb.start ey
      exact h ▸ hp'
    obtain ⟨t,ht,_⟩ := get_front (List.length_pos_iff.mpr e) ey
    exact front y t (ht ▸ hw)
  refine ⟨hq.permit hy hl,?_⟩
  intro u z he
  have he' := ((he.seam hq.addr).ordinary hq.port).1
  contradiction

end PU2.Sim
