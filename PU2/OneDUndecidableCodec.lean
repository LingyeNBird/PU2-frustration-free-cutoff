module

public import PU2.OneDUndecidableAlphabet
public import PU2.OneDUndecidableObservations

@[expose] public section


/-!
# Encoding one parent letter in ten child digits

Positions 0 and 1 store the address and role. Four low/high pairs store
the two tapes and two control registers. The only high digit allowed is
the canonical encoding of the extra value N. The rest of the track is
ignored by decoding and left intact by a commit.
-/
namespace PU2.Sim
noncomputable section

abbrev Track := Site → ℕ

def Role.num : Role → ℕ
  | .p => 0
  | .q => 1
  | .h => 2
  | .a => 3
  | .d => 4
  | .e => 5
  | .r => 6

lemma Role.num_le (k : Role) : k.num ≤ 6 := by cases k <;> decide

lemma Role.num_inj : Function.Injective Role.num := by
  intro k s
  cases k <;> cases s <;> simp [num]

def low (N x : ℕ) := if x < N then x else 0
def high (N x : ℕ) := if x < N then 0 else 1

def Digit (N a b x : ℕ) : Prop :=
  (x < N ∧ a=x ∧ b=0) ∨ (x=N ∧ a=0 ∧ b=1)

structure Rep (N : ℕ) (g : Track) (x : Letter) : Prop where
  addr : g 0 = x.j.val
  tag : g 1 = x.role.num
  data : Digit N (g 2) (g 3) x.z.d
  prop : Digit N (g 4) (g 5) x.z.p
  pc : Digit N (g 6) (g 7) x.c.pc
  acc : Digit N (g 8) (g 9) x.c.acc

variable {N a b u v : ℕ} {g t : Track} {x y : Letter}

lemma Digit.canonical (h : Digit N a b u) : a = low N u ∧ b = high N u := by
  rcases h with ⟨h,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp_all [low,high]

lemma Digit.fits (h : Digit N a b u) : u < N+1 := by
  unfold Digit at h;omega

lemma Digit.unique (h : Digit N a b u) (k : Digit N a b v) : u=v := by
  unfold Digit at *;omega

lemma digit (h : u < N+1) : Digit N (low N u) (high N u) u := by
  unfold Digit low high;split <;> omega

lemma Rep.bound (h : Rep N g x) : x.Bounded (N+1) :=
  ⟨⟨h.data.fits,h.prop.fits⟩,h.pc.fits,h.acc.fits⟩

lemma Rep.unique (h : Rep N g x) (k : Rep N g y) : x=y := by
  have ha := Fin.ext (h.addr.symm.trans k.addr)
  have hr := Role.num_inj (h.tag.symm.trans k.tag)
  have hd := h.data.unique k.data
  have hp := h.prop.unique k.prop
  have hc := h.pc.unique k.pc
  have hs := h.acc.unique k.acc
  rcases x with ⟨i,m,⟨d,p⟩,⟨a,b⟩⟩
  rcases y with ⟨j,n,⟨e,q⟩,⟨c,f⟩⟩
  simp_all only

def pack (N : ℕ) (x : Letter) (i : Site) : ℕ :=
  match i.val with
  | 0 => x.j.val
  | 1 => x.role.num
  | 2 => low N x.z.d
  | 3 => high N x.z.d
  | 4 => low N x.z.p
  | 5 => high N x.z.p
  | 6 => low N x.c.pc
  | 7 => high N x.c.pc
  | 8 => low N x.c.acc
  | 9 => high N x.c.acc
  | _ => 0

lemma pack_rep (h : x.Bounded (N+1)) : Rep N (pack N x) x :=
  ⟨rfl,rfl,digit h.1.1,digit h.1.2,digit h.2.1,digit h.2.2⟩

lemma pack_lt (h : 129 ≤ N) (x : Letter) (i : Site) : pack N x i < N := by
  have := x.role.num_le
  unfold pack
  split <;> first | omega | unfold low;split <;> omega | unfold high;split <;> omega

lemma Rep.transport (h : Rep N g x) (he : ∀ i : Site, i.val < 10 → g i = t i) : Rep N t x := by
  constructor
  · rw [← he 0 (by decide)];exact h.addr
  · rw [← he 1 (by decide)];exact h.tag
  · rw [← he 2 (by decide),← he 3 (by decide)];exact h.data
  · rw [← he 4 (by decide),← he 5 (by decide)];exact h.prop
  · rw [← he 6 (by decide),← he 7 (by decide)];exact h.pc
  · rw [← he 8 (by decide),← he 9 (by decide)];exact h.acc

lemma Rep.payload (h : Rep N g x) {i : Site} (hi : i.val < 10) : g i = pack N x i := by
  rcases i with ⟨i,hi'⟩
  change i < 10 at hi
  interval_cases i
  · exact h.addr
  · exact h.tag
  · exact h.data.canonical.1
  · exact h.data.canonical.2
  · exact h.prop.canonical.1
  · exact h.prop.canonical.2
  · exact h.pc.canonical.1
  · exact h.pc.canonical.2
  · exact h.acc.canonical.1
  · exact h.acc.canonical.2

def lane (s : Tape) (b a : Bool) : Track := fun i => (s (b,i)).get a

lemma lane_commit (s : Tape) (b : Bool) (i : Site) :
    lane (commit s) b false i =
    if i.val < 10 then lane s b true i else lane s b false i := by
  unfold lane
  rw [commit_apply]
  split <;> rfl

lemma Rep.commit {s : Tape} {b : Bool} (h : Rep N (lane s b true) x) :
    Rep N (lane (Sim.commit s) b false) x :=
  h.transport (fun i hi => by rw [lane_commit,ite_eq_left hi])

variable {Q R : Type} {w w' : Window Q R}

structure Related (w w' : Window Q R) (x y : Letter) : Prop where
  addr : x.j = y.j
  role : x.role = y.role
  data : Link w w' x.z.d y.z.d
  prop : Link w w' x.z.p y.z.p
  pc : Link w w' x.c.pc y.c.pc
  acc : Link w w' x.c.acc y.c.acc

lemma Related.symm (h : Related w w' x y) : Related w' w y x :=
  ⟨h.addr.symm,h.role.symm,h.data.symm,h.prop.symm,h.pc.symm,h.acc.symm⟩

def Reads (w : Window Q R) (s a : Bool) (x : Letter) :=
  Rep w.N (lane w.t s a) x

lemma Reads.unique {s a : Bool} (h : Reads w s a x) (k : Reads w s a y) : x = y :=
  Rep.unique h k

variable [Fintype Q] [Fintype R] [DecidableEq Q]

lemma Agree.digit (h : Agree w w') {a' b' : ℕ} (ha : Seen w w' a a') (hb : Seen w w' b b')
    (hd : Digit w.N a b u) : ∃ u', Digit w'.N a' b' u' ∧ Link w w' u u' := by
  rcases hd with ⟨_,rfl,hb0⟩|⟨rfl,ha0,hb1⟩
  · exact ⟨a',.inl ⟨(h.lt ha).2,rfl,(h.zero (.inl hb)).mp hb0⟩,.inl ha⟩
  exact ⟨w'.N,.inr ⟨rfl,(h.zero (.inl ha)).mp ha0,
    (h.small (.inl hb) (by decide : 1 ≤ 128)).mp hb1⟩,.inr ⟨rfl,rfl⟩⟩

lemma Agree.carry (h : Agree w w') {s a : Bool} (hx : Reads w s a x) :
    ∃ y, Reads w' s a y ∧ Related w w' x y := by
  have hh (i : Site) : Seen w w' (lane w.t s a i) (lane w'.t s a i) :=
    w.seen w' ((s,i),a)
  unfold Reads at hx
  obtain ⟨d,hd,ld⟩ := h.digit (hh 2) (hh 3) hx.data
  obtain ⟨p,hp,lp⟩ := h.digit (hh 4) (hh 5) hx.prop
  obtain ⟨c,hc,lc⟩ := h.digit (hh 6) (hh 7) hx.pc
  obtain ⟨r,hr,lr⟩ := h.digit (hh 8) (hh 9) hx.acc
  refine ⟨⟨x.j,x.role,⟨d,p⟩,⟨c,r⟩⟩,⟨?_,?_,hd,hp,hc,hr⟩,rfl,rfl,ld,lp,lc,lr⟩
  · exact (h.small (.inl (hh 0)) (by omega : x.j.val ≤ 128)).mp hx.addr
  exact (h.small (.inl (hh 1)) (x.role.num_le.trans (by decide))).mp hx.tag

end
end PU2.Sim
