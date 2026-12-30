module

public import PU2.OneDUndecidableInstructions

@[expose] public section


/-!
# The pair presentation at one level

We use all four-digit letters, with the extra illegal coordinates banned
on bonds. The two working-head positions of a transaction can be moved
freely with unchanged control. Only the unique target can execute it.
Stored data never moves. Thus moving a head back and forth has no effect
on the value of a completed transaction.
-/
namespace PU2.Sim
open Register
noncomputable section

inductive Role where
  | p | q | h | a | d | e | r
  deriving Fintype, DecidableEq

inductive Port where
  | pre | post | east | west
  deriving Fintype, DecidableEq

def Role.left : Role → Port
  | .p | .a | .h => .pre
  | .q => .post
  | .d => .east
  | .e | .r => .west

def Role.right : Role → Port
  | .p => .pre
  | .q | .r | .h => .post
  | .d | .a => .east
  | .e => .west

def Role.active (k : Role) : Prop := k = .a ∨ k = .r

def join (r s : Port) : Prop :=
  (r = .post ∧ s = .pre) ∨ (r = .east ∧ s = .post) ∨ (r = .pre ∧ s = .west)

def working (b : Bool) : Role := if b then .r else .a

lemma working_active (b : Bool) : (working b).active := by
  cases b
  · exact .inl rfl
  exact .inr rfl

inductive Mode where
  | ready
  | work (b : Bool)
  deriving Fintype, DecidableEq

def Mode.flag : Mode → Role
  | .ready => .h
  | .work b => working b

def Mode.before : Mode → Role
  | .work true => .e
  | _ => .p

def Mode.after : Mode → Role
  | .work false => .d
  | _ => .q

def rest : Control := ⟨0,0⟩

def Mode.Uses (m : Mode) (c : Control) := m = .ready → c = rest

lemma Mode.active (m : Mode) : m.flag.active ↔ m ≠ .ready := by
  cases m with
  | ready => simp [flag,Role.active]
  | work b => exact iff_of_true (working_active b) (by simp)

lemma Mode.glue (m : Mode) :
    m.before.left = m.before.right ∧ m.before.left = m.flag.left ∧
    m.after.left = m.after.right ∧ m.after.right = m.flag.right := by
  cases m with
  | ready => exact ⟨rfl,rfl,rfl,rfl⟩
  | work b => cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

lemma Mode.blank (m : Mode) :
    ¬m.before.active ∧ ¬m.after.active ∧ m.before ≠ .d ∧ m.after ≠ .e := by
  cases m with
  | ready => simp [before,after,Role.active]
  | work b => cases b <;> simp [before,after,Role.active]

structure Letter where
  j : Site
  role : Role
  z : Cell
  c : Control
  deriving DecidableEq

instance : Inhabited Letter := ⟨⟨0,.p,⟨0,0⟩,rest⟩⟩

def plain (j : Site) (k : Role) (z : Cell) : Letter := ⟨j,k,z,rest⟩

def Letter.Bounded (N : ℕ) (s : Letter) := s.z.Bounded N ∧ s.c.Bounded N

def Sane (x : Letter) :=
  (¬ x.role.active → x.c = rest) ∧ (x.j=0 → x.role ≠ .d) ∧ (x.j=63 → x.role ≠ .e)

def Adj (i j : Site) := i.val + 1 = j.val

def Shape (x y : Letter) : Prop :=
  (Adj x.j y.j ∧ x.role.right = y.role.left) ∨
  (x.j = 63 ∧ y.j = 0 ∧ join x.role.right y.role.left)

variable {Q R : Type}

/-- A trap is malignant even when the head is away from its target. -/
def Sound (B : ROM Q R) (x : Letter) :=
  x.role.active → (B.line x.c.pc).head ≠ .trap

def Permit (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (x y : Letter) :=
  M.halt E.regs.q = false ∧ x.Bounded E.N ∧ y.Bounded E.N ∧
  Sane x ∧ Sane y ∧ Shape x y ∧ Sound B x ∧ Sound B y

variable [Fintype Q] [Fintype R] [DecidableEq Q]

/-- A one-site replacement, implemented on an internal bond of its block. -/
inductive Unary (E : Env Q R) (B : ROM Q R) : Letter → Letter → Prop where
  | edit (j : Site) (d p p' : ℕ) :
      Unary E B (plain j .h ⟨d,p⟩) (plain j .h ⟨d,p'⟩)
  | tick (b : Bool) (j : Site) (z : Cell) (c c' : Control) (d : ℕ)
      (ht : B.target c = (b,j)) (hf : B.fire E c z = .tick c' d) :
      Unary E B ⟨j,working b,z,c⟩ ⟨j,working b,⟨d,z.p⟩,c'⟩

/-- These directed generators are imposed as equalities. In particular,
a jump *into* a trap is present. No test of the global halt bit is made. -/
inductive Rule (E : Env Q R) (B : ROM Q R) : Letter → Letter → Letter → Letter → Prop where
  | first {x y u : Letter} (hi : Adj x.j y.j) (h : Unary E B x u) : Rule E B x y u y
  | second {x y v : Letter} (hi : Adj x.j y.j) (h : Unary E B y v) : Rule E B x y x v
  | move (m : Mode) (i j : Site) (hi : Adj i j) (c : Control) (hc : m.Uses c) (z w : Cell) :
      Rule E B ⟨i,m.flag,z,c⟩ (plain j m.after w) (plain i m.before z) ⟨j,m.flag,w,c⟩
  | cross (c : Control) (z w : Cell) :
      Rule E B ⟨63,.a,z,c⟩ (plain 0 .q w) (plain 63 .p z) ⟨0,.r,w,c⟩
  | launch (z w : Cell) :
      Rule E B (plain 63 .h z) (plain 0 .h w) ⟨63,.a,z,B.start⟩ (plain 0 .q w)
  | split (c : Control) (z w : Cell) (h : (B.line c.pc).head = .finish) :
      Rule E B ⟨63,.a,z,c⟩ (plain 0 .q w) (plain 63 .h z) (plain 0 .h w)

/-- All four endpoints belong to the physical alphabet. -/
structure Edge (E : Env Q R) (B : ROM Q R) (x y u v : Letter) : Prop where
  a : x.Bounded E.N
  b : y.Bounded E.N
  a' : u.Bounded E.N
  b' : v.Bounded E.N
  step : Rule E B x y u v

variable {E : Env Q R} {B : ROM Q R} {x y u v : Letter}

lemma Unary.frame (h : Unary E B x u) : x.j = u.j ∧ x.role = u.role := by
  cases h <;> exact ⟨rfl,rfl⟩

lemma Unary.head (h : Unary E B x u) : x.role = .h ∨ x.role.active := by
  cases h with
  | edit => exact .inl rfl
  | tick b => exact .inr (working_active b)

lemma Rule.frame (h : Rule E B x y u v) :
    x.j = u.j ∧ y.j = v.j ∧ x.role.left = u.role.left ∧ y.role.right = v.role.right := by
  cases h with
  | first _ h => exact ⟨h.frame.1,rfl,congrArg Role.left h.frame.2,rfl⟩
  | second _ h => exact ⟨rfl,h.frame.1,rfl,congrArg Role.right h.frame.2⟩
  | move m => exact ⟨rfl,rfl,m.glue.2.1.symm,m.glue.2.2.2⟩
  | cross | launch | split => exact ⟨rfl,rfl,rfl,rfl⟩

lemma Rule.address (h : Rule E B x y u v) :
    Adj x.j y.j ∨ (x.j = 63 ∧ y.j = 0) := by
  cases h with
  | first hi _ | second hi _ | move _ _ _ hi => exact .inl hi
  | cross | launch | split => exact .inr ⟨rfl,rfl⟩

lemma ROM.split_iff (c : Control) (z : Cell) :
    B.fire E c z = .split ↔ (B.line c.pc).head = .finish := by
  unfold ROM.fire Line.fire
  cases (B.line c.pc).head <;> simp

lemma ROM.reject_iff (c : Control) (z : Cell) :
    B.fire E c z = .reject ↔ (B.line c.pc).head = .trap := by
  unfold ROM.fire Line.fire
  cases (B.line c.pc).head <;> simp

end
end PU2.Sim
