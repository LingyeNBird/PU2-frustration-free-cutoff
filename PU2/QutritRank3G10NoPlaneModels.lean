module

public import PU2.QutritRank3SquarePaths
public import PU2.QutritRank3ThmS

@[expose] public section


/-!
# Symmetric evaluations for the first secant test

We use column coordinates in the binary plane. The first two columns
of the two nonsquare relations form a symmetric matrix, and the three
entries give coordinates on the physical space. The square supplies
the remaining equation. All identities concern the ordinary bilinear
pairing. In particular the adjugate acts without complex conjugation.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

open Head

abbrev Bi := ℂ × ℂ

/-- A row in the basis of covectors dual to the chosen physical frame. -/
def row {z : V} (e : Axes z) (a b p : V) : Pair :=
  tensorVecQ a e.x + tensorVecQ b e.y + tensorVecQ p z

/-- The two symmetric rows, including their last columns. -/
structure Model (h : TwoQuditOp 3) (z : V) where
  e : Axes z
  a : V
  b : V
  c : V
  p : V
  q : V
  ind : LinearIndependent ℂ ![a,b,c]
  tab : Table h z (row e a b p) (row e b c q)
  hp : NoPred h
  hs : NoSucc h

variable {n : ℕ}

lemma cut_frame (e : Frame) {Φ : GS h (n+1)}
    (ha : cut h n e.a Φ = 0) (hb : cut h n e.b Φ = 0)
    (hc : cut h n e.c Φ = 0) : Φ = 0 := by
  apply Subtype.ext
  funext t
  have hz : letter Φ.val (Fin.tail t) = 0 :=
    QSkew.frame_eq e
      ((congrFun (congrArg Subtype.val ha) (Fin.tail t)).trans (map_zero _).symm)
      ((congrFun (congrArg Subtype.val hb) (Fin.tail t)).trans (map_zero _).symm)
      ((congrFun (congrArg Subtype.val hc) (Fin.tail t)).trans (map_zero _).symm)
  have he := congrFun hz (t 0)
  change Φ.val (Fin.cons (t 0) (Fin.tail t)) = 0 at he
  rwa [Fin.cons_self_tail] at he

lemma cut_coords (e : Axes z) (r : V) (Φ : GS h (n+1)) :
    cut h n r Φ = ev e.b r • cut h n e.x Φ + ev e.a r • cut h n e.y Φ +
      ev e.d r • cut h n z Φ := by
  conv_lhs => rw [e.expand r]
  rw [cut_add,cut_add,QSkew.cut_smul,QSkew.cut_smul,QSkew.cut_smul]

lemma eval_coords (e : Axes z) (v r : V) :
    ev v r = ev v e.x * ev e.b r + ev v e.y * ev e.a r + ev v z * ev e.d r := by
  conv_lhs => rw [e.expand r]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

lemma row_eval (e : Axes z) (a b p u v : V) :
    ev v (firstEval u (row e a b p)) =
      ev u a * ev v e.x + ev u b * ev v e.y + ev u p * ev v z := by
  simp only [row,map_add,firstEval_tensor,map_smul,smul_eq_mul]

lemma row_cut {e : Axes z} {a b p : V} (hr : row e a b p ∈ rowSpaceQ h)
    (Φ : GS h (n+2)) :
    cut h n e.x (cut h (n+1) a Φ) + cut h n e.y (cut h (n+1) b Φ) +
      cut h n z (cut h (n+1) p Φ) = 0 := by
  have he := bond_zero Φ hr
  have add (R S : Pair) (A : Head.Family h (n+1)) :
      bond h n (R+S) A = bond h n R A + bond h n S A := by
    apply Subtype.ext
    funext t
    simp only [Submodule.coe_add,Pi.add_apply,bond_eval,add_dotProduct]
  rwa [row,add,add,bond_tensor,bond_tensor,bond_tensor,read_pieces,read_pieces,read_pieces] at he

namespace Model
variable (M : Model h z)

def frame : Frame := ⟨M.a,M.b,M.c,M.ind⟩

def bin (i : Bi) : V := M.e.point i.1 i.2 0

lemma bin_x (i : Bi) : ev (M.bin i) M.e.x = i.1 :=
  (ev_comm _ _).trans (M.e.point_x _ _ _)

lemma bin_y (i : Bi) : ev (M.bin i) M.e.y = i.2 :=
  (ev_comm _ _).trans (M.e.point_y _ _ _)

lemma bin_z (i : Bi) : ev (M.bin i) z = 0 :=
  (ev_comm _ _).trans (M.e.point_z _ _ _)

lemma bin_eval (i : Bi) (r : V) : ev (M.bin i) r = i.1 * ev M.e.b r + i.2 * ev M.e.a r := by
  rw [eval_coords M.e,M.bin_x,M.bin_y,M.bin_z,zero_mul,add_zero]

def det (u : V) := ev u M.a * ev u M.c - ev u M.b ^ 2

/-- The conic of successors, with last coordinate equal to the determinant. -/
def next (u : V) : V := M.e.point
  (ev u M.b * ev u M.q - ev u M.c * ev u M.p)
  (ev u M.b * ev u M.p - ev u M.a * ev u M.q) (M.det u)

lemma next_x (u : V) : ev (M.next u) M.e.x = ev u M.b * ev u M.q - ev u M.c * ev u M.p :=
  (ev_comm _ _).trans (M.e.point_x _ _ _)

lemma next_y (u : V) : ev (M.next u) M.e.y = ev u M.b * ev u M.p - ev u M.a * ev u M.q :=
  (ev_comm _ _).trans (M.e.point_y _ _ _)

lemma next_z (u : V) : ev (M.next u) z = M.det u :=
  (ev_comm _ _).trans (M.e.point_z _ _ _)

lemma edge (u v : V) : tensorVecQ u v ∈ opKerQ h ↔
    ev u z * ev v z = 0 ∧
    ev u M.a * ev v M.e.x + ev u M.b * ev v M.e.y + ev u M.p * ev v z = 0 ∧
    ev u M.b * ev v M.e.x + ev u M.c * ev v M.e.y + ev u M.q * ev v z = 0 := by
  rw [M.tab.edge,row_eval,row_eval,ev_comm z u,ev_comm z v]

lemma edge_next {u : V} (hz : ev u z = 0) : tensorVecQ u (M.next u) ∈ opKerQ h := by
  rw [M.edge,M.next_x,M.next_y,M.next_z,hz,det]
  exact ⟨zero_mul _,by ring,by ring⟩

include M in
lemma square_cut (Φ : GS h (n+2)) : cut h n z (cut h (n+1) z Φ) = 0 := by
  have he := bond_zero Φ M.tab.sq.row
  rwa [bond_tensor,read_pieces] at he

/-- The first-bond output with a fixed incoming physical vector. -/
def act (n : ℕ) (u : V) : GS h (n+1) →ₗ[ℂ] (GS h n × GS h n) :=
  (ev u M.a • cut h n M.e.x + ev u M.b • cut h n M.e.y + ev u M.p • cut h n z).prod
  (ev u M.b • cut h n M.e.x + ev u M.c • cut h n M.e.y + ev u M.q • cut h n z)

lemma act_fst (u : V) (Φ : GS h (n+1)) : (M.act n u Φ).1 =
    ev u M.a • cut h n M.e.x Φ + ev u M.b • cut h n M.e.y Φ + ev u M.p • cut h n z Φ := rfl

lemma act_snd (u : V) (Φ : GS h (n+1)) : (M.act n u Φ).2 =
    ev u M.b • cut h n M.e.x Φ + ev u M.c • cut h n M.e.y Φ + ev u M.q • cut h n z Φ := rfl

lemma bond (Φ : GS h (n+2)) :
    M.act n M.e.b (cut h (n+1) M.e.x Φ) + M.act n M.e.a (cut h (n+1) M.e.y Φ) +
      M.act n M.e.d (cut h (n+1) z Φ) = 0 := by
  have h₁ := row_cut M.tab.fst Φ
  have h₂ := row_cut M.tab.snd Φ
  simp only [cut_coords M.e M.a Φ,cut_coords M.e M.b Φ,cut_coords M.e M.c Φ,
    cut_coords M.e M.p Φ,cut_coords M.e M.q Φ,map_add,map_smul] at h₁ h₂
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
    act_fst,act_snd]
  · linear_combination (norm := module) h₁
  · linear_combination (norm := module) h₂

lemma bond_binary {Φ : GS h (n+2)} (hz : cut h (n+1) z Φ = 0) :
    M.act n M.e.b (cut h (n+1) M.e.x Φ) + M.act n M.e.a (cut h (n+1) M.e.y Φ) = 0 := by
  simpa only [hz,map_zero,add_zero] using M.bond Φ

lemma act_expand (u : V) (Φ : GS h (n+1)) :
    M.act n u Φ = ev u M.e.x • M.act n M.e.b Φ + ev u M.e.y • M.act n M.e.a Φ +
      ev u z • M.act n M.e.d Φ := by
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    act_fst,act_snd,eval_coords M.e u M.a,eval_coords M.e u M.b,eval_coords M.e u M.c,
    eval_coords M.e u M.p,eval_coords M.e u M.q] <;> module

lemma act_bin (i : Bi) (Φ : GS h (n+1)) :
    M.act n (M.bin i) Φ = i.1 • M.act n M.e.b Φ + i.2 • M.act n M.e.a Φ := by
  rw [M.act_expand,M.bin_x,M.bin_y,M.bin_z,zero_smul,add_zero]

lemma act_zero {Φ : GS h (n+1)} (u : V) (hz : cut h n z Φ = 0)
    (hd : M.det u ≠ 0) (he : M.act n u Φ = 0) : Φ = 0 := by
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [act_fst,act_snd,hz,smul_zero,add_zero,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  refine cut_frame M.e.forms ?_ ?_ hz
  · apply (smul_eq_zero.mp (show M.det u • cut h n M.e.x Φ = 0 from ?_)).resolve_left hd
    unfold det
    linear_combination (norm := module) ev u M.c • h₁ - ev u M.b • h₂
  · apply (smul_eq_zero.mp (show M.det u • cut h n M.e.y Φ = 0 from ?_)).resolve_left hd
    unfold det
    linear_combination (norm := module) ev u M.a • h₂ - ev u M.b • h₁

end Model
end
end PU2.QR3.G10NoPlane
