module

public import PU2.QutritRank3BinaryFrame

@[expose] public section


/-!
# A second product row in the square stratum

If there is a product row outside the square line, its two factors
and the square factor are independent. A common annihilator would
otherwise have a two-cycle by solving two scalar equations. In dual
coordinates we retain the nonzero coefficient of yy and normalize only
the coefficient of xx. Thus all row operations are rational.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {R S : Pair} {E : Axes z}

def Extra (h : TwoQuditOp 3) (z : V) : Prop :=
  ∃ x y, Factor h x y ∧ ray x ≠ ray z

lemma Factor.indep (H : Factor h x y) (A : Square h z) (hd : ray x ≠ ray z) :
    LinearIndependent ℂ ![tensorVecQ z z,tensorVecQ x y] := by
  apply pair_of_outside A.factor.nz
  intro he
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp he
  obtain ⟨v,hv⟩ := ev_surjective H.right 1
  have hh := congrArg (lastEval v) hk
  rw [map_smul,lastEval_tensor,lastEval_tensor,ev_comm v y,hv,one_smul,smul_smul] at hh
  exact hd (ray_of_mem H.left (Submodule.mem_span_singleton.mpr ⟨_,hh⟩))

lemma ker_two (x : V) : 2 ≤ Module.finrank ℂ (LinearMap.ker (ev x)) := by
  by_cases he : x = 0
  · have hh : ev x = 0 := by rw [he]; ext y; simp [ev_apply]
    rw [hh,LinearMap.ker_zero,finrank_top,Module.finrank_fin_fun]
    decide
  exact (plane_dim he).ge

lemma common_zero (x y : V) : ∃ v, v ≠ 0 ∧ ev x v = 0 ∧ ev y v = 0 := by
  obtain ⟨v,hv,h₁,h₂⟩ := plane_intersection (ker_two x) (ker_two y)
  exact ⟨v,hv,LinearMap.mem_ker.mp h₁,LinearMap.mem_ker.mp h₂⟩

lemma Square.extra_frame (A : Square h z) (H : Factor h x y) (hd : ray x ≠ ray z) :
    LinearIndependent ℂ ![x,y,z] := by
  have hxy : LinearIndependent ℂ ![x,y] := li_of_ne_ray H.left H.right fun he =>
    hd (A.unique H.left (row_ray H.row rfl he.symm))
  obtain ⟨S,T⟩ := A.table_of_second H.row (H.indep A hd)
  obtain ⟨v,hv,hx,hy⟩ := common_zero x y
  apply third_outside hxy (S := LinearMap.ker (ev v))
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans hx)) (LinearMap.mem_ker.mpr ((ev_comm _ _).trans hy))
  intro hh
  have hz := (ev_comm z v).trans (LinearMap.mem_ker.mp hh)
  obtain ⟨u,hu,h₁,h₂⟩ := common_zero (firstEval v S) (lastEval v S)
  apply no_two_cycle A.base.finite hv hu
  · rw [T.pair,product_eval,product_eval,hz,hx,Table.dot_first,ev_comm u,h₁,zero_mul,zero_mul]
    exact ⟨rfl,rfl,rfl⟩
  · rw [T.pair,product_eval,product_eval,hz,hy,Table.dot_last,ev_comm u,h₂,mul_zero,mul_zero]
    exact ⟨rfl,rfl,rfl⟩

lemma Square.extra_table (A : Square h z) (hx : Extra h z) :
    ∃ (E : Axes z) (S : Pair), Table h z (tensorVecQ E.x E.y) S := by
  obtain ⟨x,y,H,hd⟩ := hx
  obtain ⟨E,he,hf⟩ := Axes.of_forms (A.extra_frame H hd)
  rw [← he,← hf] at H
  rw [← he] at hd
  exact ⟨E,A.table_of_second H.row (H.indep A hd)⟩

lemma Table.shear (T : Table h z R S) (c : ℂ) {k : ℂ} (hk : k ≠ 0) :
    Table h z R (k • S - c • R) := by
  refine ⟨T.sq,T.fst,Submodule.sub_mem _ (Submodule.smul_mem _ _ T.snd)
    (Submodule.smul_mem _ _ T.fst),?_⟩
  intro a b d he
  have hh : a • tensorVecQ z z + (b-d*c) • R + (d*k) • S = 0 := by
    rw [← he]
    module
  obtain ⟨ha,hb,hd⟩ := T.cancel _ _ _ hh
  have h₁ := (mul_eq_zero.mp hd).resolve_right hk
  rw [h₁,zero_mul,sub_zero] at hb
  exact ⟨ha,hb,h₁⟩

/-- The first two rows of S are X,Y. Its last row is Z. -/
structure ProdForm (h : TwoQuditOp 3) (z : V) (E : Axes z) (S : Pair) : Prop where
  table : Table h z (tensorVecQ E.x E.y) S
  xx : ev E.b (firstEval E.b S) = 1
  xy : ev E.a (firstEval E.b S) = 0
  zz : ev E.d (firstEval E.d S) = 0

lemma Square.extra_normal (A : Square h z) (hx : Extra h z) :
    ∃ (E : Axes z) (S : Pair), ProdForm h z E S := by
  obtain ⟨E,S,T⟩ := A.extra_table hx
  have hr : ev E.b (firstEval E.b S) ≠ 0 := by
    intro he
    apply no_loop A.base.finite E.nb
    rw [T.edge,E.zb,firstEval_tensor,E.bx,one_smul,he,E.by0,zero_mul]
    exact ⟨rfl,rfl,rfl⟩
  let r := (ev E.b (firstEval E.b S))⁻¹
  let c := r * ev E.a (firstEval E.b S)
  have H := T.shear c (inv_ne_zero hr)
  let U := r • S - c • tensorVecQ E.x E.y
  have hh : Table h z (tensorVecQ E.x E.y) (E.normalized U) := by
    have he := E.table_normal H
    have ht : E.normalized (tensorVecQ E.x E.y) = tensorVecQ E.x E.y := by
      rw [Axes.normalized,firstEval_tensor,E.dx,zero_smul,map_zero,zero_smul,sub_zero]
    rw [ht] at he
    exact he
  refine ⟨E,_,hh,?_,?_,E.norm_d U⟩
  · rw [E.norm_b]
    dsimp only [U]
    rw [map_sub,map_smul,map_smul,firstEval_tensor,E.bx,one_smul,map_sub,
      map_smul,map_smul,E.by0,smul_zero,sub_zero,smul_eq_mul]
    exact inv_mul_cancel₀ hr
  · rw [E.norm_b]
    dsimp only [U]
    rw [map_sub,map_smul,map_smul,firstEval_tensor,E.bx,one_smul,map_sub,
      map_smul,map_smul,E.ay,smul_eq_mul,smul_eq_mul,mul_one,sub_eq_zero]


namespace ProdForm

def X (_P : ProdForm h z E S) := firstEval E.b S
def Y (_P : ProdForm h z E S) := firstEval E.a S
def Z (_P : ProdForm h z E S) := firstEval E.d S

variable (P : ProdForm h z E S)

def p (P : ProdForm h z E S) := ev E.d P.X
def k (P : ProdForm h z E S) := ev E.b P.Y
def l (P : ProdForm h z E S) := ev E.a P.Y
def q (P : ProdForm h z E S) := ev E.d P.Y
def r (P : ProdForm h z E S) := ev E.b P.Z
def s (P : ProdForm h z E S) := ev E.a P.Z

include P

lemma nz : P.l ≠ 0 := by
  intro he
  apply no_loop P.table.sq.base.finite E.na
  change ev E.a (firstEval E.a S) = 0 at he
  rw [P.table.edge,E.za,firstEval_tensor,E.ax,zero_smul,map_zero,he,zero_mul]
  exact ⟨rfl,rfl,rfl⟩

lemma X_eq : P.X = E.x + P.p • z := by
  have he := E.expand P.X
  have hb : ev E.b P.X = 1 := P.xx
  have ha : ev E.a P.X = 0 := P.xy
  rw [hb,ha,one_smul,zero_smul,add_zero] at he
  exact he

lemma Y_eq : P.Y = P.k • E.x + P.l • E.y + P.q • z := E.expand P.Y

lemma Z_eq : P.Z = P.r • E.x + P.s • E.y := by
  have he := E.expand P.Z
  have hh : ev E.d P.Z = 0 := P.zz
  rw [hh,zero_smul,add_zero] at he
  exact he

lemma Xb : ev E.b P.X = 1 := P.xx
lemma Xa : ev E.a P.X = 0 := P.xy
lemma Xd : ev E.d P.X = P.p := rfl
lemma Yb : ev E.b P.Y = P.k := rfl
lemma Ya : ev E.a P.Y = P.l := rfl
lemma Yd : ev E.d P.Y = P.q := rfl
lemma Zb : ev E.b P.Z = P.r := rfl
lemma Za : ev E.a P.Z = P.s := rfl
lemma Zd : ev E.d P.Z = 0 := P.zz

lemma first (i j k : ℂ) : firstEval (E.point i j k) S = i • P.X + j • P.Y + k • P.Z :=
  E.point_first _ _ _ _

theorem edge (i j k a b c : ℂ) :
    tensorVecQ (E.point i j k) (E.point a b c) ∈ opKerQ h ↔
      k*c = 0 ∧ i*b = 0 ∧
      i*(a+P.p*c) + j*(P.k*a+P.l*b+P.q*c) + k*(P.r*a+P.s*b) = 0 := by
  rw [P.table.edge,E.point_z,E.point_z,firstEval_tensor,ev_comm _ E.x,E.point_x,
    map_smul,smul_eq_mul,ev_comm _ E.y,E.point_y,P.first,P.X_eq,P.Y_eq,P.Z_eq]
  simp only [map_add,map_smul,smul_eq_mul,ev_comm (E.point a b c) E.x,
    ev_comm (E.point a b c) E.y,ev_comm (E.point a b c) z,E.point_x,E.point_y,E.point_z]

lemma edge_b (u : V) : tensorVecQ E.b u ∈ opKerQ h ↔ ev u E.y = 0 ∧ ev u P.X = 0 := by
  rw [P.table.edge,E.zb,zero_mul,firstEval_tensor,E.bx,one_smul]
  exact and_iff_right rfl

lemma edge_a (u : V) : tensorVecQ E.a u ∈ opKerQ h ↔ ev u P.Y = 0 := by
  rw [P.table.edge,E.za,zero_mul,firstEval_tensor,E.ax,zero_smul,map_zero]
  exact (and_iff_right rfl).trans (and_iff_right rfl)

lemma into_b (i j k : ℂ) :
    tensorVecQ (E.point i j k) E.b ∈ opKerQ h ↔ i + j*P.k + k*P.r = 0 := by
  rw [P.table.edge,E.zb,mul_zero,firstEval_tensor,map_smul,E.by0,smul_zero,P.first,
    map_add,map_add,map_smul,map_smul,map_smul,P.Xb,P.Yb,P.Zb]
  simp only [smul_eq_mul,mul_one,true_and]

lemma into_a (i j k : ℂ) :
    tensorVecQ (E.point i j k) E.a ∈ opKerQ h ↔ i = 0 ∧ j*P.l + k*P.s = 0 := by
  rw [P.table.edge,E.za,mul_zero,firstEval_tensor,ev_comm _ E.x,E.point_x,map_smul,E.ay,
    P.first,map_add,map_add,map_smul,map_smul,map_smul,P.Xa,P.Ya,P.Za]
  simp only [smul_eq_mul,mul_one,mul_zero,zero_add,true_and]

/-- Compare all three first-letter coefficients of a lifted relation. -/
theorem rows (M : Pair) (hm : M ∈ rowSpaceQ h) :
    ∃ a b c : ℂ, firstEval E.b M = b • E.y + c • P.X ∧
      firstEval E.a M = c • P.Y ∧ firstEval E.d M = a • z + c • P.Z := by
  obtain ⟨a,b,c,rfl⟩ := P.table.complete hm
  refine ⟨a,b,c,?_⟩
  simp only [map_add,map_smul,firstEval_tensor,E.bz,E.bx,E.az,E.ax,E.dz,E.dx,
    zero_smul,one_smul,smul_zero,add_zero,zero_add,X,Y,Z,and_self]

end ProdForm

end
end QR3
end PU2
