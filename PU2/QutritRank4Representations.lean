module

public import PU2.QutritRank4SkewTable

@[expose] public section


/-!
# Algebra representations as exact witnesses on the open chain

For a linear assignment to the three letters, evaluate ordered products
and apply any linear functional. If each pair satisfies the original
kernel test these are ground states. A nonzero evaluation of one power
ensures a nonzero state. The test applies to arbitrary complex algebras.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QEnd QWord
open scoped Matrix BigOperators
noncomputable section

variable {E : Type*} [Ring E] [Algebra ℂ E]
    {h : TwoQuditOp 3} {e : Frame} {n : ℕ}

def factors (f : V →ₗ[ℂ] E) (φ : E →ₗ[ℂ] ℂ) : Pair :=
  fun p => φ (f (unitV p.1) * f (unitV p.2))

def afterLeft (φ : E →ₗ[ℂ] ℂ) (a : E) : E →ₗ[ℂ] ℂ where
  toFun x := φ (a*x)
  map_add' _ _ := by rw [mul_add,map_add]
  map_smul' _ _ := by rw [mul_smul_comm,map_smul]; rfl

def afterRight (φ : E →ₗ[ℂ] ℂ) (a : E) : E →ₗ[ℂ] ℂ where
  toFun x := φ (x*a)
  map_add' _ _ := by rw [add_mul,map_add]
  map_smul' _ _ := by rw [smul_mul_assoc,map_smul]; rfl

lemma evaluate_sum (φ : V →ₗ[ℂ] ℂ) (x : V) : ∑ i, x i * φ (unitV i) = φ x := by
  calc
    _ = ∑ i, φ (x i • unitV i) := by simp [map_smul]
    _ = _ := by rw [← map_sum,unit_exp]

lemma factors_eval (f : V →ₗ[ℂ] E) (φ : E →ₗ[ℂ] ℂ) (x y : V) :
    val₂ (factors f φ) x y = φ (f x * f y) := by
  change (∑ j, y j * (∑ i, x i * φ (f (unitV i) * f (unitV j)))) = _
  calc
    _ = ∑ j, y j * φ (f x * f (unitV j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (y j * ·) (evaluate_sum ((afterRight φ (f (unitV j))).comp f) x)
    _ = _ := evaluate_sum ((afterLeft φ (f x)).comp f) y

def ProductOK (h : TwoQuditOp 3) (f : V →ₗ[ℂ] E) : Prop :=
  ∀ φ : E →ₗ[ℂ] ℂ, factors f φ ∈ opKerQ h

def ordered (f : V →ₗ[ℂ] E) : (n : ℕ) → (Fin n → Fin 3) → E
  | 0,_ => 1
  | n+1,s => f (unitV (s 0)) * ordered f n (Fin.tail s)

def state (f : V →ₗ[ℂ] E) (φ : E →ₗ[ℂ] ℂ) (n : ℕ) : QState 3 (Fin n) :=
  fun s => φ (ordered f n s)

lemma state_start (f : V →ₗ[ℂ] E) (φ : E →ₗ[ℂ] ℂ) (n : ℕ) (i : Fin 3) :
    front (state f φ (n+1)) i = state f (afterLeft φ (f (unitV i))) n := by
  funext t
  simp only [front,state,ordered,Fin.cons_zero,Fin.tail_cons]
  rfl

lemma state_pair (f : V →ₗ[ℂ] E) (φ : E →ₗ[ℂ] ℂ) (t : Fin n → Fin 3) :
    firstPair (state f φ (n+2)) t = factors f (afterRight φ (ordered f n t)) := by
  funext p
  simp only [firstPair,state,ordered,Fin.cons_zero,Fin.tail_cons,factors,afterRight,
    LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]

variable {f : V →ₗ[ℂ] E}

lemma ProductOK.ground (H : ProductOK h f) (φ : E →ₗ[ℂ] ℂ) (n : ℕ) :
    state f φ n ∈ GroundSpace1DOpenQ h n := by
  induction n generalizing φ with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero => exact fun _ hi => by omega
    | succ n =>
      apply ground_of_firstPair
      · intro i
        rw [state_start]
        exact ih _
      · intro t
        rw [state_pair]
        exact H _

lemma state_zero (φ : E →ₗ[ℂ] ℂ) (x : V) (he : state f φ n = 0) : φ (f x ^ n) = 0 := by
  induction n generalizing φ with
  | zero =>
    rw [pow_zero]
    exact congrFun he ![]
  | succ n ih =>
    have hz (i : Fin 3) : φ (f (unitV i) * f x ^ n) = 0 := by
      apply ih (afterLeft φ (f (unitV i)))
      rw [← state_start,he]
      rfl
    rw [pow_succ']
    change ((afterRight φ (f x ^ n)).comp f) x = 0
    rw [← evaluate_sum]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hz i)

theorem ProductOK.ff (H : ProductOK h f) (φ : E →ₗ[ℂ] ℂ) (x : V)
    (he : ∀ n : ℕ, φ (f x ^ n) ≠ 0) : ∀ n, IsFF1DOpenQ h n :=
  fun n => ⟨_,fun hz => he n (state_zero φ x hz),H.ground φ n⟩

/-- The quadratic laws, interpreted in a possibly noncommutative algebra. -/
structure Model (x y z : E) (c : Quad) (l m : Lin) (p q : Quad) : Prop where
  comm : x*y = y*x
  rel : c.val x y = 0
  zx : z*x = l.val x y*z + p.val x y
  zz : z*z = m.val x y*z + q.val x y

variable {c p q : Quad} {l m : Lin} {x y z : E}

lemma Table.model (D : Table h e c l m p q) :
    Model (gen h e.a) (gen h e.b) (gen h e.c) c l m p q :=
  ⟨D.bad.comm.mul,D.binary.word,D.zx.word,D.zz.word⟩

lemma Quad.factors (f : V →ₗ[ℂ] E) (φ : E →ₗ[ℂ] ℂ) (p : Quad) (u v : V) :
    p.read (QSkew.factors f φ) u v = φ (p.val (f u) (f v)) := by
  simp only [Quad.read,factors_eval,Quad.val,map_add,map_smul,smul_eq_mul]

lemma Lin.map (f : V →ₗ[ℂ] E) (l : Lin) (u v : V) : f (l.val u v) = l.val (f u) (f v) := by
  simp only [Lin.val,map_add,map_smul]

lemma Table.product (D : Table h e c l m p q)
    (H : Model (f e.a) (f e.b) (f e.c) c l m p q) : ProductOK h f := by
  intro φ
  rw [D.complete]
  simp only [TableTest,factors_eval,Quad.factors,Lin.map,H.comm,H.rel,H.zx,H.zz,
    map_add,map_zero,and_self]

def assign (e : Frame) (x y z : E) : V →ₗ[ℂ] E :=
  e.basis.constr ℂ (![x,y,z] : Fin 3 → E)

lemma assign_vector (e : Frame) (x y z : E) (i : Fin 3) :
    assign e x y z (e.vector i) = (![x,y,z] : Fin 3 → E) i := by
  rw [← e.basis_eq]
  simp [assign]

lemma assign_a (e : Frame) (x y z : E) : assign e x y z e.a = x := assign_vector e x y z 0
lemma assign_b (e : Frame) (x y z : E) : assign e x y z e.b = y := assign_vector e x y z 1
lemma assign_c (e : Frame) (x y z : E) : assign e x y z e.c = z := assign_vector e x y z 2

lemma Table.forbid (D : Table h e c l m p q)
    (H : Model x y z c l m p q) (φ : E →ₗ[ℂ] ℂ)
    (ha : (∀ n : ℕ, φ (x^n) ≠ 0) ∨ (∀ n : ℕ, φ (y^n) ≠ 0) ∨ (∀ n : ℕ, φ (z^n) ≠ 0)) :
    False := by
  have ht : ProductOK h (assign e x y z) := by
    apply D.product
    rwa [assign_a,assign_b,assign_c]
  apply D.bad.finite
  rcases ha with ha | ha | ha
  · exact ht.ff φ e.a (by rwa [assign_a])
  · exact ht.ff φ e.b (by rwa [assign_b])
  · exact ht.ff φ e.c (by rwa [assign_c])

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def upperLeft : Mat →ₗ[ℂ] ℂ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma upper_left_powers {M : Mat} (ha : M 0 0 = 1) (hb : M 1 0 = 0) (n : ℕ) :
    upperLeft (M^n) ≠ 0 := by
  suffices h : (M^n) 0 0 = 1 from h.trans_ne one_ne_zero
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,Fin.sum_univ_two,ha,hb,ih]
    ring

theorem Table.forbid_x (D : Table h e c l m p q) {X Y Z : Mat}
    (H : Model X Y Z c l m p q) (ha : X 0 0 = 1) (hb : X 1 0 = 0) : False :=
  D.forbid H upperLeft (Or.inl (upper_left_powers ha hb))

theorem Table.forbid_y (D : Table h e c l m p q) {X Y Z : Mat}
    (H : Model X Y Z c l m p q) (ha : Y 0 0 = 1) (hb : Y 1 0 = 0) : False :=
  D.forbid H upperLeft (Or.inr (Or.inl (upper_left_powers ha hb)))


/-! ### Explicit representations of the exceptional parameters -/

def monic (a b : ℂ) : Quad := ⟨-b,-a,1⟩
def flat (a b : ℂ) : Quad := ⟨a,b,0⟩
def mixed (a b : ℂ) : Quad := ⟨0,a,b⟩
def noLin : Lin := ⟨0,0⟩
def sqX : Quad := ⟨1,0,0⟩
def sqY : Quad := ⟨0,0,1⟩
def xy : Quad := ⟨0,1,0⟩

def twinX (t : ℂ) : Mat := !![1,0;0,t]
def twinY (t : ℂ) : Mat := !![t,0;0,1]
def twinZ (d : ℂ) : Mat := !![d,d;-d,-d]

set_option maxHeartbeats 800000 in
lemma twin_model {a b m n t d : ℂ}
    (ht : t^2 = a*t + b) (ht' : 1 = a*t + b*t^2)
    (hd : (1-t)*d = m+n*t) (hd' : (1-t)*d = m*t^2+n*t) :
    Model (twinX t) (twinY t) (twinZ d) (monic a b) Lin.Y noLin (flat m n) .empty := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,twinX,twinY]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [monic,Quad.val,twinX,twinY]
    · linear_combination ht
    · linear_combination ht'
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Lin.Y,Lin.val,flat,Quad.val,Matrix.mul_apply,Fin.sum_univ_two,twinX,twinY,twinZ]
    · linear_combination hd
    · ring
    · linear_combination hd'
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [noLin,Lin.val,Quad.empty_val,Matrix.mul_apply,Fin.sum_univ_two,twinZ]

lemma Table.no_twins {a b m n t : ℂ}
    (D : Table h e (monic a b) Lin.Y noLin (flat m n) .empty)
    (ht : t^2 = a*t + b) (ht' : 1 = a*t + b*t^2)
    (hm : m = m*t^2) (hne : 1-t ≠ 0) : False := by
  let d := (m+n*t)/(1-t)
  have hd : (1-t)*d = m+n*t := mul_div_cancel₀ _ hne
  exact D.forbid_x (twin_model ht ht' hd (hd.trans (congrArg (· + n*t) hm))) rfl rfl

lemma Table.no_neg_one {a b m n : ℂ}
    (D : Table h e (monic a b) Lin.Y noLin (flat m n) .empty)
    (ht : (-1 : ℂ)^2 = a*(-1)+b) : False :=
  D.no_twins (t := -1) ht (by linear_combination ht) (by ring) (by norm_num)

lemma Table.no_reciprocal {a n t : ℂ}
    (D : Table h e (monic a (-1)) Lin.Y noLin (flat 0 n) .empty)
    (ht : t^2 = a*t + -1) (hne : 1-t ≠ 0) : False :=
  D.no_twins ht (by linear_combination ht) (by ring) hne

def dualX : Mat := !![0,1;0,0]
def dualY : Mat := !![1,1/2;0,1]
def dualZ : Mat := !![1,0;1,0]

set_option maxHeartbeats 800000 in
lemma dual_model :
    Model dualX dualY dualZ sqX ⟨-1,0⟩ ⟨-1/2,1⟩ sqY .empty := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [dualX,dualY,dualZ,sqX,sqY,Lin.val,Quad.val,Quad.empty,Matrix.mul_apply,
      Fin.sum_univ_two]

lemma no_dual (D : Table h e sqX ⟨-1,0⟩ ⟨-1/2,1⟩ sqY .empty) : False :=
  D.forbid_y dual_model rfl rfl


/-- When the two reciprocal roots coincide at one, use commuting
unipotents instead of diagonal matrices. -/
def jordanX : Mat := !![1,1;0,1]
def jordanY : Mat := !![1,-1;0,1]
def jordanZ (n : ℂ) : Mat := !![0,0;n,0]

set_option maxHeartbeats 800000 in
lemma jordan_model (n : ℂ) :
    Model jordanX jordanY (jordanZ n) (monic 2 (-1)) Lin.Y noLin (flat 0 n) .empty := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [jordanX,jordanY,jordanZ,monic,Lin.Y,noLin,Lin.val,flat,Quad.val,
      Quad.empty,Matrix.mul_apply,Fin.sum_univ_two]

lemma root_monic (a b : ℂ) : ∃ t : ℂ, t^2 = a*t+b := by
  obtain ⟨t,ht⟩ := quad_root (a := -b) (b := -a) (c := 1) one_ne_zero
  exact ⟨t,by linear_combination ht⟩

theorem no_reciprocal_model {a n : ℂ}
    (D : Table h e (monic a (-1)) Lin.Y noLin (flat 0 n) .empty) : False := by
  obtain ⟨t,ht⟩ := root_monic a (-1)
  by_cases he : 1-t = 0
  · have he' := sub_eq_zero.mp he
    subst t
    have ha : a = 2 := by linear_combination -ht
    subst a
    exact D.forbid_x (jordan_model n) rfl rfl
  exact D.no_reciprocal ht he

end
end QSkew
end PU2
