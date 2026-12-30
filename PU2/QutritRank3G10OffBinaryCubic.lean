module

public import PU2.QutritRank3G10OffBinarySplit
public import PU2.QutritRank3G10OffBinaryNormal

@[expose] public section


/-!
# Exact binary cubic presentation for the mixed case

A binary word is an actual restricted ground state. Its two children
are obtained by ordinary contractions followed by the first-site
projection. The two discarded components are quadratic functions of
the children. They can be restored exactly when their z cuts vanish.
These two tests are the cubic recurrence, including sufficiency.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Mixed
variable {E : Axes z} {a b c d e f o : V} {i j k l p q r s : ℂ}

structure Product (h : TwoQuditOp 3) (z : V) (E : Axes z) (c d e f : V) : Prop where
  off : Off h z E.d
  bb : Entry h z E.d E.b E.b c
  ba : Entry h z E.d E.b E.a d
  ab : Entry h z E.d E.a E.b e
  aa : Entry h z E.d E.a E.a f

def fourTerm {U : Type} [AddCommGroup U] [Module ℂ U] (c d e f r : V) (x y u v : U) :=
  ev r c • x + ev r d • y + ev r e • u + ev r f • v

lemma map_four {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (g : U →ₗ[ℂ] W) (c d e f r : V) (x y u v : U) :
    g (fourTerm c d e f r x y u v) = fourTerm c d e f r (g x) (g y) (g u) (g v) := by
  simp only [fourTerm,map_add,map_smul]

lemma four_val (c d e f r : V) (x y u v : B h z n) :
    (fourTerm c d e f r x y u v).val = fourTerm c d e f r x.val y.val u.val v.val :=
  map_four (D h n z).subtype c d e f r x y u v

def expand₂ (E : Axes z) (u v : V) := tensorVecQ E.b u + tensorVecQ E.a v

def calcPair (E : Axes z) (c d e f u v : V) :=
  ev E.x u • c + ev E.y u • d + ev E.x v • e + ev E.y v • f

lemma calcPair_val (E : Axes z) (c d e f u v r : V) :
    ev r (calcPair E c d e f u v) =
      fourTerm c d e f r (ev E.x u) (ev E.y u) (ev E.x v) (ev E.y v) := by
  simp only [calcPair,map_add,map_smul,fourTerm,smul_eq_mul]
  ring

namespace Product
variable (T : Product h z E c d e f)
include T

lemma error (u v : V) :
    expand₂ E u v -
    tensorVecQ (ev z u • E.b + ev z v • E.a - calcPair E c d e f u v) E.d ∈ opKerQ h := by
  have h₁ := (T.bb.scale_right (ev E.x u)).legal
  have h₂ := (T.ba.scale_right (ev E.y u)).legal
  have h₃ := (T.ab.scale_right (ev E.x v)).legal
  have h₄ := (T.aa.scale_right (ev E.y v)).legal
  have hh := (opKerQ h).add_mem ((opKerQ h).add_mem h₁ h₂) ((opKerQ h).add_mem h₃ h₄)
  have hu := congrArg (tensorVecQ E.b) (point_exists E u)
  have hv := congrArg (tensorVecQ E.a) (point_exists E v)
  convert hh using 1
  simp only [expand₂,calcPair,Axes.point,tensor_sub_left,tensor_add_left,tensor_scale_left,
    tensor_scale_right,tensor_add_right] at hu hv ⊢
  linear_combination (norm := module) hu + hv

lemma error_zero (u v : V) :
    expand₂ E u v ∈ opKerQ h ↔ ev z u • E.b + ev z v • E.a = calcPair E c d e f u v := by
  have hh := T.error u v
  constructor
  · intro hm
    apply sub_eq_zero.mp
    apply T.off.no_back
    · simp only [map_sub,map_add,map_smul,E.zb,E.za,calcPair,T.bb.binary,T.ba.binary,
        T.ab.binary,T.aa.binary,smul_zero,add_zero,sub_zero]
    simpa only [sub_sub_cancel] using (opKerQ h).sub_mem hm hh
  intro he
  rwa [he,sub_self,tensor_zero_l,sub_zero] at hh

lemma pair (u v : V) :
    expand₂ E u v ∈ opKerQ h ↔
      ev z u = fourTerm c d e f E.x (ev E.x u) (ev E.y u) (ev E.x v) (ev E.y v) ∧
      ev z v = fourTerm c d e f E.y (ev E.x u) (ev E.y u) (ev E.x v) (ev E.y v) := by
  rw [T.error_zero,← calcPair_val,← calcPair_val]
  constructor
  · intro he
    simp only [← he,map_add,map_smul,E.xb,E.xa,E.yb,E.ya,smul_eq_mul,mul_one,mul_zero,
      add_zero,zero_add,and_self]
  rintro ⟨ha,hb⟩
  apply physical_eq E
  · rw [map_add,map_smul,map_smul,E.xb,E.xa,smul_zero,add_zero,smul_eq_mul,mul_one,ha]
  · rw [map_add,map_smul,map_smul,E.yb,E.ya,smul_zero,zero_add,smul_eq_mul,mul_one,hb]
  simp only [calcPair,map_add,map_smul,E.zb,E.za,T.bb.binary,T.ba.binary,T.ab.binary,
    T.aa.binary,smul_zero,add_zero]

end Product

def glued (E : Axes z) (F G : GS h n) : QState 3 (Fin (n+1)) :=
  prepend E.b F.val + prepend E.a G.val

lemma glued_front (E : Axes z) (F G : GS h n) (i : Fin 3) :
    QEnd.front (glued E F G) i = E.b i • F.val + E.a i • G.val := by
  funext t
  simp only [glued,QEnd.front,Pi.add_apply,prepend_cons,Pi.smul_apply,smul_eq_mul]

lemma glued_pair (E : Axes z) (F G : GS h (n+1)) (t : Fin n → Fin 3) :
    firstPair (glued E F G) t = expand₂ E (letter F.val t) (letter G.val t) := by
  funext p
  simp only [glued,expand₂,firstPair,Pi.add_apply,prepend_cons,letter,tensorVecQ]

lemma glued_cut {F G : GS h n} {hm : glued E F G ∈ GroundSpace1DOpenQ h (n+1)} (x : V) :
    cut h n x ⟨glued E F G,hm⟩ = ev x E.b • F + ev x E.a • G := by
  apply Subtype.ext
  funext t
  simp only [cut_apply,glued,Pi.add_apply,prepend_cons,Submodule.coe_add,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,ev_apply,Finset.sum_mul,mul_assoc,
    mul_add,Finset.sum_add_distrib]

lemma scalar_cut (F : GS h (n+1)) (x : V) (t : Fin n → Fin 3) :
    (cut h n x F).val t = ev x (letter F.val t) := rfl

lemma glue_eq (E : Axes z) (Φ : B h z (n+1)) :
    Φ.val.val = glued E (cut h n E.x Φ.val) (cut h n E.y Φ.val) := by
  funext t
  have he := point_exists E (letter Φ.val.val (Fin.tail t))
  rw [← scalar_cut,← scalar_cut,← scalar_cut,on_plane,Axes.point,Submodule.coe_zero,
    Pi.zero_apply,zero_smul,add_zero] at he
  have ht := congrFun he (t 0)
  simp only [letter,Fin.cons_self_tail] at ht
  simpa only [glued,prepend,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using ht

def value (E : Axes z) (c d e f w : V) (F G : GS h (n+1)) :=
  fourTerm c d e f w (cut h n E.x F) (cut h n E.y F) (cut h n E.x G) (cut h n E.y G)

lemma value_eval (E : Axes z) (c d e f w : V) (F G : GS h (n+1)) (t : Fin n → Fin 3) :
    (value E c d e f w F G).val t = fourTerm c d e f w (ev E.x (letter F.val t))
      (ev E.y (letter F.val t)) (ev E.x (letter G.val t)) (ev E.y (letter G.val t)) := by
  simp only [value,fourTerm,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.smul_apply,
    Pi.add_apply,scalar_cut]


namespace Product
variable (T : Product h z E c d e f)
include T

lemma legal (F G : GS h (n+1)) :
    glued E F G ∈ GroundSpace1DOpenQ h (n+2) ↔
    cut h n z F = value E c d e f E.x F G ∧ cut h n z G = value E c d e f E.y F G := by
  constructor
  · intro hm
    have ht (t : Fin n → Fin 3) := firstPair_mem hm t
    simp only [glued_pair,T.pair] at ht
    constructor
    · apply Subtype.ext
      funext t
      rw [scalar_cut,value_eval]
      exact (ht t).1
    apply Subtype.ext
    funext t
    rw [scalar_cut,value_eval]
    exact (ht t).2
  rintro ⟨ha,hb⟩
  apply ground_of_firstPair
  · intro i
    rw [glued_front]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ F.property) (Submodule.smul_mem _ _ G.property)
  intro t
  rw [glued_pair,T.pair,← value_eval E c d e f E.x F G t,← value_eval E c d e f E.y F G t,
    ← ha,← hb,scalar_cut,scalar_cut]
  exact ⟨rfl,rfl⟩

lemma front (Φ : B h z (n+2)) :
    cut h n z (cut h (n+1) E.x Φ.val) =
      value E c d e f E.x (cut h (n+1) E.x Φ.val) (cut h (n+1) E.y Φ.val) ∧
    cut h n z (cut h (n+1) E.y Φ.val) =
      value E c d e f E.y (cut h (n+1) E.x Φ.val) (cut h (n+1) E.y Φ.val) :=
  (T.legal _ _).mp (by rw [← glue_eq]; exact Φ.val.property)

lemma value_strip (F G : GS h (n+1)) (w : V) :
    value E c d e f w (T.off.strip (n+1) F).val (T.off.strip (n+1) G).val =
      value E c d e f w F G := by
  simp only [value,T.off.binary_read _ E.xd,T.off.binary_read _ E.yd]

lemma jump_data (Φ : B h z (n+2)) :
    (T.off.jump E.x n Φ).val = value E c d e f E.x (T.off.read E.x _ Φ).val
      (T.off.read E.y _ Φ).val ∧
    (T.off.jump E.y n Φ).val = value E c d e f E.y (T.off.read E.x _ Φ).val
      (T.off.read E.y _ Φ).val := by
  rw [T.off.read_val,T.off.read_val,T.value_strip,T.value_strip]
  exact T.front Φ

lemma combine (F G : B h z (n+1)) :
    (∃ Φ : B h z (n+2), T.off.read E.x _ Φ = F ∧ T.off.read E.y _ Φ = G) ↔
    value E c d e f E.x F.val G.val ∈ D h n z ∧ value E c d e f E.y F.val G.val ∈ D h n z := by
  constructor
  · rintro ⟨Φ,rfl,rfl⟩
    rw [← (T.jump_data Φ).1,← (T.jump_data Φ).2]
    exact ⟨Subtype.property _,Subtype.property _⟩
  rintro ⟨ha,hb⟩
  let A : B h z n := ⟨_,ha⟩
  let C : B h z n := ⟨_,hb⟩
  let U := F.val + T.off.pad n A
  let W := G.val + T.off.pad n C
  have hu : T.off.strip (n+1) U = F := by
    rw [show U = F.val + T.off.pad n A from rfl,map_add,T.off.strip_on,T.off.strip_pad,add_zero]
  have hw : T.off.strip (n+1) W = G := by
    rw [show W = G.val + T.off.pad n C from rfl,map_add,T.off.strip_on,T.off.strip_pad,add_zero]
  have hl : glued E U W ∈ GroundSpace1DOpenQ h (n+2) := by
    rw [T.legal,← T.value_strip,← T.value_strip U W E.y,hu,hw]
    change cut h n z U = A.val ∧ cut h n z W = C.val
    simp only [U,W,map_add,on_plane,T.off.pad_read,T.off.norm,one_smul,zero_add,and_self]
  let Ψ : GS h (n+2) := ⟨_,hl⟩
  have hh (w : V) : cut h (n+1) w Ψ = ev w E.b • U + ev w E.a • W := glued_cut _
  have hz : Ψ ∈ D h (n+2) z := by
    rw [mem_plane,hh,E.zb,E.za,zero_smul,zero_smul,add_zero]
  refine ⟨⟨Ψ,hz⟩,?_,?_⟩
  · change T.off.strip _ (cut h (n+1) E.x Ψ) = F
    rw [hh,E.xb,E.xa,one_smul,zero_smul,add_zero,hu]
  change T.off.strip _ (cut h (n+1) E.y Ψ) = G
  rw [hh,E.yb,E.ya,zero_smul,one_smul,zero_add,hw]

lemma pair_free (F G : B h z 1) :
    ∃ Φ : B h z 2, T.off.read E.x _ Φ = F ∧ T.off.read E.y _ Φ = G :=
  (T.combine F G).mpr ⟨Submodule.mem_top,Submodule.mem_top⟩

lemma detect (Φ : B h z (n+1)) (hx : T.off.read E.x _ Φ = 0) (hy : T.off.read E.y _ Φ = 0) :
    Φ = 0 := by
  have hh : cut h n E.x Φ.val = 0 ∧ cut h n E.y Φ.val = 0 := by
    cases n with
    | zero => exact ⟨congrArg Subtype.val hx,congrArg Subtype.val hy⟩
    | succ n =>
      have hm := T.jump_data Φ
      simp only [hx,hy,Submodule.coe_zero,value,fourTerm,map_zero,smul_zero,add_zero] at hm
      have h₁ : T.off.jump E.x n Φ = 0 := Subtype.ext hm.1
      have h₂ : T.off.jump E.y n Φ = 0 := Subtype.ext hm.2
      rw [T.off.restore,T.off.restore Φ E.y,hx,hy,h₁,h₂,map_zero,Submodule.coe_zero,add_zero]
      exact ⟨rfl,rfl⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [glue_eq E Φ,hh.1,hh.2]
  funext t
  simp [glued,prepend]

def pairExpr (T : Product h z E c d e f) (w : V) (Φ : B h z (n+2)) :=
  fourTerm c d e f w
    (T.off.read E.x _ (T.off.read E.x _ Φ)) (T.off.read E.y _ (T.off.read E.x _ Φ))
    (T.off.read E.x _ (T.off.read E.y _ Φ)) (T.off.read E.y _ (T.off.read E.y _ Φ))

lemma jump_pair (Φ : B h z (n+2)) :
    T.off.jump E.x n Φ = T.pairExpr E.x Φ ∧ T.off.jump E.y n Φ = T.pairExpr E.y Φ := by
  have hp (w : V) :
      T.off.strip n (value E c d e f w (T.off.read E.x _ Φ).val (T.off.read E.y _ Φ).val) =
        T.pairExpr w Φ := by
    rw [value,map_four]
    rfl
  have hm := T.jump_data Φ
  constructor
  · rw [← hp,← hm.1,T.off.strip_on]
  rw [← hp,← hm.2,T.off.strip_on]

def cubic (T : Product h z E c d e f) (w : V) (F G : B h z (n+2)) :=
  fourTerm c d e f w (T.pairExpr E.x F) (T.pairExpr E.y F) (T.pairExpr E.x G) (T.pairExpr E.y G)

lemma cubic_val (w : V) (F G : B h z (n+2)) :
    cut h n z (value E c d e f w F.val G.val) = (T.cubic w F G).val := by
  rw [value,map_four,cubic,← (T.jump_pair F).1,← (T.jump_pair F).2,← (T.jump_pair G).1,
    ← (T.jump_pair G).2,four_val]
  rfl

theorem prolong (F G : B h z (n+2)) :
    (∃ Φ : B h z (n+3), T.off.read E.x _ Φ = F ∧ T.off.read E.y _ Φ = G) ↔
      T.cubic E.x F G = 0 ∧ T.cubic E.y F G = 0 := by
  rw [T.combine,mem_plane,mem_plane,T.cubic_val,T.cubic_val]
  exact and_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end Product

namespace Off
variable (O : Off h z E.d)

lemma first_free (O : Off h z E.d) (F G : B h z 0) :
    ∃ Φ : B h z 1, O.read E.x _ Φ = F ∧ O.read E.y _ Φ = G := by
  have hl : glued E F.val G.val ∈ GroundSpace1DOpenQ h 1 := fun _ he => by omega
  let Ψ : GS h 1 := ⟨_,hl⟩
  have hh (w : V) : cut h 0 w Ψ = ev w E.b • F.val + ev w E.a • G.val := glued_cut _
  have hz : Ψ ∈ D h 1 z := by
    rw [mem_plane,hh,E.zb,E.za,zero_smul,zero_smul,add_zero]
  refine ⟨⟨Ψ,hz⟩,?_,?_⟩
  · change O.strip _ (cut h 0 E.x Ψ) = F
    rw [hh,E.xb,E.xa,one_smul,zero_smul,add_zero,O.strip_on]
  change O.strip _ (cut h 0 E.y Ψ) = G
  rw [hh,E.yb,E.ya,zero_smul,one_smul,zero_add,O.strip_on]

end Off

def seed (h : TwoQuditOp 3) (z : V) : B h z 0 :=
  ⟨⟨fun _ => 1,fun i => Fin.elim0 i⟩,Submodule.mem_top⟩

lemma seed_ne (h : TwoQuditOp 3) (z : V) : seed h z ≠ 0 := by
  intro he
  exact one_ne_zero (congrArg (fun v : B h z 0 => v.val.val ![]) he : (1 : ℂ) = 0)

lemma Distinct.product (C : Distinct h z E c e i j) : Product h z E c (i • c) (j • e) e :=
  ⟨⟨C.sq,C.unique,E.zd,C.off⟩,C.bb,C.ba,C.ab,C.aa⟩

lemma Repeated.product (C : Repeated h z E c d l) : Product h z E c 0 d (l • c) :=
  ⟨⟨C.raw.sq,C.raw.unique,E.zd,C.raw.off⟩,C.raw.bb,Entry.pure C.raw.pair,C.raw.ab,C.raw.aa⟩

lemma Distinct.expr (C : Distinct h z E c e i j) (w : V) (F : B h z (n+2)) :
    C.product.pairExpr w F =
      ev w c • (C.product.off.read E.x _ (C.product.off.read E.x _ F) +
        i • C.product.off.read E.y _ (C.product.off.read E.x _ F)) +
      ev w e • (j • C.product.off.read E.x _ (C.product.off.read E.y _ F) +
        C.product.off.read E.y _ (C.product.off.read E.y _ F)) := by
  simp only [Product.pairExpr,fourTerm,map_smul,smul_eq_mul]
  module

lemma Repeated.expr (C : Repeated h z E c d l) (w : V) (F : B h z (n+2)) :
    C.product.pairExpr w F =
      ev w c • (C.product.off.read E.x _ (C.product.off.read E.x _ F) +
        l • C.product.off.read E.y _ (C.product.off.read E.y _ F)) +
      ev w d • C.product.off.read E.x _ (C.product.off.read E.y _ F) := by
  simp only [Product.pairExpr,fourTerm,map_smul,map_zero,smul_eq_mul]
  module

end Mixed


namespace Mixed
variable {E : Axes z} {c d e f : V}

lemma Product.unique (T : Product h z E c d e f) (Φ Ψ : B h z (n+1))
    (hx : T.off.read E.x n Φ = T.off.read E.x n Ψ)
    (hy : T.off.read E.y n Φ = T.off.read E.y n Ψ) : Φ = Ψ := by
  apply sub_eq_zero.mp
  exact T.detect _ (by rw [map_sub,hx,sub_self]) (by rw [map_sub,hy,sub_self])

lemma Product.children (T : Product h z E c d e f) (Φ : B h z (n+3)) :
    T.cubic E.x (T.off.read E.x _ Φ) (T.off.read E.y _ Φ) = 0 ∧
    T.cubic E.y (T.off.read E.x _ Φ) (T.off.read E.y _ Φ) = 0 :=
  (T.prolong _ _).mp ⟨Φ,rfl,rfl⟩

end Mixed

end
end G10
end QR3
end PU2
