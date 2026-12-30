module

public import PU2.QutritRank3G10OffBinaryCubic
public import PU2.QutritRank3G10OffBinaryRanks

@[expose] public section


/-!
# Repeated-root binary case

The multiplication outputs c and d form a basis. For a binary word
with children F and G, use the combinations xx + λ yy and yx. A
single lift of the first component of the multiplication suffices
for parity. The four-site common kernel vanishes by two applications
of the same one-letter elimination.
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
variable {E : Axes z} {c d e o : V} {i j k l p q r s : ℂ} {C : Node h z E}


lemma Product.node {f : V} (T : Product h z E c d e f) : Node h z E where
  O := T.off
  detect := T.detect
  first := T.off.first_free
  two := T.pair_free
  start := ⟨_,seed_ne _ _⟩

lemma Repeated.tree (D : Repeated h z E c d l) : Node h z E := D.product.node
lemma Distinct.tree (D : Distinct h z E c e i j) : Node h z E := D.product.node

namespace Node

def diag (C : Node h z E) (l : ℂ) (n : ℕ) :=
  (C.X n).comp (C.X (n+1)) + l • (C.Y n).comp (C.Y (n+1))

def offdiag (C : Node h z E) (n : ℕ) := (C.X n).comp (C.Y (n+1))

def output (C : Node h z E) (l p q : ℂ) (n : ℕ) := p • C.diag l n + q • C.offdiag n

lemma diag_val (C : Node h z E) (l : ℂ) (F : B h z (n+2)) :
    C.diag l _ F = C.X _ (C.X _ F) + l • C.Y _ (C.Y _ F) := rfl

lemma offdiag_val (C : Node h z E) (F : B h z (n+2)) :
    C.offdiag _ F = C.X _ (C.Y _ F) := rfl

lemma output_val (C : Node h z E) (l p q : ℂ) (F : B h z (n+2)) :
    C.output l p q _ F = p • C.diag l n F + q • C.offdiag n F := rfl

end Node

structure Double (C : Node h z E) (l p q r s : ℂ) : Prop where
  nl : l ≠ 0
  nq : q ≠ 0
  det : p*s-q*r ≠ 0
  rule : ∀ {n} (F G : B h z (n+2)), C.joins F G ↔
    C.output l p q n F + l • C.output l r s n G = 0 ∧ C.output l p q n G = 0

namespace Repeated
variable (D : Repeated h z E c d l)
include D

lemma expression (w : V) (F : B h z (n+2)) :
    D.product.pairExpr w F = D.tree.output l (ev w c) (ev w d) n F := D.expr w F

lemma test_value (w : V) (F G : B h z (n+2)) :
    D.product.cubic w F G =
      ev w c • (D.tree.output l (ev E.x c) (ev E.x d) n F +
        l • D.tree.output l (ev E.y c) (ev E.y d) n G) +
      ev w d • D.tree.output l (ev E.x c) (ev E.x d) n G := by
  simp only [Product.cubic,fourTerm,D.expression,map_zero,map_smul,smul_eq_mul]
  module

lemma join_rule :
    Double D.tree l (ev E.x c) (ev E.x d) (ev E.y c) (ev E.y d) := by
  refine ⟨D.nl,D.dx,D.nonsingular,?_⟩
  intro n F G
  change (∃ Φ : B h z (n+3), D.product.off.read E.x _ Φ = F ∧
    D.product.off.read E.y _ Φ = G) ↔ _
  rw [D.product.prolong,D.test_value,D.test_value]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact linear_eliminate D.nonsingular h₁ h₂
  rintro ⟨h₁,h₂⟩
  rw [h₁,h₂]
  simp

end Repeated

namespace Double
variable (H : Double C l p q r s)
include H

lemma p_ne : p ≠ 0 := by
  intro he
  apply C.no_constant
  intro n F hf
  rw [H.rule]
  simp only [C.output_val,C.offdiag_val,he,hf,map_zero,smul_zero,zero_smul,add_zero,and_self]

lemma joint {F : B h z (n+2)}
    (hf : C.output l p q n F = 0) (hg : C.output l r s n F = 0) :
    C.diag l n F = 0 ∧ C.offdiag n F = 0 :=
  linear_eliminate H.det hf hg

lemma law (F : B h z (n+3)) :
    C.output l p q n (C.X _ F) + l • C.output l r s n (C.Y _ F) = 0 ∧
    C.output l p q n (C.Y _ F) = 0 :=
  (H.rule _ _).mp (C.actual F)

lemma right_only {F : B h z (n+3)} (hx : C.X _ F = 0) :
    C.diag l n (C.Y _ F) = 0 ∧ C.offdiag n (C.Y _ F) = 0 := by
  obtain ⟨ha,hb⟩ := H.law F
  rw [hx,map_zero,zero_add] at ha
  exact H.joint hb (cancel H.nl ha)

lemma obstruct (F : B h z (n+2)) (h₁ : C.diag l _ F = 0) (h₂ : C.offdiag _ F = 0)
    (he : q • C.X _ F + p • l • C.Y _ F = 0) : F = 0 := by
  rw [C.diag_val] at h₁
  rw [C.offdiag_val] at h₂
  have ht := congrArg (C.X n) he
  rw [map_add,map_smul,map_smul,map_smul,h₂,smul_zero,smul_zero,add_zero,map_zero] at ht
  rw [cancel H.nq ht,zero_add] at h₁
  have hy := C.detect _ h₂ (cancel H.nl h₁)
  rw [hy,smul_zero,smul_zero,add_zero] at he
  exact C.detect F (cancel H.nq he) hy

lemma absent {F : B h z (n+3)} (hx : C.X _ F = 0) (he : C.output l p q _ F = 0) :
    F = 0 := by
  obtain ⟨h₁,h₂⟩ := H.right_only hx
  apply C.detect F hx
  apply H.obstruct _ h₁ h₂
  rw [C.output_val,C.diag_val,C.offdiag_val,hx,map_zero,zero_add] at he
  exact (add_comm _ _).trans he

lemma zero_four {F : B h z (n+4)} (h₁ : C.diag l _ F = 0) (h₂ : C.offdiag _ F = 0) :
    F = 0 := by
  obtain ⟨ha,hb⟩ := H.law F
  have hy := H.absent (show C.X _ (C.Y _ F) = 0 from h₂) hb
  rw [C.diag_val,hy,map_zero,smul_zero,add_zero] at h₁
  rw [hy,map_zero,smul_zero,add_zero] at ha
  exact C.detect _ (H.absent h₁ ha) hy

lemma inject (n : ℕ) : Function.Injective (C.X (n+4)) := by
  rw [injective_iff_map_eq_zero]
  intro F hx
  obtain ⟨h₁,h₂⟩ := H.right_only hx
  exact C.detect _ hx (H.zero_four h₁ h₂)


lemma replace_first (F : B h z (n+2)) : C.joins (C.Y _ F) 0 := by
  cases n with
  | zero => exact C.two _ _
  | succ n =>
    rw [H.rule,(H.law F).2,map_zero,map_zero,smul_zero,add_zero]
    exact ⟨rfl,rfl⟩

lemma lift_component (F : B h z (n+2)) :
    ∃ U, C.output l p q n U = C.offdiag n F := by
  obtain ⟨G,hx,hy⟩ := H.replace_first F
  refine ⟨p⁻¹ • G,?_⟩
  rw [map_smul,C.output_val,C.offdiag_val,C.diag_val,hx,hy,map_zero,map_zero,smul_zero,
    smul_zero,add_zero,add_zero,inv_smul_smul₀ H.p_ne,C.offdiag_val]

lemma output_in_range (F : B h z (n+2)) : C.output l r s n F ∈ LinearMap.range (C.output l p q n) := by
  have hh := LinearMap.mem_range_self (C.output l p q n) F
  have ht : C.offdiag n F ∈ LinearMap.range (C.output l p q n) := H.lift_component F
  rw [C.output_val] at hh ⊢
  have he := (LinearMap.range (C.output l p q n)).sub_mem hh
    ((LinearMap.range (C.output l p q n)).smul_mem q ht)
  rw [add_sub_cancel_right,Submodule.smul_mem_iff _ H.p_ne] at he
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he) (Submodule.smul_mem _ _ ht)

lemma reach (n : ℕ) : LinearMap.range (C.Y (n+2)) = LinearMap.ker (C.output l p q n) := by
  apply le_antisymm
  · rintro _ ⟨F,rfl⟩
    exact LinearMap.mem_ker.mpr (H.law F).2
  intro G hg
  obtain ⟨A,ha⟩ := H.output_in_range G
  have he : C.joins (-l • A) G := by
    rw [H.rule,map_smul,ha,neg_smul,neg_add_cancel]
    exact ⟨rfl,LinearMap.mem_ker.mp hg⟩
  obtain ⟨U,_,hu⟩ := he
  exact ⟨U,hu⟩

lemma horizontal (n : ℕ) :
    finrank ℂ (LinearMap.ker (C.Y (n+2))) = finrank ℂ (LinearMap.ker (C.output l p q n)) := by
  apply kernel_size _ (C.X _) _ (fun U hy hx => C.detect U hx hy)
  intro F
  constructor
  · rintro ⟨U,hy,rfl⟩
    have hh := (H.law U).1
    rw [hy,map_zero,smul_zero,add_zero] at hh
    exact LinearMap.mem_ker.mpr hh
  intro he
  have hh : C.joins F 0 := by
    rw [H.rule,map_zero,map_zero,smul_zero,add_zero]
    exact ⟨LinearMap.mem_ker.mp he,rfl⟩
  obtain ⟨U,hx,hy⟩ := hh
  exact ⟨U,hy,hx⟩

lemma parity (n : ℕ) : Even (size h z (n+3)) := by
  have hh := LinearMap.finrank_range_add_finrank_ker (C.Y (n+2))
  rw [H.reach,H.horizontal] at hh
  exact ⟨_,hh.symm⟩

lemma bound : ¬ IsFF1DOpenQ h 14 := by
  have hi := H.inject 0
  have h₅ := C.O.smaller (by decide) hi (by decide : 0+4 ≤ 4)
  have h₆ := C.O.smaller (by decide) hi (by decide : 0+4 ≤ 5)
  have h₇ := C.O.smaller (by decide) hi (by decide : 0+4 ≤ 6)
  have hh : size h z 7 ≤ 10 := by
    have ht := C.O.four
    simp only [Nat.reduceAdd] at h₅ h₆ h₇
    omega
  apply C.O.pairs_until (H.inject 2) hh
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  exact H.parity _

end Double

theorem Repeated.cutoff (D : Repeated h z E c d l) : ¬ IsFF1DOpenQ h 14 := D.join_rule.bound

/- The distinct-root coefficients in both output coordinates. -/
namespace Distinct

def eval (E : Axes z) (i : ℂ) (v : V) := ev E.x v + i*ev E.y v
def eval' (E : Axes z) (j : ℂ) (v : V) := j*ev E.x v + ev E.y v

variable (D : Distinct h z E c e i j)
include D

lemma eval_det : eval E i c * eval' E j e - eval E i e * eval' E j c ≠ 0 := by
  have ht := mul_ne_zero D.det D.nonsingular
  unfold eval eval'
  intro he
  apply ht
  linear_combination he

lemma left_imp (hi : i = 0) : eval E i e ≠ 0 := by
  rw [eval,hi,zero_mul,add_zero]
  exact D.ex

lemma right_imp (hj : j = 0) : eval' E j c ≠ 0 := by
  rw [eval',hj,zero_mul,zero_add]
  exact D.cy

def xTest (D : Distinct h z E c e i j) (F : B h z (n+2)) :=
  D.product.pairExpr E.x F + i • D.product.pairExpr E.y F
def yTest (D : Distinct h z E c e i j) (F : B h z (n+2)) :=
  j • D.product.pairExpr E.x F + D.product.pairExpr E.y F

lemma split_expr (w : V) (F G : B h z (n+2)) :
    D.product.cubic w F G = ev w c • D.xTest F + ev w e • D.yTest G := by
  simp only [Product.cubic,fourTerm,map_smul,smul_eq_mul,xTest,yTest]
  module

lemma tests (F G : B h z (n+2)) : D.tree.joins F G ↔ D.xTest F = 0 ∧ D.yTest G = 0 := by
  change (∃ Φ : B h z (n+3), D.product.off.read E.x _ Φ = F ∧
    D.product.off.read E.y _ Φ = G) ↔ _
  rw [D.product.prolong,D.split_expr,D.split_expr]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact linear_eliminate D.nonsingular h₁ h₂
  rintro ⟨h₁,h₂⟩
  rw [h₁,h₂]
  simp

lemma read_x (F : B h z (n+2)) :
    D.xTest F = eval E i c • (D.tree.X _ (D.tree.X _ F) + i • D.tree.Y _ (D.tree.X _ F)) +
      eval E i e • (j • D.tree.X _ (D.tree.Y _ F) + D.tree.Y _ (D.tree.Y _ F)) := by
  rw [xTest,D.expr,D.expr]
  unfold Node.X Node.Y eval
  module

lemma read_y (F : B h z (n+2)) :
    D.yTest F = eval' E j c • (D.tree.X _ (D.tree.X _ F) + i • D.tree.Y _ (D.tree.X _ F)) +
      eval' E j e • (j • D.tree.X _ (D.tree.Y _ F) + D.tree.Y _ (D.tree.Y _ F)) := by
  rw [yTest,D.expr,D.expr]
  unfold Node.X Node.Y eval'
  module

end Distinct


lemma normalize_off (A : Square h z) (hs : SimpleOut h z) (hb : ¬ NoSucc h) :
    ∃ o, Off h z o := by
  unfold NoSucc at hb
  push Not at hb
  obtain ⟨v,hv,he⟩ := hb
  change 2 ≤ finrank ℂ (succ h v) at he
  have hn : ev z v ≠ 0 := fun hn => (by decide : ¬ 2 ≤ 1) (he.trans (hs v hv hn))
  let o := (ev z v)⁻¹ • v
  have ht : ev z o = 1 := by
    unfold o
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn]
  have hi : o ≠ 0 := fun hx => zero_ne_one (by rw [← ht,hx,map_zero])
  have hh : succ h v ≤ succ h o := by
    intro x hx
    rw [mem_succ]
    change tensorVecQ ((ev z v)⁻¹ • v) x ∈ opKerQ h
    rw [tensor_scale_left]
    exact Submodule.smul_mem _ _ ((mem_succ _ _ _).mp hx)
  exact ⟨o,A,hs,ht,branch_off A hi (he.trans (Submodule.finrank_mono hh)) (ht.trans_ne one_ne_zero)⟩

def AllDistinct (h : TwoQuditOp 3) (z : V) :=
  ∀ (E : Axes z) (c e : V) (i j : ℂ), Distinct h z E c e i j → ¬ IsFF1DOpenQ h 14

theorem of_distinct (A : Square h z) (hs : SimpleOut h z) (hb : ¬ NoSucc h)
    (hd : AllDistinct h z) : ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨o,O⟩ := normalize_off A hs hb
  rcases classify A hs O.norm O.edge with ⟨E,c,e,i,j,D⟩ | ⟨E,c,d,l,D⟩
  · exact hd _ _ _ _ _ D
  exact D.cutoff

theorem either_distinct (A : Square h z) (hp : ¬NoPred h) (hs : ¬NoSucc h)
    (he : SimpleOut h z ∨ SimpleIn h z)
    (hd : AllDistinct h z) (hr : AllDistinct (revOp h) z) : ¬ IsFF1DOpenQ h 14 := by
  rcases he with ho|hi
  · exact of_distinct A ho hs hd
  exact fun hf => of_distinct A.reverse (simpleOut_rev.mpr hi) ((noSucc_rev _).not.mpr hp)
    hr ((isFF1DOpenQ_revOp_iff h 14).mpr hf)

end Mixed


namespace Mixed

lemma Repeated.dim_bound {E : Axes z} {c d : V} {l : ℂ}
    (D : Repeated h z E c d l) {n : ℕ} (hn : 4 ≤ n) : size h z n ≤ 8 := by
  have H := D.join_rule
  have hi := H.inject 0
  induction n,hn using Nat.le_induction with
  | base => exact D.tree.O.four.le
  | succ n hn ih =>
    exact (D.tree.O.smaller (by decide) hi hn).trans ih

end Mixed

end
end G10
end QR3
end PU2
