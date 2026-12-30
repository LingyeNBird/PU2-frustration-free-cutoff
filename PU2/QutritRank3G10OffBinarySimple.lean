module

public import PU2.QutritRank3G10OffBinaryRanks

@[expose] public section


/-!
# Two simple roots in binary coordinates

The maps L and R are the coefficients of the two independent
output lines of multiplication. Each of the two child tests uses a
single linear combination of these maps. The two children can be
chosen separately. This gives the rank bound and, when both mixed
coefficients are nonzero, the parity test.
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

namespace Node

def lo (C : Node h z E) (i : ℂ) (n : ℕ) := C.X n + i • C.Y n
def hi (C : Node h z E) (j : ℂ) (n : ℕ) := j • C.X n + C.Y n
def L (C : Node h z E) (i : ℂ) (n : ℕ) := (C.lo i n).comp (C.X (n+1))
def R (C : Node h z E) (j : ℂ) (n : ℕ) := (C.hi j n).comp (C.Y (n+1))
def test (C : Node h z E) (i j p q : ℂ) (n : ℕ) := p • C.L i n + q • C.R j n
def both (C : Node h z E) (i j : ℂ) (n : ℕ) :=
  LinearMap.ker (C.L i n) ⊓ LinearMap.ker (C.R j n)

lemma lo_val (C : Node h z E) (i : ℂ) (F : B h z (n+1)) :
    C.lo i _ F = C.X _ F + i • C.Y _ F := rfl

lemma hi_val (C : Node h z E) (j : ℂ) (F : B h z (n+1)) :
    C.hi j _ F = j • C.X _ F + C.Y _ F := rfl

lemma L_val (C : Node h z E) (i : ℂ) (F : B h z (n+2)) :
    C.L i _ F = C.X _ (C.X _ F) + i • C.Y _ (C.X _ F) := rfl

lemma R_val (C : Node h z E) (j : ℂ) (F : B h z (n+2)) :
    C.R j _ F = j • C.X _ (C.Y _ F) + C.Y _ (C.Y _ F) := rfl

lemma test_val (C : Node h z E) (i j p q : ℂ) (F : B h z (n+2)) :
    C.test i j p q _ F = p • C.L i _ F + q • C.R j _ F := rfl

lemma both_mem (C : Node h z E) (i j : ℂ) (F : B h z (n+2)) :
    F ∈ C.both i j n ↔ C.L i n F = 0 ∧ C.R j n F = 0 := Iff.rfl

lemma turn_L (C : Node h z E) (j : ℂ) (n : ℕ) :
    C.turn.L j n = C.R j n := by
  apply LinearMap.ext
  intro F
  rw [L_val,R_val,add_comm]
  rfl

lemma turn_R (C : Node h z E) (i : ℂ) (n : ℕ) :
    C.turn.R i n = C.L i n := by
  apply LinearMap.ext
  intro F
  rw [L_val,R_val,add_comm]
  rfl

lemma turn_test (C : Node h z E) (i j p q : ℂ) (n : ℕ) :
    C.turn.test j i q p n = C.test i j p q n := by
  rw [test,test,C.turn_L,C.turn_R]
  exact add_comm _ _

end Node

structure Diagonal (C : Node h z E) (i j p q r s : ℂ) : Prop where
  li : 1-i*j ≠ 0
  det : p*s-q*r ≠ 0
  left : i = 0 → q ≠ 0
  right : j = 0 → r ≠ 0
  rule : ∀ {n} (F G : B h z (n+2)), C.joins F G ↔
    C.test i j p q n F = 0 ∧ C.test i j r s n G = 0

namespace Diagonal
variable (H : Diagonal C i j p q r s)
include H

lemma flip : Diagonal C.turn j i s r q p where
  li := by rw [mul_comm]; exact H.li
  det := by rw [mul_comm s,mul_comm r]; exact H.det
  left := H.right
  right := H.left
  rule F G := by rw [C.turn_joins,H.rule,C.turn_test,C.turn_test,and_comm]

lemma left_eq (F : B h z (n+3)) : C.test i j p q _ (C.X _ F) = 0 :=
  ((H.rule _ _).mp (C.actual F)).1

lemma right_eq (F : B h z (n+3)) : C.test i j r s _ (C.Y _ F) = 0 :=
  ((H.rule _ _).mp (C.actual F)).2

lemma p_ne : p ≠ 0 := by
  intro hp
  apply C.no_constant
  intro n F hy
  rw [H.rule,C.test_val,C.R_val,hy,hp]
  simp

lemma s_ne : s ≠ 0 := H.flip.p_ne


lemma crossing : q ≠ 0 ∨ r ≠ 0 := by
  by_contra! he
  have hh (n : ℕ) : ∃ F G : B h z (n+2), F ≠ 0 ∧ G ≠ 0 ∧ C.X _ F = 0 ∧ C.Y _ G = 0 := by
    induction n with
    | zero =>
      obtain ⟨F,hf,hx⟩ := C.turn.two_X
      obtain ⟨G,hg,hy⟩ := C.two_X
      exact ⟨F,G,hf,hg,hx,hy⟩
    | succ n ih =>
      obtain ⟨F,G,hf,hg,hx,hy⟩ := ih
      have h₁ : C.joins 0 G := by
        rw [H.rule,C.test_val i j r s,C.R_val,hy,he.2]
        simp
      have h₂ : C.joins F 0 := by
        rw [H.rule,C.test_val i j p q,C.L_val,hx,he.1]
        simp
      obtain ⟨F',hx',h₃⟩ := h₁
      obtain ⟨G',h₄,hy'⟩ := h₂
      exact ⟨F',G',fun hh => hg (by rw [← h₃,hh,map_zero]),
        fun hh => hf (by rw [← h₄,hh,map_zero]),hx',hy'⟩
  obtain ⟨m,hm,hm'⟩ := C.O.distant 2
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  obtain ⟨F,_,hn,_⟩ := hh n
  exact hn (size_zero.mp hm' F)

lemma splice (F G : B h z (n+2)) :
    C.joins (C.X _ F) (C.Y _ G) := by
  cases n with
  | zero => exact C.two _ _
  | succ n => exact (H.rule _ _).mpr ⟨H.left_eq F,H.right_eq G⟩

lemma separate (F G : B h z (n+2)) :
    ∃ A : B h z (n+2), C.L i n A = C.L i n F ∧ C.R j n A = C.R j n G := by
  obtain ⟨A,hx,hy⟩ := H.splice F G
  exact ⟨A,by rw [C.L_val,C.L_val,hx],by rw [C.R_val,C.R_val,hy]⟩

lemma sizes (n : ℕ) :
    size h z (n+3) = finrank ℂ (LinearMap.ker (C.test i j p q n)) +
      finrank ℂ (LinearMap.ker (C.test i j r s n)) :=
  C.size_pair H.rule

lemma even (hq : q ≠ 0) (hr : r ≠ 0) (n : ℕ) : Even (size h z (n+3)) := by
  have he : LinearMap.range (C.test i j p q n) = LinearMap.range (C.test i j r s n) :=
    (range_sum _ _ _ _ H.p_ne hq H.separate).trans
      (range_sum _ _ _ _ hr H.s_ne H.separate).symm
  rw [H.sizes,same_nullity _ _ he]
  exact ⟨_,rfl⟩

lemma common (F : B h z (n+2)) (hx : C.test i j p q n F = 0)
    (hy : C.test i j r s n F = 0) : F ∈ C.both i j n :=
  (C.both_mem _ _ _).mpr (linear_eliminate H.det hx hy)

lemma in_both (F : B h z (n+3)) (ht : C.O.read (E.x+E.y) _ F = 0) :
    C.Y _ F ∈ C.both i j n := by
  rw [C.read_sum] at ht
  have hm := H.left_eq F
  rw [eq_neg_of_add_eq_zero_left ht,map_neg,neg_eq_zero] at hm
  exact H.common _ hm (H.right_eq F)

lemma growth (n : ℕ) : size h z (n+3) ≤ size h z (n+2) + finrank ℂ (C.both i j n) :=
  C.forcing_le _ _ C.sum_detect H.in_both

lemma inject (hz : finrank ℂ (C.both i j n) = 0) :
    Function.Injective (C.O.read (E.x+E.y) (n+2)) := by
  apply C.sum_inject
  intro F he
  have ht := H.in_both F he
  rwa [Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at ht

end Diagonal

namespace Node

def wing (C : Node h z E) (i : ℂ) (n : ℕ) :=
  LinearMap.range (C.X (n+1)) ⊓ LinearMap.ker (C.lo i n)

def count (C : Node h z E) (i : ℂ) (n : ℕ) := finrank ℂ (C.wing i (n-2))

lemma count_eq (C : Node h z E) (i : ℂ) (n : ℕ) :
    C.count i (n+2) = finrank ℂ (C.wing i n) := by
  rw [count,Nat.add_sub_cancel]

lemma wing_mem (C : Node h z E) (i : ℂ) (F : B h z (n+1)) :
    F ∈ C.wing i n ↔ (∃ G : B h z (n+2), C.X _ G = F) ∧ C.lo i _ F = 0 := Iff.rfl

lemma common_bound (C : Node h z E) (i j : ℂ) (n : ℕ) :
    finrank ℂ (C.both i j n) ≤ C.count i (n+2) + C.turn.count j (n+2) := by
  rw [count_eq,count_eq]
  apply common_le _ _ (C.X _) (C.Y _) _ C.detect
  intro F hf
  obtain ⟨ha,hb⟩ := (C.both_mem _ _ _).mp hf
  refine ⟨(C.wing_mem _ _).mpr ⟨⟨F,rfl⟩,ha⟩,(C.turn.wing_mem _ _).mpr ⟨⟨F,rfl⟩,?_⟩⟩
  rw [C.turn.lo_val,add_comm]
  exact hb

lemma wing_read (C : Node h z E) {F : B h z (n+1)} (he : F ∈ C.wing i n) :
    C.X _ F = -i • C.Y _ F := by
  have ht := ((C.wing_mem _ _).mp he).2
  rw [C.lo_val,add_eq_zero_iff_eq_neg,← neg_smul] at ht
  exact ht

lemma wing_detect (C : Node h z E) (F : B h z (n+1)) (he : F ∈ C.wing i n)
    (hy : C.Y _ F = 0) : F = 0 :=
  C.detect F (by rw [C.wing_read he,hy,smul_zero]) hy

lemma small (C : Node h z E) (i : ℂ) : C.count i 2 ≤ 1 := by
  have ht := line_inj (C.wing i 0) (C.Y 0) ⊤ C.wing_detect (fun _ _ => Submodule.mem_top)
  rw [finrank_top] at ht
  exact ht.trans (size_zero_site h z).le

end Node

def coordLine (C : Node h z E) (a b : ℂ) (n : ℕ) :=
  LinearMap.ker (a • C.X n + b • C.Y n)

lemma line_one (C : Node h z E) {a b : ℂ} (ha : a ≠ 0 ∨ b ≠ 0) :
    finrank ℂ (coordLine C a b 0) ≤ 1 := by
  have hd (F : B h z 1) (hf : F ∈ coordLine C a b 0) :
      a • C.X 0 F + b • C.Y 0 F = 0 := hf
  have he : finrank ℂ (⊤ : Submodule ℂ (B h z 0)) = 1 :=
    (finrank_top ℂ _).trans (size_zero_site h z)
  rcases ha with ha|hb
  · refine (line_inj _ (C.Y 0) ⊤ ?_ (fun _ _ => Submodule.mem_top)).trans he.le
    intro F hf hy
    have ht := hd F hf
    rw [hy,smul_zero,add_zero] at ht
    exact C.detect F (cancel ha ht) hy
  refine (line_inj _ (C.X 0) ⊤ ?_ (fun _ _ => Submodule.mem_top)).trans he.le
  intro F hf hx
  have ht := hd F hf
  rw [hx,smul_zero,zero_add] at ht
  exact C.detect F hx (cancel hb ht)

def slopeX (i j p q : ℂ) := q*j-p*i
def slopeY (i p q : ℂ) := q-p*i*i

namespace Diagonal
variable (H : Diagonal C i j p q r s)
include H

lemma wing_eq (F : B h z (n+2)) :
    F ∈ C.wing i (n+1) ↔ C.lo i _ F = 0 ∧ C.test i j p q n F = 0 := by
  rw [C.wing_mem]
  constructor
  · rintro ⟨⟨G,rfl⟩,he⟩
    exact ⟨he,H.left_eq G⟩
  rintro ⟨he,ht⟩
  obtain ⟨G,hg,_⟩ := (H.rule F 0).mpr ⟨ht,map_zero _⟩
  exact ⟨⟨G,hg⟩,he⟩

lemma slope_ne : slopeX i j p q ≠ 0 ∨ slopeY i p q ≠ 0 := by
  by_contra! hh
  unfold slopeX slopeY at hh
  have hq : q = 0 := by
    apply mul_right_cancel₀ H.li
    linear_combination hh.2 - i*hh.1
  have ht := hh.1
  rw [hq,zero_mul,zero_sub,neg_eq_zero] at ht
  exact H.left ((mul_eq_zero.mp ht).resolve_left H.p_ne) hq

omit H in
lemma line_eval {F : B h z (n+2)} (hx : C.X _ F = -i • C.Y _ F) (j p q : ℂ) :
    C.test i j p q n F =
      slopeX i j p q • C.X n (C.Y _ F) + slopeY i p q • C.Y n (C.Y _ F) := by
  rw [C.test_val,C.L_val,C.R_val,hx,map_smul,map_smul]
  unfold slopeX slopeY
  module

lemma wing_line {F : B h z (n+2)} (hf : F ∈ C.wing i (n+1)) :
    slopeX i j p q • C.X n (C.Y _ F) + slopeY i p q • C.Y n (C.Y _ F) = 0 := by
  rw [← line_eval (C.wing_read hf)]
  exact ((H.wing_eq F).mp hf).2

lemma third : C.count i 3 ≤ 1 :=
  (line_inj (C.wing i 1) (C.Y 1) (coordLine C (slopeX i j p q) (slopeY i p q) 0) C.wing_detect (fun _ h => H.wing_line h)).trans
    (line_one C H.slope_ne)

lemma finite_path : TwoPaths.FinitePath (C.count i) := by
  refine ⟨C.small _,H.third,stops_sub C.O ?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  rw [C.count_eq,show k+2-1 = k+1 by omega]
  exact Submodule.finrank_le _

lemma inner {F : B h z (n+3)} (hf : F ∈ C.wing i (n+2)) (hi : i ≠ 0) :
    C.Y _ F ∈ C.both i j n := by
  have he := H.left_eq F
  rw [C.wing_read hf,map_smul] at he
  exact H.common _ (cancel (neg_ne_zero.mpr hi) he) (H.right_eq F)

lemma follow {F : B h z (n+2)} (hx : C.X _ F = -i • C.Y _ F)
    (he : slopeX i j p q • C.X n (C.Y _ F) + slopeY i p q • C.Y n (C.Y _ F) = 0) :
    F ∈ C.wing i (n+1) := by
  rw [H.wing_eq,C.lo_val,hx,neg_smul,neg_add_cancel,line_eval hx,he]
  exact ⟨rfl,rfl⟩

end Diagonal
end Mixed


namespace Mixed.Diagonal
variable {E : Axes z} {C : Node h z E} {i j p q r s : ℂ}
variable (H : Diagonal C i j p q r s)
include H

lemma flexible {F : B h z (n+2)} (hf : F ∈ C.both i j n) (a b : ℂ) : C.joins (a • F) (b • F) := by
  obtain ⟨h₁,h₂⟩ := (C.both_mem _ _ _).mp hf
  rw [H.rule,map_smul,map_smul,C.test_val,C.test_val,h₁,h₂]
  simp

lemma parent {F : B h z (n+1)} (hf : F ∈ C.wing i n) :
    ∃ G : B h z (n+2), G ∈ C.both i j n ∧ C.X _ G = F ∧ C.Y _ G = 0 := by
  obtain ⟨⟨U,rfl⟩,hu⟩ := (C.wing_mem _ _).mp hf
  obtain ⟨G,hx,hy⟩ := H.splice U 0
  rw [map_zero] at hy
  refine ⟨G,(C.both_mem _ _ _).mpr ⟨?_,?_⟩,hx,hy⟩
  · change C.lo i _ (C.X _ G) = 0
    rwa [hx]
  change C.hi j _ (C.Y _ G) = 0
  rw [hy,map_zero]

lemma empty_both {F : B h z (n+2)} (hf : F ∈ C.both i j n)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (he : a • C.X _ F + b • C.Y _ F = 0) :
    F = 0 := by
  obtain ⟨h₁,h₂⟩ := (C.both_mem _ _ _).mp hf
  have ht := congrArg (C.lo i n) he
  change C.lo i _ (C.X _ F) = 0 at h₁
  change C.hi j _ (C.Y _ F) = 0 at h₂
  rw [map_add,map_smul,map_smul,map_zero,h₁,smul_zero,zero_add] at ht
  have hh := cancel hb ht
  have hy : C.Y _ F = 0 := by
    rw [C.lo_val] at hh
    rw [C.hi_val] at h₂
    have hl : (1-i*j) • C.Y _ (C.Y _ F) = 0 := by
      linear_combination (norm := module) h₂ - j • hh
    have hk := cancel H.li hl
    exact C.detect _ (by rw [hk,smul_zero,add_zero] at hh; exact hh) hk
  rw [hy,smul_zero,add_zero] at he
  exact C.detect _ (cancel ha he) hy

end Mixed.Diagonal

end
end G10
end QR3
end PU2
