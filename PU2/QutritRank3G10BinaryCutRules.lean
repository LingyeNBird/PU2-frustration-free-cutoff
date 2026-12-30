module

public import PU2.QutritRank3G10BinaryCutAxes
public import PU2.QutritRank4Representations

@[expose] public section


/-!
# Preparing the one-sided quadratic rules

Once the last column and the row at the branch have been fixed,
the only remaining terms are xx, xz and zx. The same construction
handles both choices of the first leading product.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {R S M : Pair} {E : Axes z} {d b c p q r : ℂ} {j k : V}

def binRow (x z : V) (d b c : ℂ) : Pair :=
  d • tensorVecQ x x + b • tensorVecQ x z + c • tensorVecQ z x

def rule (E : Axes z) (j : V) (d b c : ℂ) := tensorVecQ j E.y - binRow E.x z d b c

structure Rules (h : TwoQuditOp 3) (z : V) (E : Axes z) (j k : V)
    (d b c p q r : ℂ) : Prop where
  only : OnlySquare h z
  table : Table h z (rule E j d b c) (rule E (E.y-k) p q r)
  branch : Branches h E.a

abbrev Outer (h : TwoQuditOp 3) (z : V) (E : Axes z) :=
  Rules h z E E.x z

abbrev Inner (h : TwoQuditOp 3) (z : V) (E : Axes z) :=
  Rules h z E z E.x

lemma binary_only (E : Axes z) (ha : firstEval E.a M = 0)
    (hl : lastEval E.a M = 0) (hd : ev E.d (firstEval E.d M) = 0) :
    ∃ d b c, M = binRow E.x z d b c := by
  have he (x : V) : ev E.a (firstEval x M) = 0 := by rw [← ev_swap_pair,hl,map_zero]
  have h₁ := E.expand (firstEval E.b M)
  have h₂ := E.expand (firstEval E.d M)
  rw [he,zero_smul,add_zero] at h₁
  rw [he,hd,zero_smul,zero_smul,add_zero,add_zero] at h₂
  refine ⟨ev E.b (firstEval E.b M),ev E.d (firstEval E.b M),ev E.b (firstEval E.d M),?_⟩
  calc
    _ = _ := E.pair_rows M
    _ = _ := by
      conv_lhs => rw [ha,h₁,h₂,tensor_zero_r,add_zero,tensor_add_right,
        tensor_scale_right,tensor_scale_right,tensor_scale_right]
      rfl

lemma rule_of_column (E : Axes z) (j : V) (ha : firstEval E.a M = ev E.a j • E.y)
    (hl : lastEval E.a M = j) :
    ∃ d b c, E.normalized M = rule E j d b c := by
  obtain ⟨d,b,c,he⟩ := binary_only E (M := tensorVecQ j E.y - E.normalized M)
    (by rw [map_sub,firstEval_tensor,E.norm_a,ha,sub_self])
    (by rw [map_sub,lastEval_tensor,E.ay,one_smul,E.norm_la,hl,sub_self])
    (by rw [map_sub,firstEval_tensor,map_sub,map_smul,E.dy,smul_zero,E.norm_d,sub_self])
  exact ⟨d,b,c,by rw [rule,← he,sub_sub_cancel]⟩

lemma Chart.rules (H : Chart h z E R S) :
    ∃ d b c p q r, Outer h z E d b c p q r ∨ Inner h z E d b c p q r := by
  have hh (j k : V) (hj : ev E.a j = 0) (hk : ev E.a k = 0)
      (hr : lastEval E.a R = j) (hs : lastEval E.a S = E.y - k) :
      ∃ d b c p q r, Rules h z E j k d b c p q r := by
    obtain ⟨d,b,c,h₁⟩ := rule_of_column E j (by rw [hj,zero_smul,H.clear]) hr
    obtain ⟨p,q,r,h₂⟩ := rule_of_column E _ (by rw [map_sub,E.ay,hk,sub_zero,one_smul,H.unit]) hs
    exact ⟨d,b,c,p,q,r,H.only,by rw [← h₁,← h₂]; exact E.table_normal H.table,H.branch⟩
  rcases H.ends with ⟨hr,hs⟩ | ⟨hr,hs⟩
  · obtain ⟨_,_,_,_,_,_,G⟩ := hh _ _ E.ax E.az hr hs
    exact ⟨_,_,_,_,_,_,Or.inl G⟩
  obtain ⟨_,_,_,_,_,_,G⟩ := hh _ _ E.az E.ax hr hs
  exact ⟨_,_,_,_,_,_,Or.inr G⟩

def readBin (E : Axes z) (u v : V) (d b c : ℂ) : ℂ :=
  d * (ev E.x u * ev E.x v) + b * (ev E.x u * ev z v) + c * (ev z u * ev E.x v)

lemma read_rule (E : Axes z) (j : V) (d b c : ℂ) (u v : V) :
    rule E j d b c ⬝ᵥ tensorVecQ u v = ev j u * ev E.y v - readBin E u v d b c := by
  simp only [rule,binRow,sub_dotProduct,add_dotProduct,smul_dotProduct,product_eval,
    smul_eq_mul,readBin]

namespace Rules
variable (D : Rules h z E j k d b c p q r)
include D

lemma edge (u v : V) : tensorVecQ u v ∈ opKerQ h ↔
    ev z u * ev z v = 0 ∧ ev j u * ev E.y v = readBin E u v d b c ∧
    (ev E.y u - ev k u) * ev E.y v = readBin E u v p q r := by
  rw [D.table.pair,product_eval,read_rule,read_rule,sub_eq_zero,sub_eq_zero,
    ev_comm (E.y-k),map_sub,ev_comm u E.y,ev_comm u k]

lemma branch_head (hj : ev E.a j = 0) (hk : ev E.a k = 0) :
    succ h E.a = LinearMap.ker (ev E.y) := by
  ext v
  simp [mem_succ,D.edge,E.za,ev_comm j E.a,hj,E.ya,ev_comm k E.a,hk,readBin,E.xa]

lemma incoming : Inbound h E.a E.a := root D.only.sq.base E.na D.branch


end Rules

def quad {F : Type*} [Ring F] [Algebra ℂ F] (X Z : F) (d b c : ℂ) : F :=
  d • (X*X) + b • (X*Z) + c • (Z*X)

open QSkew

lemma word_rule (hr : rule E j d b c ∈ rowSpaceQ h) :
    gen h j * gen h E.y = quad (gen h E.x) (gen h z) d b c := by
  apply coeff_ext
  intro ψ m s
  have hh := (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp (firstPair_mem (ψ (m+2)).property s) _ hr
  rw [rule,sub_dotProduct,sub_eq_zero,binRow,add_dotProduct,add_dotProduct,
    smul_dotProduct,smul_dotProduct,smul_dotProduct] at hh
  simp only [quad,map_add,map_smul,coeff_pair,val₂_sum]
  exact hh

namespace Rules
variable (D : Rules h z E j k d b c p q r)
include D

lemma equations :
    gen h z * gen h z = 0 ∧
    gen h j * gen h E.y = quad (gen h E.x) (gen h z) d b c ∧
    (gen h E.y - gen h k) * gen h E.y = quad (gen h E.x) (gen h z) p q r :=
  ⟨mul_zero_of_vanish D.only.sq.vanish,word_rule D.table.fst,by simpa only [map_sub] using word_rule D.table.snd⟩

lemma model {F : Type*} [Ring F] [Algebra ℂ F] {f : V →ₗ[ℂ] F}
    (h₁ : f z * f z = 0)
    (h₂ : f j * f E.y = quad (f E.x) (f z) d b c)
    (h₃ : (f E.y - f k) * f E.y = quad (f E.x) (f z) p q r) :
    ProductOK h f := by
  intro φ
  rw [D.table.pair]
  simp only [rule,binRow,sub_dotProduct,add_dotProduct,smul_dotProduct,
    ← val₂_sum,factors_eval,map_sub,h₁,h₂,h₃,quad,map_zero,map_add,map_smul,sub_self,and_self]

end Rules

end
end G10
end QR3
end PU2
