module

public import PU2.QutritRank3G10ExtraProdPaths

@[expose] public section


/-!
# Right suffixes of blocks of weights one and two

Kill appends letters to a fixed prefix. Blocks requires a first X
and then n more letters. Because ZZ vanishes this gives a recursion
by the first block X or XZ. The last two lemmas switch back to the
left-oriented Dead test for arbitrary binary words.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Additional
variable {F : Type} [Ring F] {X Y Z U W A B T J : F}
variable {S : Pair} {E : Axes z} {k l p q r s a b i j : ℂ}

def Kill (X Z : F) : ℕ → F → Prop
  | 0, U => U = 0
  | n+1, U => Kill X Z n (U*X) ∧ Kill X Z n (U*Z)

namespace Kill

lemma zero (X Z : F) (n : ℕ) : Kill X Z n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Kill,zero_mul,ih,and_self]

lemma later (h : Kill X Z m A) (hl : m ≤ n) : Kill X Z n A := by
  induction m generalizing A n with
  | zero => rw [Kill] at h; rw [h]; exact zero _ _ _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Kill] at h ⊢
      exact ⟨ih h.1 (by omega),ih h.2 (by omega)⟩

lemma left (h : Kill X Z n A) (B : F) : Kill X Z n (B*A) := by
  induction n generalizing A with
  | zero => rw [Kill] at h ⊢; rw [h,mul_zero]
  | succ n ih =>
    rw [Kill] at h ⊢
    rw [mul_assoc,mul_assoc]
    exact ⟨ih h.1,ih h.2⟩

lemma add (ha : Kill X Z n A) (hb : Kill X Z n B) : Kill X Z n (A+B) := by
  induction n generalizing A B with
  | zero => rw [Kill] at ha hb ⊢; rw [ha,hb,zero_add]
  | succ n ih =>
    rw [Kill] at ha hb ⊢
    rw [add_mul,add_mul]
    exact ⟨ih ha.1 hb.1,ih ha.2 hb.2⟩

lemma smul [Algebra ℂ F] (ha : Kill X Z n A) (k : ℂ) : Kill X Z n (k • A) := by
  induction n generalizing A with
  | zero => rw [Kill] at ha ⊢; rw [ha,smul_zero]
  | succ n ih =>
    rw [Kill] at ha ⊢
    rw [smul_mul_assoc,smul_mul_assoc]
    exact ⟨ih ha.1,ih ha.2⟩

lemma word (h : Kill X Z (m+n) A) (hw : Word X Z Z n W) : Kill X Z m (A*W) := by
  induction hw generalizing m with
  | start => rw [mul_one]; exact h
  | xstep _ ih =>
    rw [← mul_assoc]
    exact (show Kill X Z (m+1) _ from ih (by rw [Nat.add_right_comm]; exact h)).1
  | ystep _ ih =>
    rw [← mul_assoc]
    exact (show Kill X Z (m+1) _ from ih (by rw [Nat.add_right_comm]; exact h)).2
  | zstep _ ih =>
    rw [← mul_assoc]
    exact (show Kill X Z (m+1) _ from ih (by rw [Nat.add_right_comm]; exact h)).2

lemma unroll (h : ∀ W, Word X Z Z n W → W*A = 0) : Dead X Z n A := by
  induction n generalizing A with
  | zero => simpa only [one_mul,Dead] using h 1 .start
  | succ n ih =>
    rw [Dead]
    exact ⟨ih (fun _ hw => by rw [← mul_assoc]; exact h _ (.xstep hw)),
      ih (fun _ hw => by rw [← mul_assoc]; exact h _ (.zstep hw))⟩

lemma dead (h : Kill X Z n 1) : Dead X Z n 1 := by
  apply unroll
  intro W hw
  have hh := word (A := 1) (m := 0) (by rw [zero_add]; exact h) hw
  simpa only [Kill,one_mul,mul_one] using hh

end Kill

def Blocks (X Z : F) (n : ℕ) (A : F) := Kill X Z n (A*X)

namespace Blocks

lemma zero (X Z : F) (n : ℕ) : Blocks X Z n 0 := by
  rw [Blocks,zero_mul]
  exact Kill.zero _ _ _

lemma later (ha : Blocks X Z m A) (hl : m ≤ n) : Blocks X Z n A := Kill.later ha hl

lemma left (ha : Blocks X Z n A) (B : F) : Blocks X Z n (B*A) := by
  rw [Blocks,mul_assoc]
  exact Kill.left ha _

lemma add (ha : Blocks X Z n A) (hb : Blocks X Z n B) : Blocks X Z n (A+B) := by
  rw [Blocks,add_mul]
  exact Kill.add ha hb

lemma smul [Algebra ℂ F] (ha : Blocks X Z n A) (k : ℂ) : Blocks X Z n (k • A) := by
  rw [Blocks,smul_mul_assoc]
  exact Kill.smul ha k

lemma sub [Algebra ℂ F] (ha : Blocks X Z n A) (hb : Blocks X Z n B) : Blocks X Z n (A-B) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ B]
  exact ha.add (hb.smul _)

lemma unscale [Algebra ℂ F] (ha : Blocks X Z n (k • A)) (hk : k ≠ 0) : Blocks X Z n A := by
  simpa only [inv_smul_smul₀ hk] using ha.smul k⁻¹

lemma one (hx : A*X*X = 0) (hz : A*X*Z = 0) : Blocks X Z 1 A := ⟨hx,hz⟩

lemma step (hz : Z*Z = 0) (hx : Blocks X Z (n+1) (A*X))
    (hu : Blocks X Z n (A*(X*Z))) : Blocks X Z (n+2) A := by
  rw [Blocks,Kill]
  refine ⟨hx,?_⟩
  rw [Kill,mul_assoc (A*X) Z Z,hz,mul_zero,mul_assoc A X Z]
  exact ⟨hu,Kill.zero _ _ _⟩

lemma finish (hz : Z*Z = 0) (h : Blocks X Z n 1) : Dead X Z (n+2) 1 := by
  apply Kill.dead
  rw [Blocks,one_mul] at h
  rw [Kill,one_mul,one_mul]
  exact ⟨h.later (Nat.le_succ _),by rw [Kill,hz]; exact ⟨h.left _,Kill.zero _ _ _⟩⟩

end Blocks
end Additional


end
end G10
end QR3
end PU2
