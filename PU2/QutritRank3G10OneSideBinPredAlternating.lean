module

public import PU2.QutritRank3G10BinaryCut

@[expose] public section


/-!
# Alternating suffixes after the binary predecessor reduction

Once zz and zxx vanish, a binary word is a power of x followed by
a single alternating suffix beginning with z. The normal form and
the termination test below do not assume independence.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open QSkew
variable {F : Type*} [Ring F] {X Y Z U : F} {k i : ℕ}

lemma dead_of_words (he : ∀ U, Word X Z Z n U → U = 0) : Dead X Z n 1 := by
  have ht (m : ℕ) (W : F) (hh : ∀ U, Word X Z Z m U → U*W = 0) :
      Dead X Z m W := by
    induction m generalizing W with
    | zero => simpa only [one_mul,Dead] using hh _ .start
    | succ m ih =>
      rw [Dead]
      exact ⟨ih _ fun _ h => (mul_assoc _ _ _).symm.trans (hh _ h.xstep),
        ih _ fun _ h => (mul_assoc _ _ _).symm.trans (hh _ h.zstep)⟩
  exact ht _ _ (fun U h => by rw [he U h,zero_mul])

namespace Alternating

def tail (X Z : F) : ℕ → F
  | 0 => 1
  | n+1 => if n%2 = 0 then tail X Z n * Z else tail X Z n * X

lemma add_z (X Z : F) (he : n%2 = 0) : tail X Z n * Z = tail X Z (n+1) := by
  rw [tail,ite_eq_left he]

lemma add_x (X Z : F) (he : n%2 ≠ 0) : tail X Z n * X = tail X Z (n+1) := by
  rw [tail,ite_eq_right he]

lemma end_zz (hz : Z*Z = 0) (he : n%2 ≠ 0) : tail X Z n * Z = 0 := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
  rw [← add_z _ _ (by omega : i%2 = 0),mul_assoc,hz,mul_zero]

lemma end_zxx (hx : Z*X*X = 0) (hn : n ≠ 0) (he : n%2 = 0) : tail X Z n * X = 0 := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
  rw [← add_x _ _ (by omega : (i+1)%2 ≠ 0),← add_z _ _ (by omega : i%2 = 0),
    mul_assoc _ Z X,mul_assoc _ (Z*X) X,hx,mul_zero]

def Reduced (X Z : F) (n : ℕ) (U : F) : Prop :=
  U = 0 ∨ ∃ i, i ≤ n ∧ U = X^(n-i) * tail X Z i

lemma Reduced.next_x (hr : Reduced X Z n U) (hx : Z*X*X = 0) :
    Reduced X Z (n+1) (U*X) := by
  rcases hr with rfl | ⟨i,hi,rfl⟩
  · exact Or.inl (zero_mul _)
  by_cases h₀ : i = 0
  · subst i
    exact Or.inr ⟨0,Nat.zero_le _,by simp [tail,pow_succ]⟩
  by_cases he : i%2 = 0
  · exact Or.inl (by rw [mul_assoc,end_zxx hx h₀ he,mul_zero])
  exact Or.inr ⟨i+1,by omega,by rw [mul_assoc,add_x _ _ he,Nat.add_sub_add_right]⟩

lemma Reduced.next_z (hr : Reduced X Z n U) (hz : Z*Z = 0) :
    Reduced X Z (n+1) (U*Z) := by
  rcases hr with rfl | ⟨i,hi,rfl⟩
  · exact Or.inl (zero_mul _)
  by_cases he : i%2 = 0
  · exact Or.inr ⟨i+1,by omega,by rw [mul_assoc,add_z _ _ he,Nat.add_sub_add_right]⟩
  exact Or.inl (by rw [mul_assoc,end_zz hz he,mul_zero])

theorem normal (hz : Z*Z = 0) (hx : Z*X*X = 0) (hw : Word X Z Z n U) :
    Reduced X Z n U := by
  induction hw with
  | start => exact Or.inr ⟨0,le_rfl,by simp [tail]⟩
  | xstep _ ih => exact ih.next_x hx
  | ystep _ ih => exact ih.next_z hz
  | zstep _ ih => exact ih.next_z hz

lemma vanish (ht : tail X Z k = 0) (hi : k ≤ i) : tail X Z i = 0 := by
  induction i, hi using Nat.le_induction with
  | base => exact ht
  | succ i _ ih => rw [tail,ih,zero_mul,zero_mul,ite_self]

lemma high_power (hn : X^m = 0) (hi : m ≤ n) : X^n = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,hn,zero_mul]

theorem kill (hz : Z*Z = 0) (hx : Z*X*X = 0) (ht : tail X Z k = 0)
    (hu : ∀ i, i < k → i ≤ n → X^(n-i) * tail X Z i = 0) : Dead X Z n 1 := by
  apply dead_of_words
  intro W hw
  rcases normal hz hx hw with h₀ | ⟨i,hi,rfl⟩
  · exact h₀
  rcases lt_or_ge i k with hh | hh
  · exact hu i hh hi
  rw [vanish ht hh,mul_zero]

lemma kill_power (hz : Z*Z = 0) (hx : Z*X*X = 0) (ht : tail X Z k = 0)
    (hu : X^m = 0) (hl : k+m ≤ n+1) : Dead X Z n 1 :=
  kill hz hx ht (fun _ _ _ => by rw [high_power hu (by omega),zero_mul])

end Alternating


end
end G10
end QR3
end PU2
