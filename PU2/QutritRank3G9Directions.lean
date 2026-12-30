module

public import PU2.QutritRank3G9Growth

@[expose] public section


/-!
# Counting the exceptional directions of a twisted binary row

After any fixed prefix, a failed left shift gives a proper subspace.
Passing to this subspace preserves all the other failures, with their
directions transformed by the binary interchange. Iteration is a
dimension count giving a shift as soon as the binary dimension is at
most the degree.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {W : Word h}

/-- The image after a prescribed common prefix. -/
def imageAt (a : V) (W : Word h) (n : ℕ) :=
  (S h a n).map (LinearMap.mulLeft ℂ W)

instance imageAt_finite (a : V) (W : Word h) (n : ℕ) :
    Module.Finite ℂ (imageAt a W n) := by
  unfold imageAt
  infer_instance

lemma imageAt_one (h : TwoQuditOp 3) (a : V) (n : ℕ) :
    imageAt a (1 : Word h) n = S h a n := by
  apply le_antisymm
  · rintro _ ⟨X,hX,rfl⟩
    exact (one_mul X).symm ▸ hX
  intro X hX
  exact ⟨X,hX,one_mul _⟩

def Miss (a : V) (W : Word h) (n : ℕ) (x : V) :=
  ¬ imageAt a W (n+1) ≤ imageAt a (W * symb h x) n

lemma miss_one (hx : ev x a = 0) : Miss a (1 : Word h) n x ↔ ¬ Shift h a x n := by
  rw [Miss,imageAt_one,one_mul]
  exact not_congr ⟨fun he => ⟨hx,fun _ hA => he hA⟩,fun H _ hb => H.onto _ hb⟩

lemma Miss.less (H : Miss a W n x) (hx : ev x a = 0) :
    Module.finrank ℂ (imageAt a (W * symb h x) n) < Module.finrank ℂ (imageAt a W (n+1)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge ?_ H
  rintro _ ⟨X,hX,rfl⟩
  exact ⟨_,S_left hx hX,(mul_assoc _ _ _).symm⟩

lemma Miss.pass (H : Miss a W (n+1) y) (T : Turn h a) (D : Duo a x y) :
    Miss a (W * symb h x) n (T.σ y) := by
  intro hh
  apply H
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨X,hX,Y,hY,rfl⟩ := D.head hA
  obtain ⟨B,hB,he⟩ := hh (show W * symb h x * X ∈ imageAt a (W * symb h x) (n+1)
    from ⟨X,hX,rfl⟩)
  change W * symb h x * symb h (T.σ y) * B = W * symb h x * X at he
  refine ⟨_,Submodule.add_mem _ (S_left (T.binary D.first) hB) hY,?_⟩
  change W * symb h y * (symb h (T.σ x) * B + Y) = W * (symb h x * X + symb h y * Y)
  rw [mul_add,mul_add,← mul_assoc W (symb h x),← he]
  simp only [mul_assoc]
  rw [← mul_assoc (symb h x),T.swap D.first D.second,mul_assoc]

lemma Miss.other (H : Miss a W n y) (D : Duo a x y) :
    1 ≤ Module.finrank ℂ (imageAt a (W * symb h x) n) := by
  apply Submodule.one_le_finrank_iff.mpr
  intro he
  apply H
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨X,hX,Y,hY,rfl⟩ := D.head hA
  have hh : W * symb h x * X ∈ imageAt a (W * symb h x) n := ⟨X,hX,rfl⟩
  rw [he,Submodule.mem_bot] at hh
  refine ⟨Y,hY,?_⟩
  change W * symb h y * Y = W * (symb h x * X + symb h y * Y)
  rw [mul_add,← mul_assoc,hh,zero_add,mul_assoc]

namespace Turn
variable (T : Turn h a)

lemma distinct {p : Fin (m+1) → V} (H : Distinct p) (hb : ∀ i, ev (p i) a = 0) :
    Distinct (fun i : Fin m => T.σ (p i.succ)) := by
  refine ⟨fun i h => H.nz _ (T.σ.map_eq_zero_iff.mp h),?_⟩
  intro i j he
  by_contra hn
  have D : Duo a (p i.succ) (p j.succ) :=
    ⟨T.na,hb _,hb _,H.indep (fun h => hn (Fin.succ_injective _ h))⟩
  exact ne_ray_of_li (T.duo D).indep he

include T in
theorem miss_count (hm : m ≤ n+2) (p : Fin m → V) (H : Distinct p)
    (hb : ∀ i, ev (p i) a = 0) (hp : ∀ i, Miss a W n (p i)) :
    m ≤ Module.finrank ℂ (imageAt a W (n+1)) := by
  induction n generalizing m W with
  | zero =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      have he := (hp 0).less (hb 0)
      by_cases hn : m = 0
      · omega
      let j : Fin (m+1) := ⟨1,by omega⟩
      have hh := (hp j).other (x := p 0) ⟨T.na,hb _,hb _,H.indep (by simp [j])⟩
      omega
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      have hl := (hp 0).less (hb 0)
      apply Nat.succ_le_of_lt
      apply lt_of_le_of_lt _ hl
      apply ih (by omega) _ (T.distinct H hb) (fun i => T.binary (hb _))
      intro i
      exact (hp i.succ).pass T ⟨T.na,hb _,hb _,H.indep (Ne.symm (Fin.succ_ne_zero i))⟩

include T in
theorem failures (hm : m ≤ n+2) (p : Fin m → V) (H : Distinct p)
    (hb : ∀ i, ev (p i) a = 0) (hp : ∀ i, ¬ Shift h a (p i) n) :
    m ≤ size h a (n+1) := by
  have he := T.miss_count (W := (1 : Word h)) hm p H hb
    (fun i => (miss_one (hb i)).mpr (hp i))
  rw [imageAt_one] at he
  exact he

include T in
theorem shift (hn : size h a (n+1) ≤ n+1) : ∃ w, Shift h a w (n+1) := by
  by_contra hh
  have hg : ¬ Bound (fun x => ev x a = 0) (n+1) := by
    intro H
    apply (Plane.mk _ (plane_dim T.na)).not_few
    exact H.few.mono fun x _ hx => (ev_comm _ _).trans (LinearMap.mem_ker.mp hx)
  obtain ⟨p,hp,hb⟩ := Bound.more hg
  have ht := T.failures (n := n) (by omega) p hp hb (fun i H => hh ⟨_,H.next⟩)
  omega

end Turn

end
end PU2.QR3.G9
