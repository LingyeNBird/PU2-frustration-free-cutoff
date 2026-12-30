module

public import PU2.QutritRank3G10PlateauActive

@[expose] public section


/-!
# Full two-state transitions have a common twist

A consecutive pair of symmetric transitions supplies the three
alternating tensors and one conic tensor in the physical kernel.
The eigenvalue argument for twist uniqueness in rank four needed
only predecessor uniqueness, so it applies verbatim. Imposing
successive simultaneous translates of the kernel yields a descending
chain containing the alternating three-space. Four consecutive bonds
leave its dimension at least four, which forces stabilization.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

structure Tile (h : TwoQuditOp 3) (e f : Frame) : Prop where
  aa : tensorVecQ e.a f.a + tensorVecQ e.b f.b ∈ opKerQ h
  ab : tensorVecQ e.a f.b + tensorVecQ e.b f.c ∈ opKerQ h
  ba : tensorVecQ e.b f.a + tensorVecQ e.c f.b ∈ opKerQ h
  bb : tensorVecQ e.b f.b + tensorVecQ e.c f.c ∈ opKerQ h

variable {e f g i j : Frame} {L : V ≃ₗ[ℂ] V}

def twistMap (e f : Frame) := e.change f.reflected

lemma twist_a (e f : Frame) : twistMap e f e.a = f.c := Frame.change_a _ _
lemma twist_b (e f : Frame) : twistMap e f e.b = -f.b := Frame.change_b _ _
lemma twist_c (e f : Frame) : twistMap e f e.c = f.a := Frame.change_c _ _

namespace Tile

theorem twist (H : Tile h e f) : Twist h (twistMap e f) := by
  apply twist_of_frame e
  · rw [alt,twist_a,twist_b,tensor_neg_right,sub_eq_add_neg,← neg_add]
    exact Submodule.neg_mem _ H.ab
  · rw [alt,twist_b,twist_c,tensor_neg_right,sub_neg_eq_add]
    exact H.ba
  · rw [alt,twist_a,twist_c]
    have hh := (opKerQ h).sub_mem H.aa H.bb
    rw [add_comm (tensorVecQ e.b f.b),add_sub_add_right_eq_sub] at hh
    exact hh

lemma local_cone (H : Tile h e f) : conePair (twistMap e f) e ∈ opKerQ h := by
  rw [conePair,twist_c,twist_b,tensor_neg_right,sub_neg_eq_add]
  exact H.aa

lemma cone (H : Tile h e f) (hp : NoPred h) (ht : Twist h L) : conePair L e ∈ opKerQ h := by
  obtain ⟨c,hc,hc'⟩ := ht.unique H.twist hp
  have hh := H.local_cone
  rw [conePair,hc',hc',tensor_scale_right,tensor_scale_right,← smul_sub] at hh
  exact ((opKerQ h).smul_mem_iff hc).mp hh

end Tile

def stablePart (h : TwoQuditOp 3) (L : V ≃ₗ[ℂ] V) : ℕ → Submodule ℂ Pair
  | 0 => opKerQ h
  | n+1 => opKerQ h ⊓ (stablePart h L n).comap (onBoth L)

lemma stable_step (n : ℕ) (h : TwoQuditOp 3) (L : V ≃ₗ[ℂ] V) :
    stablePart h L (n+1) ≤ stablePart h L n := by
  induction n with
  | zero => rw [stablePart,stablePart]; exact inf_le_left
  | succ n ih => exact fun _ he => ⟨he.1,ih he.2⟩

lemma stable_le (n : ℕ) : stablePart h L n ≤ opKerQ h := by
  cases n with
  | zero => rw [stablePart]
  | succ n => rw [stablePart]; exact inf_le_left

lemma stable_alt (ht : Twist h L) (n : ℕ) : alternating L ≤ stablePart h L n := by
  induction n with
  | zero => exact alt_le_kernel ht
  | succ n ih =>
    apply alt_le
    intro x y
    exact ⟨ht x y,Submodule.mem_comap.mpr (by rw [both_alt]; exact ih (alt_mem L _ _))⟩

lemma stable_stays (h : TwoQuditOp 3) (L : V ≃ₗ[ℂ] V)
    (he : stablePart h L (n+1) = stablePart h L n) :
    stablePart h L (n+2) = stablePart h L (n+1) := by
  rw [stablePart,he]
  exact he

lemma persistent_three (F : FinCase h) (ht : Twist h L)
    (he : conePair L e ∈ stablePart h L 3) :
    ∀ M ∈ stablePart h L 3, onBoth L M ∈ stablePart h L 3 := by
  have h₀ : alternating L < stablePart h L 3 := by
    apply lt_of_le_of_ne (stable_alt ht _)
    intro hh
    obtain ⟨z,hz⟩ := qtest_cone_nonzero L e
    rw [← hh] at he
    exact hz (LinearMap.mem_ker.mp (qtest_zero _ _ he))
  have he' : stablePart h L 4 = stablePart h L 3 := by
    by_contra hn
    have h₂ := mt (stable_stays h L (n := 2)) hn
    have h₁ := mt (stable_stays h L (n := 1)) h₂
    have hne := mt (stable_stays h L (n := 0)) h₁
    have lt (i : ℕ) (hi : stablePart h L (i+1) ≠ stablePart h L i) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (stable_step i h L) hi)
    have h₃ := lt 2 h₂
    have h₄ := lt 1 h₁
    have h₅ := lt 0 hne
    change finrank ℂ (stablePart h L 1) < finrank ℂ (opKerQ h) at h₅
    rw [F.dimK] at h₅
    have h₆ := Submodule.finrank_lt_finrank_of_lt h₀
    have h₇ := alternating_rank L
    simp only [Nat.reduceAdd] at h₃ h₄ h₅
    omega
  intro M hM
  have hm : M ∈ stablePart h L 4 := he'.symm ▸ hM
  exact hm.2

lemma cone_flip (L : V ≃ₗ[ℂ] V) (e : Frame) :
    conePair L e + alt L e.c e.a =
      tensorVecQ e.c (L e.a) - tensorVecQ e.b (L e.b) := by
  rw [conePair,alt]
  abel

lemma Tile.pass (H : Tile h e f) (hp : NoPred h) (ht : Twist h L)
    (hf : conePair L f ∈ stablePart h L n) : conePair L e ∈ stablePart h L (n+1) := by
  refine ⟨H.cone hp ht,Submodule.mem_comap.mpr ?_⟩
  have hh := (stablePart h L n).add_mem hf (stable_alt ht n (alt_mem L f.c f.a))
  rw [cone_flip,← twist_a e f,← twist_c e f] at hh
  have eq : tensorVecQ f.b (L f.b) = tensorVecQ (twistMap e f e.b) (L (twistMap e f e.b)) := by
    rw [twist_b,map_neg,Grid.tensor_neg_left,tensor_neg_right,neg_neg]
  obtain ⟨c,hc,hc'⟩ := ht.unique H.twist hp
  rw [eq,hc',hc',hc',map_smul,map_smul,tensor_scale_left,tensor_scale_left,tensor_scale_right,
    tensor_scale_right,← smul_sub,← smul_sub] at hh
  rw [conePair,map_sub,both_tensor,both_tensor]
  exact ((stablePart h L n).smul_mem_iff hc).mp (((stablePart h L n).smul_mem_iff hc).mp hh)

theorem Tile.four (A : Tile h e f) (B : Tile h f g) (C : Tile h g i) (D : Tile h i j)
    (hp : NoPred h) : conePair (twistMap e f) e ∈ stablePart h (twistMap e f) 3 :=
  A.pass hp A.twist (B.pass hp A.twist (C.pass hp A.twist (n := 0) (D.cone hp A.twist)))


def turn (L : V ≃ₗ[ℂ] V) (e : Frame) := e.reflected.mapped L

lemma turn_a (L : V ≃ₗ[ℂ] V) (e : Frame) : (turn L e).a = L e.c := rfl
lemma turn_b (L : V ≃ₗ[ℂ] V) (e : Frame) : (turn L e).b = -L e.b := map_neg L _
lemma turn_c (L : V ≃ₗ[ℂ] V) (e : Frame) : (turn L e).c = L e.a := rfl

lemma turn_cone (L : V ≃ₗ[ℂ] V) (e : Frame) :
    conePair L (turn L e) = onBoth L (conePair L e + alt L e.c e.a) := by
  rw [cone_flip,map_sub,both_tensor,both_tensor,conePair,turn_a,turn_b,turn_c,
    map_neg,Grid.tensor_neg_left,tensor_neg_right,neg_neg]

lemma turn_tile (ht : Twist h L) (he : conePair L e ∈ opKerQ h) :
    Tile h e (turn L e) := by
  constructor
  · rw [turn_a,turn_b,tensor_neg_right,← sub_eq_add_neg]
    exact he
  · rw [turn_b,turn_c,tensor_neg_right,add_comm,← sub_eq_add_neg]
    exact ht _ _
  · rw [turn_a,turn_b,tensor_neg_right,← sub_eq_add_neg]
    exact ht _ _
  · rw [turn_b,turn_c,tensor_neg_right,add_comm,← sub_eq_add_neg]
    exact (cone_flip L e) ▸ (opKerQ h).add_mem he (ht e.c e.a)

section Matrices
variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup G] [Module ℂ G] {P : Band E F} {Q : Band F G}
  {D : Duo E} {A : Duo F} {B : Duo G}

lemma of_sym (H : Band.Join h P Q) (hp : P.Sym D A e) (hq : Q.Sym A B f) :
    Tile h e f := by
  constructor
  · simpa only [hp.1,hp.2.2.1,hq.1,hq.2.1] using H.pair A D.f B.a
  · simpa only [hp.1,hp.2.2.1,hq.2.2.1,hq.2.2.2] using H.pair A D.f B.b
  · simpa only [hp.2.1,hp.2.2.2,hq.1,hq.2.1] using H.pair A D.g B.a
  · simpa only [hp.2.1,hp.2.2.2,hq.2.2.1,hq.2.2.2] using H.pair A D.g B.b

end Matrices

end
end G10
end QR3
end PU2
