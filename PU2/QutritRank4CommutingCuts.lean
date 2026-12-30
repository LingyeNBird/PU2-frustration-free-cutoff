module

public import PU2.QutritRank4CubicStrata

@[expose] public section


/-!
# Descent for commuting first-site contractions

A commuting pair x,y has the property that y maps the x-restricted
space to the shorter x-restricted space. When the joint kernel is
zero, this map is injective. Surjectivity would propagate to every
later length, by the last-bond lifting lemma. Thus the sequence drops
strictly until it vanishes in every finite example.

This argument works in every basis of the commuting plane. A trivial
joint kernel in degree two therefore makes *all* its nonzero directions
injective in degree four.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
open scoped Matrix BigOperators
noncomputable section

variable {h : TwoQuditOp 3} {x y z w u v : V} {n m : ℕ}

/-- The two-letter coefficient, linear (without conjugation) in both letters. -/
def val₂ (M : Pair) (x y : V) : ℂ := ev y (firstEval x M)

lemma val₂_tensor (a b x y : V) : val₂ (tensorVecQ a b) x y = ev x a * ev y b := by
  simp [val₂,firstEval_tensor]

lemma val₂_sum (M : Pair) (x y : V) :
    val₂ M x y = tensorVecQ x y ⬝ᵥ M := by
  simp only [val₂,ev_apply,firstEval,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,
    dotProduct,Fintype.sum_prod_type,tensorVecQ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma val₂_flip (M : Pair) (x y : V) : val₂ (flipPair M) x y = val₂ M y x := by
  rw [val₂,val₂,← ev_swap_pair]
  rfl

lemma val₂_add_left (M : Pair) (x y z : V) :
    val₂ M (x+y) z = val₂ M x z + val₂ M y z := by
  have he : firstEval (x+y) M = firstEval x M + firstEval y M := by
    ext i
    simp [firstEval,add_mul,Finset.sum_add_distrib]
  rw [val₂,he,map_add]
  rfl

lemma val₂_add_right (M : Pair) (x y z : V) :
    val₂ M x (y+z) = val₂ M x y + val₂ M x z :=
  add_dotProduct y z (firstEval x M)

lemma val₂_smul_left (M : Pair) (c : ℂ) (x y : V) :
    val₂ M (c • x) y = c * val₂ M x y := by
  have he : firstEval (c • x) M = c • firstEval x M := by
    ext i
    simp [firstEval,mul_assoc,Finset.mul_sum]
  rw [val₂,he,map_smul]
  rfl

lemma val₂_smul_right (M : Pair) (c : ℂ) (x y : V) :
    val₂ M x (c • y) = c * val₂ M x y :=
  smul_dotProduct c y (firstEval x M)

lemma val₂_sub_left (M : Pair) (x y z : V) :
    val₂ M (x-y) z = val₂ M x z - val₂ M y z := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ y,val₂_add_left,val₂_smul_left,neg_one_mul,sub_eq_add_neg]

lemma val₂_sub_right (M : Pair) (x y z : V) :
    val₂ M x (y-z) = val₂ M x y - val₂ M x z :=
  sub_dotProduct y z (firstEval x M)

lemma val₂_zero_left (M : Pair) (x : V) : val₂ M 0 x = 0 := by
  simp [val₂_sum,show tensorVecQ (0 : V) x = 0 by ext p; simp [tensorVecQ]]

lemma val₂_zero_right (M : Pair) (x : V) : val₂ M x 0 = 0 := by
  simp [val₂,ev_apply]

/-- The alternating relation in the dual word variables. -/
def Comm (h : TwoQuditOp 3) (x y : V) : Prop :=
  ∀ M ∈ opKerQ h, val₂ M x y = val₂ M y x

lemma Comm.iff_row : Comm h x y ↔ tensorVecQ x y - tensorVecQ y x ∈ rowSpaceQ h := by
  simp only [qutrit_row_iff_annihilates,sub_dotProduct,sub_eq_zero,Comm,val₂_sum]

lemma Comm.symm (hc : Comm h x y) : Comm h y x :=
  fun M hm => (hc M hm).symm

lemma Comm.reverse (hc : Comm h x y) : Comm (revOp h) x y := by
  intro M hm
  have hh := hc.symm (flipPair M) ((flip_mem _ _).mp hm)
  rwa [val₂_flip,val₂_flip] at hh

lemma Comm.mixed (hc : Comm h x y) (a b c d : ℂ) :
    Comm h (a • x + b • y) (c • x + d • y) := by
  intro M hm
  simp only [val₂_add_left,val₂_add_right,val₂_smul_left,val₂_smul_right,hc M hm]
  ring

lemma Comm.plane (hc : Comm h x y) (hu : u ∈ Submodule.span ℂ {x,y})
    (hv : v ∈ Submodule.span ℂ {x,y}) : Comm h u v := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hu
  obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hv
  exact hc.mixed _ _ _ _

lemma val₂_cut (Φ : GS h (n+2)) (x y : V) (t : Fin n → Fin 3) :
    (cut h n y (cut h (n+1) x Φ)).val t = val₂ (firstPair Φ.val t) x y := rfl

lemma Comm.cuts (hc : Comm h x y) (Φ : GS h (n+2)) :
    cut h n y (cut h (n+1) x Φ) = cut h n x (cut h (n+1) y Φ) :=
  Subtype.ext (funext fun t => (val₂_cut Φ x y t).trans ((hc _ (firstPair_mem Φ.property t)).trans
    (val₂_cut Φ y x t).symm))

lemma Comm.image (hc : Comm h x y) (hn : 1 ≤ n) :
    (D h (n+1) x).map (cut h n y) ≤ D h n x := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  rintro _ ⟨Φ,hΦ,rfl⟩
  rw [D_succ,LinearMap.mem_ker,← hc.cuts]
  have hh : cut h (k+1) x Φ = 0 := LinearMap.mem_ker.mp hΦ
  rw [hh,map_zero]

lemma Comm.estimate (hc : Comm h x y) (hn : 1 ≤ n) :
    Module.finrank ℂ (D h (n+1) x) ≤
      Module.finrank ℂ (D h n x) + Module.finrank ℂ (joint h (n+1) x y) := by
  rw [← restricted_rank h n x y]
  exact Nat.add_le_add_right (Submodule.finrank_mono (hc.image hn)) _

lemma Comm.nonincrease (hc : Comm h x y) (hn : 1 ≤ n)
    (hj : joint h (n+1) x y = ⊥) :
    Module.finrank ℂ (D h (n+1) x) ≤ Module.finrank ℂ (D h n x) :=
  (rank_inj hj).ge.trans (Submodule.finrank_mono (hc.image hn))

lemma Comm.onto (hc : Comm h x y) (hn : 1 ≤ n)
    (hj : joint h (n+1) x y = ⊥)
    (hle : Module.finrank ℂ (D h n x) ≤ Module.finrank ℂ (D h (n+1) x)) :
    Onto h n x y := by
  have he := Submodule.eq_of_le_of_finrank_eq (hc.image hn)
    (le_antisymm (Submodule.finrank_mono (hc.image hn)) (hle.trans (rank_inj hj).ge))
  intro Φ hΦ
  exact (show Φ ∈ (D h (n+1) x).map (cut h n y) by rw [he]; exact hΦ)

theorem Comm.strict (hc : Comm h x y) (hm : 1 ≤ m)
    (hj : joint h m x y = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hp : 0 < Module.finrank ℂ (D h m x)) :
    Module.finrank ℂ (D h (m+1) x) < Module.finrank ℂ (D h m x) := by
  by_contra! hle
  exact hn ((hc.onto hm (joint_step_of hm hj) hle).ff hm hj hp)
where
  joint_step_of {m : ℕ} (hm : 1 ≤ m) (hj : joint h m x y = ⊥) :
      joint h (m+1) x y = ⊥ := joint_later hm (Nat.le_succ m) hj

theorem Comm.cost (hc : Comm h x y) (hm : 2 ≤ m) (hle : m ≤ n)
    (hj : joint h m x y = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hp : 0 < Module.finrank ℂ (D h n x)) :
    Module.finrank ℂ (D h n x) + n ≤ Module.finrank ℂ (D h m x) + m := by
  induction n, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ n hle ih =>
    have h₁ := restricted_pos_of_later (m := n) (by omega) (by omega) hp
    have h₂ := hc.strict (by omega : 1 ≤ n) (joint_later (by omega) hle hj) hn h₁
    have h₃ := ih h₁
    omega

theorem Comm.vanish (hc : Comm h x y) (hm : 2 ≤ m) (hle : m ≤ n)
    (hj : joint h m x y = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hcost : Module.finrank ℂ (D h m x) + m ≤ n) : D h n x = ⊥ := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq bot_le
  rw [finrank_bot]
  by_contra hbad
  have hp : 0 < Module.finrank ℂ (D h n x) := Nat.pos_of_ne_zero (Ne.symm hbad)
  have he := hc.cost hm hle hj hn hp
  omega

/-- A nonzero linear combination of the two cuts remains a cut. -/
lemma cut_smul (Φ : GS h (n+1)) (c : ℂ) (x : V) :
    cut h n (c • x) Φ = c • cut h n x Φ := by
  apply Subtype.ext
  funext t
  simp [cut_apply,mul_assoc,Finset.mul_sum]

lemma cut_sub (Φ : GS h (n+1)) (x y : V) :
    cut h n (x-y) Φ = cut h n x Φ - cut h n y Φ := by
  apply Subtype.ext
  funext t
  simp [cut_apply,sub_mul,Finset.sum_sub_distrib]

lemma span_zero {Φ : GS h (n+1)} (hx : cut h n x Φ = 0) (hy : cut h n y Φ = 0)
    (hz : z ∈ Submodule.span ℂ {x,y}) : cut h n z Φ = 0 := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  rw [cut_add,cut_smul,cut_smul,hx,hy,smul_zero,smul_zero,zero_add]

lemma joint_le_span (hx : x ∈ Submodule.span ℂ {z,w}) (hy : y ∈ Submodule.span ℂ {z,w})
    (h : TwoQuditOp 3) (n : ℕ) : joint h n z w ≤ joint h n x y := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    intro Φ hΦ
    have hz : cut h n z Φ = 0 := LinearMap.mem_ker.mp hΦ.1
    have hw : cut h n w Φ = 0 := LinearMap.mem_ker.mp hΦ.2
    exact ⟨LinearMap.mem_ker.mpr (span_zero hz hw hx),
      LinearMap.mem_ker.mpr (span_zero hz hw hy)⟩

lemma Comm.two_le (hc : Comm h x y) (hx : x ≠ 0)
    (hj : Module.finrank ℂ (joint h 2 x y) ≤ n) :
    Module.finrank ℂ (D h 2 x) ≤ 2+n := by
  have he := hc.estimate (by decide : 1 ≤ 1)
  rw [D_one _ hx] at he
  exact he.trans (Nat.add_le_add_left hj _)

lemma Comm.three_le (hc : Comm h x y) (hx : x ≠ 0)
    (hj : Module.finrank ℂ (joint h 2 x y) ≤ 1) (he : joint h 3 x y = ⊥) :
    Module.finrank ℂ (D h 3 x) ≤ 3 :=
  (hc.nonincrease (by decide : 1 ≤ 2) he).trans (hc.two_le hx hj)

lemma Comm.four (hc : Comm h x y) (hx : x ≠ 0) (hj : joint h 2 x y = ⊥)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : D h 4 x = ⊥ := by
  have he := hc.two_le hx (show Module.finrank ℂ (joint h 2 x y) ≤ 0 by rw [hj,finrank_bot])
  exact hc.vanish (by decide) (by decide) hj hn (by omega)

lemma Comm.six (hc : Comm h x y) (hx : x ≠ 0)
    (hj : Module.finrank ℂ (joint h 2 x y) ≤ 1) (he : joint h 3 x y = ⊥)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : D h 6 x = ⊥ :=
  hc.vanish (by decide) (by decide) he hn (Nat.add_le_add_right (hc.three_le hx hj he) _)

lemma mixed_ne (hi : LinearIndependent ℂ ![x,y]) {a b : ℂ} (hne : a ≠ 0 ∨ b ≠ 0) :
    a • x + b • y ≠ 0 := by
  intro hv
  have hh := LinearIndependent.pair_iff.mp hi a b hv
  exact hne.elim (fun ha => ha hh.1) (fun hb => hb hh.2)

lemma joint_mixed_left {a b : ℂ} (ha : a ≠ 0) (h : TwoQuditOp 3) (n : ℕ) (x y : V) :
    joint h n (a • x + b • y) y ≤ joint h n x y := by
  apply joint_le_span
  · apply Submodule.mem_span_pair.mpr
    refine ⟨a⁻¹,-(a⁻¹*b),?_⟩
    rw [smul_add,smul_smul,inv_mul_cancel₀ ha,one_smul,smul_smul,neg_smul,
      add_assoc,add_neg_cancel,add_zero]
  · exact Submodule.subset_span (by simp)

lemma joint_swap (h : TwoQuditOp 3) (n : ℕ) (x y : V) : joint h n y x = joint h n x y :=
  inf_comm _ _

theorem Comm.mixed_four (hc : Comm h x y) (hi : LinearIndependent ℂ ![x,y])
    (hj : joint h 2 x y = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {a b : ℂ} (hne : a ≠ 0 ∨ b ≠ 0) : D h 4 (a • x + b • y) = ⊥ := by
  have hne' := mixed_ne hi hne
  by_cases ha : a ≠ 0
  · have he := hc.mixed a b 0 1
    rw [zero_smul,one_smul,zero_add] at he
    exact he.four hne' (le_bot_iff.mp ((joint_mixed_left ha _ _ _ _).trans hj.le)) hn
  · have hb : b ≠ 0 := hne.resolve_left ha
    have he := hc.symm.mixed b a 0 1
    rw [zero_smul,one_smul,zero_add,add_comm (b • y)] at he
    rw [joint_swap] at hj
    have hh := joint_mixed_left (b := a) hb h 2 y x
    rw [add_comm (b • y)] at hh
    exact he.four hne' (le_bot_iff.mp (hh.trans hj.le)) hn

theorem Comm.injective (hc : Comm h x y) (hi : LinearIndependent ℂ ![x,y])
    (hj : joint h 2 x y = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {a b : ℂ} (hne : a ≠ 0 ∨ b ≠ 0) (hn' : 3 ≤ n) :
    Function.Injective (cut h n (a • x + b • y)) := by
  rw [← LinearMap.ker_eq_bot,← D_succ]
  exact D_vanish_of_le h (by decide) (by omega) (hc.mixed_four hi hj hn hne)

end
end QSkew
end PU2
