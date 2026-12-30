module

public import PU2.QutritRank3G10BothSecantWitness
public import PU2.QutritRank3G10BothKernelsLift

@[expose] public section


/-!
# Counting with the two multiplication kernels

It suffices to filter the space with first z contraction zero by
its x contraction. Its image belongs to the W kernel and its own
kernel injects into the y kernel. The unrestricted space is then
bounded by two consecutive restricted dimensions, since zz vanishes.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Twin
namespace Kernel
variable {E : Axes z} {b c p q r s i j a d l m₀ : ℂ}

variable {μ : ℂ}

def nullity (h : TwoQuditOp 3) (x : V) (n : ℕ) :=
  finrank ℂ (LinearMap.ker (pre x : A h n →ₗ[ℂ] A h (n+1)))

def count (h : TwoQuditOp 3) (x : V) (n : ℕ) := finrank ℂ (D h n x)

lemma zero_pre (H : Function.Injective (pre x : A h n →ₗ[ℂ] A h (n+1))) :
    nullity h x n = 0 := by
  rw [nullity,LinearMap.ker_eq_bot.mpr H,finrank_bot]

lemma null_ker (h : TwoQuditOp 3) (x : V) (n : ℕ) :
    LinearMap.ker (pre x : A h n →ₗ[ℂ] A h (n+1)) =
      (LinearMap.range (cut h n x)).dualAnnihilator := by
  ext f
  rw [LinearMap.mem_ker,Submodule.mem_dualAnnihilator]
  constructor
  · intro he
    rintro _ ⟨Φ,rfl⟩
    exact LinearMap.congr_fun he Φ
  intro he
  apply LinearMap.ext
  intro Φ
  exact he _ (LinearMap.mem_range_self _ Φ)

lemma cut_dual (h : TwoQuditOp 3) (x : V) (n : ℕ) :
    count h x (n+1) + hilb h n = hilb h (n+1) + nullity h x n := by
  have ht := cut_rank_nullity h n x
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (cut h n x))
  rw [nullity,null_ker]
  exact (show ∀ i j k u v : ℕ, i+j = k → i+u = v → j+v = k+u by intros; omega)
    _ _ _ _ _ ht hs

lemma coord_detect (E : Axes z) (Φ : GS h (n+1))
    (hx : cut h n E.x Φ = 0) (hy : cut h n E.y Φ = 0) (hz : cut h n z Φ = 0) : Φ = 0 := by
  apply first_all
  intro v
  change headCut Φ v = 0
  rw [E.expand v,map_add,map_add,map_smul,map_smul,map_smul,head_val,head_val,head_val,hx,hy,hz,
    smul_zero,smul_zero,smul_zero,add_zero,add_zero]

lemma rank_from_pair {U T : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (S : Submodule ℂ U) (L R : Submodule ℂ T) (x y : U →ₗ[ℂ] T)
    (hd : ∀ t ∈ S, x t = 0 → y t = 0 → t = 0)
    (hl : ∀ t ∈ S, x t ∈ L) (hr : ∀ t ∈ S, x t = 0 → y t ∈ R) :
    finrank ℂ S ≤ finrank ℂ L + finrank ℂ R := by
  let f := (x.domRestrict S).codRestrict L (fun t => hl _ t.property)
  refine Mixed.rank_kernel_le f (y.domRestrict S) R ?_ ?_
  · intro t hf hg
    exact Subtype.ext (hd t.val t.property (congrArg Subtype.val hf) hg)
  intro t hf
  exact hr t.val t.property (congrArg Subtype.val hf)

lemma two_rows (D₀ : Chart h z E b c p q) (n : ℕ) :
    count h z (n+2) ≤ count h (W E b) (n+1) + count h E.y (n+1) := by
  have ht (Φ : GS h (n+2)) (hΦ : Φ ∈ D h (n+2) z) :
      Slots E b c p q (cut h (n+1) E.x Φ) (cut h (n+1) E.y Φ) 0 := by
    have hh := D₀.slots Φ
    rwa [(Mixed.mem_plane Φ).mp hΦ] at hh
  refine rank_from_pair (D h (n+2) z) (D h (n+1) (W E b)) (D h (n+1) E.y)
    (cut h (n+1) E.x) (cut h (n+1) E.y) ?_ ?_ ?_
  · intro Φ hΦ hx hy
    exact coord_detect E Φ hx hy ((Mixed.mem_plane _).mp hΦ)
  · intro Φ hΦ
    exact (Mixed.mem_plane _).mpr (slots_binary.mp (ht Φ hΦ)).1
  intro Φ hΦ hx
  have he := (slots_binary.mp (ht Φ hΦ)).2
  rw [hx,smul_zero,sub_zero,map_zero,smul_zero] at he
  exact (Mixed.mem_plane _).mpr he

lemma square_sum (D₀ : Square h z) (n : ℕ) :
    hilb h (n+2) ≤ count h z (n+1) + count h z (n+2) := by
  have hm : LinearMap.range (cut h (n+1) z) ≤ D h (n+1) z := by
    rintro _ ⟨Φ,rfl⟩
    exact LinearMap.mem_ker.mpr (Mixed.cut_zero D₀ Φ)
  exact (cut_rank_nullity h (n+1) z).ge.trans
    (Nat.add_le_add (Submodule.finrank_mono hm) le_rfl)

structure Estimate (h : TwoQuditOp 3) (x : V) : Prop where
  three : nullity h x 3 = 0
  four : nullity h x 4 ≤ 1

lemma Estimate.degree_four (H : Estimate h x) (A : Square h z) : count h x 4 = 4 := by
  have hh := cut_dual h x 3
  rw [show 3+1 = 4 from rfl,A.g3,A.bounds.g4,H.three] at hh
  omega

lemma Estimate.degree_five (H : Estimate h x) (A : Square h z) (hf : hilb h 5 = 16) :
    count h x 5 ≤ 3 := by
  have hh := cut_dual h x 4
  rw [show 4+1 = 5 from rfl,A.bounds.g4,hf] at hh
  have ht := H.four
  omega

theorem hilbert_six (D₀ : Chart h z E b c p q) (hf : hilb h 5 = 16)
    (hy : Estimate h E.y) (hw : Estimate h (W E b)) :
    count h z 5 = 8 ∧ count h z 6 ≤ 6 ∧ hilb h 6 ≤ 14 := by
  have h₀ := two_rows D₀ 3
  have h₁ := two_rows D₀ 4
  have h₂ := square_sum D₀.sq 4
  have h₃ := square_sum D₀.sq 3
  have hi : ¬ SimpleIn h z := by
    intro hi
    exact (by decide : ¬ 2 ≤ 1) ((show 2 ≤ finrank ℂ (pred h E.b) by
      rw [D₀.tail]; exact ker_two _).trans (hi _ E.nb E.zb))
  have ho : ¬ SimpleOut h z := fun ho =>
    (by decide : ¬ 2 ≤ 1) (D₀.law.branch.trans (ho _ E.na E.za))
  have h₄ : count h z 4 = 8 := D₀.sq.full_of_both ho hi
  simp only [Nat.reduceAdd,hy.degree_four D₀.sq,hw.degree_four D₀.sq] at h₀ h₁ h₂ h₃
  have hx := hy.degree_five D₀.sq hf
  have hz := hw.degree_five D₀.sq hf
  omega


/-! ## Scalar tests for the two covectors

The two numerator identities avoid dividing by q, b or q-b.
The same determinant is used in all four coefficients.
-/

def base (b p q l : ℂ) := (p-1)*(b*l + σ b p q) - (1-b)*l

def uNum (b p q l : ℂ) := b*base b p q l + σ b p q*(b*l + σ b p q)

def tNum (b c p q l : ℂ) :=
  (1-b*p)*base b p q l - σ b p q*((p-1)*(b*l + σ b p q)+c*l)

def U₀ (b p q l : ℂ) := uNum b p q l / base b p q l
def T₀ (b c p q l : ℂ) := tNum b c p q l / base b p q l

def R₀ (b p q l μ s : ℂ) :=
  σ b p q*(μ*(1-b)-s*(b*l+σ b p q))/base b p q l
def J₁ (b c p q l μ s : ℂ) := σ b p q*c*(μ*(p-1)-s*l)/base b p q l
def T₁ (b c p q l μ s a : ℂ) :=
  (p-1)*R₀ b p q l μ s + J₁ b c p q l μ s - (1-b*p)*a/(p-1)
def D₀ (b c p q : ℂ) := q-b-(p-1)*c

lemma U₀_eq (hd : base b p q l ≠ 0) :
    base b p q l*U₀ b p q l = uNum b p q l := mul_div_cancel₀ _ hd

lemma T₀_eq (hd : base b p q l ≠ 0) :
    base b p q l*T₀ b c p q l = tNum b c p q l := mul_div_cancel₀ _ hd

lemma R₀_eq (hd : base b p q l ≠ 0) :
    base b p q l*R₀ b p q l μ s =
      σ b p q*(μ*(1-b)-s*(b*l+σ b p q)) := mul_div_cancel₀ _ hd

lemma J₁_eq (hd : base b p q l ≠ 0) :
    base b p q l*J₁ b c p q l μ s = σ b p q*c*(μ*(p-1)-s*l) :=
  mul_div_cancel₀ _ hd

lemma T₁_eq (hp : p ≠ 1) :
    (p-1)*T₁ b c p q l μ s a =
      (p-1)*((p-1)*R₀ b p q l μ s + J₁ b c p q l μ s) - (1-b*p)*a := by
  rw [T₁,mul_sub,mul_div_cancel₀ _ (sub_ne_zero.mpr hp)]

lemma coeff_ne (D : Chart h z E b c p q) (hd : base b p q l ≠ 0) (hm : μ ≠ 0)
    (ha : a = 0) (hr : R₀ b p q l μ s = 0) : T₁ b c p q l μ s a ≠ 0 := by
  intro ht
  rw [T₁,hr,ha,mul_zero,zero_add,mul_zero,zero_div,sub_zero] at ht
  have he := R₀_eq (μ := μ) (s := s) hd
  have hf := J₁_eq (μ := μ) (s := s) (c := c) hd
  rw [hr,mul_zero] at he
  rw [ht,mul_zero] at hf
  have hu := (mul_eq_zero.mp he.symm).resolve_left D.sig
  have hv := (mul_eq_zero.mp hf.symm).resolve_left (mul_ne_zero D.sig D.nc)
  apply mul_ne_zero hm hd
  unfold base
  linear_combination (b*l+σ b p q)*hv - l*hu

lemma U_y (b p q : ℂ) : uNum b p q p = pointCost b p q := by
  unfold uNum base pointCost σ
  ring

lemma T_y (b c p q : ℂ) : tNum b c p q p = -edgeCost b c p q := by
  unfold tNum base edgeCost σ
  ring

lemma determinant_y (b c p q : ℂ) :
    p*σ b p q*revCost b c q =
      -(p-1)*(q-1)*pointCost b p q - (b-q)*edgeCost b c p q := by
  unfold revCost pointCost edgeCost σ
  ring

lemma U_W (b p q : ℂ) :
    uNum b p q (p-1) = (q-b)^2+b*(b-1)*(p-1) := by
  unfold uNum base σ
  ring

lemma T_W (b c p q : ℂ) :
    tNum b c p q (p-1) =
      -(p-1)*(uNum b p q (p-1)+(b-1)*(q-1)+σ b p q*c) := by
  unfold tNum uNum base σ
  ring

lemma determinant_W (b c p q : ℂ) :
    σ b p q*revCost b c q =
      (q-b)*((b-1)*(q-1)+σ b p q*c) - (b-1)*uNum b p q (p-1) := by
  rw [U_W]
  unfold revCost σ
  ring

def Usable (b c p q l : ℂ) := U₀ b p q l ≠ 0 ∨ T₀ b c p q l ≠ 0

lemma usable_of_num (hd : base b p q l ≠ 0)
    (he : uNum b p q l = 0 → tNum b c p q l = 0 → False) : Usable b c p q l := by
  by_cases hu : U₀ b p q l = 0
  · right
    intro ht
    apply he
    · rw [← U₀_eq hd,hu,mul_zero]
    rw [← T₀_eq hd,ht,mul_zero]
  exact Or.inl hu

lemma estimate_y (D : Chart h z E b c p q) (he : revCost b c q ≠ 0) :
    Usable b c p q p := by
  have hd : base b p q p ≠ 0 := by
    rw [show base b p q p = K b p q by unfold base K σ; ring]
    exact D.K_ne
  apply usable_of_num hd
  intro hu ht
  rw [U_y] at hu
  rw [T_y,neg_eq_zero] at ht
  apply mul_ne_zero (mul_ne_zero D.np D.sig) he
  rw [determinant_y,hu,ht,mul_zero,mul_zero,sub_zero]

lemma estimate_W (D : Chart h z E b c p q) (hq : q ≠ 1) (he : revCost b c q ≠ 0) :
    Usable b c p q (p-1) := by
  have hp := sub_ne_zero.mpr D.gap
  have hd : base b p q (p-1) ≠ 0 := by
    rw [show base b p q (p-1) = (p-1)*(q-1) by unfold base σ; ring]
    exact mul_ne_zero hp (sub_ne_zero.mpr hq)
  apply usable_of_num hd
  intro hu ht
  rw [T_W,hu,zero_add] at ht
  have hx := (mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr hp)
  apply mul_ne_zero D.sig he
  rw [determinant_W,hx,hu,mul_zero,mul_zero,sub_zero]

/-- The choice of orientation here is local to the degree-six count. -/
def BothEstimates (h : TwoQuditOp 3) (E : Axes z) (b : ℂ) :=
  Estimate h E.y ∧ Estimate h (W E b)

lemma count_of_estimates (D : Chart h z E b c p q) (ht : BothEstimates h E b) :
    hilb h 6 ≤ 14 :=
  (hilbert_six D D.dimensions.2.2 ht.1 ht.2).2.2

def Compute (h : TwoQuditOp 3) :=
  ∀ {z} {E : Axes z} {b c p q : ℂ}, Chart h z E b c p q →
    q ≠ 1 → Usable b c p q p → Usable b c p q (p-1) → BothEstimates h E b

lemma bound_one_way (F : Compute h) (D : Chart h z E b c p q)
    (hq : q ≠ 1) (he : revCost b c q ≠ 0) : hilb h 6 ≤ 14 :=
  count_of_estimates D (F D hq (estimate_y D he) (estimate_W D hq he))

theorem choose_direction (D : Chart h z E b c p q) (hf : IsFF1DOpenQ h 14)
    (F : Compute h) (G : Compute (revOp h)) : hilb h 6 ≤ 14 := by
  rcases D.choose_bound hf with ⟨hq,he⟩|⟨hq,he⟩
  · exact bound_one_way F D hq he
  obtain ⟨E',_,_,_,_,D'⟩ := D.reverse hf
  rw [← hilb_reverse]
  exact bound_one_way G D' hq he

end Kernel
end Twin

namespace Twin.Kernel

/-- A relation can record a chosen lift.  Only closure under sums
and scaling is needed. A single scalar coordinate that detects
nonzero outputs bounds the original kernel, even when lifts are
nonunique. -/
structure Record (h : TwoQuditOp 3) (x : V) (n : ℕ) (S : A h n → A h 0 → Prop) : Prop where
  cover : ∀ Z, pre x Z = 0 → ∃ t, S Z t
  scale : ∀ {Z t}, S Z t → ∀ a : ℂ, S (a • Z) (a • t)
  plus : ∀ {Z Z' t t'}, S Z t → S Z' t' → S (Z+Z') (t+t')
  detect : ∀ {Z t}, S Z t → t = 0 → Z = 0

lemma rank_scalars (h : TwoQuditOp 3) : finrank ℂ (A h 0) = 1 := by
  simp only [A,Subspace.dual_finrank_eq,QCert.degree_zero]

lemma scalar_pair (u v : A h 0) : ¬ LinearIndependent ℂ ![u,v] := by
  intro hi
  have hh := hi.fintype_card_le_finrank
  rw [Fintype.card_fin,rank_scalars] at hh
  omega

lemma rank_of_lifts {S : A h n → A h 0 → Prop}
    (P : ∀ Z, pre x Z = 0 → ∃ t, S Z t)
    (H : ∀ {Z Z' u v}, S Z u → S Z' v → ∀ a b : ℂ,
       a • u + b • v = 0 → a • Z + b • Z' = 0) : nullity h x n ≤ 1 := by
  by_contra! hn
  obtain ⟨Z,Z',hZ,hZ',hi⟩ := two_of_rank
    (S := LinearMap.ker (pre x : A h n →ₗ[ℂ] A h (n+1))) hn
  obtain ⟨u,hu⟩ := P Z (LinearMap.mem_ker.mp hZ)
  obtain ⟨v,hv⟩ := P Z' (LinearMap.mem_ker.mp hZ')
  apply scalar_pair u v
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  exact LinearIndependent.pair_iff.mp hi a b (H hu hv a b he)

lemma Record.bound {S : A h n → A h 0 → Prop} (R : Record h x n S) :
    nullity h x n ≤ 1 :=
  rank_of_lifts R.cover fun hu hv a b => R.detect (R.plus (R.scale hu a) (R.scale hv b))

lemma record_of_subspace {S : A h n → A h 0 → Prop}
    (P : ∀ Z, pre x Z = 0 → ∃ t, S Z t)
    (H : ∀ {Z Z' u v}, S Z u → S Z' v → ∀ a b : ℂ, S (a • Z + b • Z') (a • u + b • v))
    (K : ∀ {Z t}, S Z t → t = 0 → Z = 0) : nullity h x n ≤ 1 := by
  apply rank_of_lifts P
  intro Z Z' u v hu hv a b he
  exact K (H hu hv a b) he

end Twin.Kernel

namespace Twin.Kernel

/-- A convenient version in which each output has a type of witnesses. -/
lemma rank_of_witnesses {S : A h n → Type} (t : ∀ {Z}, S Z → A h 0)
    (P : ∀ Z, pre x Z = 0 → Nonempty (S Z))
    (H : ∀ {Z Z'} (u : S Z) (v : S Z'), ∀ a b : ℂ,
       a • t u + b • t v = 0 → a • Z + b • Z' = 0) : nullity h x n ≤ 1 := by
  apply rank_of_lifts (S := fun Z v => ∃ w : S Z, t w = v)
  · intro Z hZ
    obtain ⟨w⟩ := P Z hZ
    exact ⟨t w,w,rfl⟩
  rintro Z Z' _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
  exact H u v

end Twin.Kernel

end
end G10
end QR3
end PU2
