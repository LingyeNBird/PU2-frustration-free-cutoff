module

public import PU2.QutritRank3BinaryImage
public import PU2.QutritRank3Jump

@[expose] public section


/-!
# Cubic lifting and a triangular test for the square stratum

A nonsurjective cut gives a nonzero functional killed by that cut.
Extend its pullback to the three sets of first-bond equations. Their
three multipliers are ordinary vectors since each equation has a
single site left. This gives a family of explicit quadratic lifts.
The zero set of these lifts modulo the rows is exactly the kernel
plane of the cutting form.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {R S : Pair} {a b c : V}

namespace Head

section Linear
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

lemma factor_linear (L : E →ₗ[ℂ] F) (f : Module.Dual ℂ E)
    (hf : ∀ x, L x = 0 → f x = 0) :
    ∃ g : Module.Dual ℂ F, ∀ x, f x = g (L x) := by
  have ho : Function.Surjective L.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨B,hB⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ho)
  obtain ⟨g,hg⟩ := (f.comp B).exists_extend
  refine ⟨g,?_⟩
  intro x
  have e := LinearMap.congr_fun hB (L.rangeRestrict x)
  have h₁ : L (B (L.rangeRestrict x)) = L x := congrArg Subtype.val e
  have h₂ := hf (x-B (L.rangeRestrict x)) (by rw [map_sub,h₁,sub_self])
  rw [map_sub,sub_eq_zero] at h₂
  exact h₂.trans (LinearMap.congr_fun hg (L.rangeRestrict x)).symm

lemma missed [FiniteDimensional ℂ F] (L : E →ₗ[ℂ] F) (hs : ¬ Function.Surjective L) :
    ∃ f : Module.Dual ℂ F, (∃ y, f y ≠ 0) ∧ ∀ x, f (L x) = 0 := by
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨y,hy⟩ := hs
  have hn : (LinearMap.range L).mkQ y ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
    exact hy x hx
  obtain ⟨f,hf⟩ := functional_ne hn
  refine ⟨f.comp (LinearMap.range L).mkQ,⟨y,hf⟩,?_⟩
  intro x
  have h₀ : (LinearMap.range L).mkQ (L x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
  rw [LinearMap.comp_apply,h₀,map_zero]

end Linear

def allBonds (h : TwoQuditOp 3) (z : V) (R S : Pair) :
    Family h 2 →ₗ[ℂ] ((V × V) × V) :=
  (((asLetter h).comp (bond h 1 R)).prod ((asLetter h).comp (bond h 1 S))).prod
    ((asLetter h).comp (bond h 1 (tensorVecQ z z)))

lemma joint_lift (T : Table h z R S) (L : V) (f : Module.Dual ℂ (GS h 2))
    (hf : ∀ Φ, f (cut h 2 L Φ) = 0) :
    ∃ g : Module.Dual ℂ ((V × V) × V), ∀ A, f (read h 2 L A) = g (allBonds h z R S A) := by
  apply factor_linear (allBonds h z R S) (f.comp (read h 2 L))
  intro A hA
  have hr : asLetter h (bond h 1 R A) = 0 := congrArg (fun p => p.1.1) hA
  have hs : asLetter h (bond h 1 S A) = 0 := congrArg (fun p => p.1.2) hA
  have hz : asLetter h (bond h 1 (tensorVecQ z z) A) = 0 := congrArg Prod.snd hA
  have hm : A ∈ LinearMap.range (pieces h 2) := by
    rw [show LinearMap.range (pieces h 2) = _ from range_pieces T 1]
    have hi := (injective_iff_map_eq_zero _).mp (asLetter_inj h)
    refine ⟨?_,LinearMap.mem_ker.mpr (Prod.ext (hi _ hr) (hi _ hs))⟩
    have he := hi _ hz
    rw [bond_tensor] at he
    exact LinearMap.mem_ker.mpr he
  obtain ⟨Φ,rfl⟩ := hm
  rw [LinearMap.comp_apply,read_pieces,hf]

lemma split_bonds (g : Module.Dual ℂ ((V × V) × V)) :
    ∃ a b c : V, ∀ x y z : V, g ((x,y),z) = ev a x + ev b y + ev c z := by
  let f₁ : V →ₗ[ℂ] (V × V) × V := (LinearMap.inl ℂ (V × V) V).comp (LinearMap.inl ℂ V V)
  let f₂ : V →ₗ[ℂ] (V × V) × V := (LinearMap.inl ℂ (V × V) V).comp (LinearMap.inr ℂ V V)
  let f₃ : V →ₗ[ℂ] (V × V) × V := LinearMap.inr ℂ (V × V) V
  refine ⟨represent (g.comp f₁),represent (g.comp f₂),represent (g.comp f₃),?_⟩
  intro x y z
  rw [ev_represent,ev_represent,ev_represent]
  change g ((x,y),z) = g (f₁ x) + g (f₂ y) + g (f₃ z)
  rw [← map_add,← map_add]
  apply congrArg g
  change ((x,y),z) = ((x,0),0) + ((0,y),0) + ((0,0),z)
  simp

lemma row_read (R : Pair) (u a : V) (Φ : GS h 2) :
    ev a (asLetter h (bond h 1 R (place u Φ))) =
      tensorVecQ (firstEval u R) a ⬝ᵥ asPair h Φ := by
  rw [bond_place,← right_eval_first,← QSkew.val₂_sum]
  rfl

/-- Row combination obtained after fixing the first letter at u. -/
def residual (z : V) (R S : Pair) (a b c u : V) : Pair :=
  tensorVecQ (firstEval u R) a + tensorVecQ (firstEval u S) b +
    ev z u • tensorVecQ z c

lemma lift_read (T : Table h z R S) (L : V) (f : Module.Dual ℂ (GS h 2))
    (hf : ∀ Φ, f (cut h 2 L Φ) = 0) :
    ∃ a b c : V, ∀ u (Φ : GS h 2), residual z R S a b c u ⬝ᵥ asPair h Φ =
      ev L u * f Φ := by
  obtain ⟨g,hg⟩ := joint_lift T L f hf
  obtain ⟨a,b,c,he⟩ := split_bonds g
  refine ⟨a,b,c,?_⟩
  intro u Φ
  have hh := hg (place u Φ)
  rw [read_place,map_smul,smul_eq_mul] at hh
  rw [hh]
  change _ = g ((asLetter h (bond h 1 R (place u Φ)),asLetter h (bond h 1 S (place u Φ))),
    asLetter h (bond h 1 (tensorVecQ z z) (place u Φ)))
  rw [he,row_read,row_read,row_read,firstEval_tensor,ev_comm u z,tensor_scale_left,
    residual,add_dotProduct,add_dotProduct]

end Head
open Head


def CutOnto (h : TwoQuditOp 3) (L : V) : Prop := Function.Surjective (cut h 2 L)

lemma cut_nil (Φ : GS h (n+1)) : cut h n 0 Φ = 0 := by
  apply Subtype.ext
  funext t
  simp [cut_apply]

lemma CutOnto.scale (H : CutOnto h x) {k : ℂ} (hk : k ≠ 0) : CutOnto h (k • x) := by
  intro Φ
  obtain ⟨Ψ,hΨ⟩ := H (k⁻¹ • Φ)
  exact ⟨Ψ,by rw [QSkew.cut_smul,hΨ,smul_inv_smul₀ hk]⟩

lemma CutOnto.ray (H : CutOnto h x) (hy : y ≠ 0) (hr : QBranch.ray x = QBranch.ray y) :
    CutOnto h y := by
  obtain ⟨c,rfl⟩ := scalar_of_ray hr
  exact H.scale (by intro he; exact hy (by rw [he,zero_smul]))

lemma CutOnto.zero {L : V} (H : CutOnto h L) {f : Module.Dual ℂ (GS h 2)}
    (he : ∀ Φ, f (cut h 2 L Φ) = 0) : f = 0 := by
  apply LinearMap.ext
  intro Φ
  obtain ⟨Ψ,rfl⟩ := H Φ
  exact he Ψ

namespace Table

/-- In particular every choice of a direction in the plane of L gives
a relation. A direction outside it always gives a nonrelation. -/
theorem lift (T : Table h z R S) {L : V} (hn : ¬ CutOnto h L) :
    ∃ a b c : V, ∀ u, residual z R S a b c u ∈ rowSpaceQ h ↔ ev L u = 0 := by
  obtain ⟨f,⟨Φ,hΦ⟩,hf⟩ := missed (cut h 2 L) hn
  obtain ⟨a,b,c,he⟩ := lift_read T L f hf
  refine ⟨a,b,c,?_⟩
  intro u
  rw [qutrit_row_iff_annihilates]
  constructor
  · intro hj
    have hh := hj _ (asPair_mem h Φ)
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_right hΦ
  · intro h₀ M hm
    rw [← asPair_range] at hm
    obtain ⟨Ψ,rfl⟩ := hm
    rw [he,h₀,zero_mul]

lemma cut_of_rows (T : Table h z R S) {L : V} (hu : ev L u ≠ 0)
    (he : ∀ a b c : V, (∀ v, ev L v = 0 → residual z R S a b c v ∈ rowSpaceQ h) →
      residual z R S a b c u ∈ rowSpaceQ h) : CutOnto h L := by
  by_contra hn
  obtain ⟨a,b,c,hc⟩ := T.lift hn
  exact hu ((hc _).mp (he a b c (fun v hv => (hc v).mpr hv)))

lemma cut_of_two_rows (T : Table h z R S) {L : V}
    (hu : ev L u ≠ 0) (hv : ev L v = 0) (hw : ev L w = 0)
    (he : ∀ a b c : V, residual z R S a b c v ∈ rowSpaceQ h →
      residual z R S a b c w ∈ rowSpaceQ h →
      residual z R S a b c u ∈ rowSpaceQ h) : CutOnto h L :=
  T.cut_of_rows hu (fun a b c hh => he a b c (hh v hv) (hh w hw))

theorem full_triangle (_T : Table h z R S) (hu : ev z u = 0) (hv : ev z v = 0)
    (hr : firstEval u R = 0)
    (hs : CutOnto h (firstEval u S)) (ht : CutOnto h (firstEval v R)) :
    Full h z R S := by
  apply top_unique
  rintro ⟨X,Y⟩ _
  obtain ⟨Φ,hΦ⟩ := ht X
  obtain ⟨Ψ,hΨ⟩ := hs (Y-cut h 2 (firstEval v S) Φ)
  have h₁ := output_pair hu Ψ R S
  have h₂ := output_pair hv Φ R S
  rw [hr,cut_nil,hΨ] at h₁
  rw [hΦ] at h₂
  have he := (output h 2 z R S).add_mem h₁ h₂
  simpa only [Prod.mk_add_mk,zero_add,sub_add_cancel] using he

theorem triangle_estimate (T : Table h z R S) (hu : ev z u = 0) (hv : ev z v = 0)
    (hr : firstEval u R = 0)
    (hs : CutOnto h (firstEval u S)) (ht : CutOnto h (firstEval v R)) :
    SquareBounds h := T.estimate (T.full_triangle hu hv hr hs ht)

end Table

end
end QR3
end PU2
