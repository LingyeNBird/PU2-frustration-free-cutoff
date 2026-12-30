module

public import PU2.QutritRank4SevenIndependent
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section


/-!
# Common parametrizations of the two projections

The rows of the seven edges obey two independent relations with weights
w and t*w. On the other projection, both weighted lists of evaluations
belong to the same four-dimensional kernel. The two consecutive
intertwining equations thus impose at most eight conditions on nine
unknown coefficients. Their nontrivial solution automatically gives
an invertible change of coordinates.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix Polynomial
open Matrix QBoundary

noncomputable section
namespace Conic

abbrev List7 := Fin 7 → V
abbrev Weights := Fin 7 → ℂ
abbrev Triple := V × V × V

def Spans (x : List7) : Prop := ∀ s : Finset (Fin 7), 4 ≤ s.card →
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : ↥s => x i))) = 3

def chart (t : ℂ) : V := ![1,t,t^2]

lemma chart_ne (t : ℂ) : chart t ≠ 0 :=
  fun he => one_ne_zero (congrFun he 0)

def cols (y : List7) : Matrix (Fin 3) (Fin 7) ℂ := Matrix.of fun a i => y i a

lemma rank_cols (y : List7) (hy : Spans y) : (cols y).rank = 3 := by
  have hr := hy Finset.univ (by simp)
  have hsub : Submodule.span ℂ (Set.range (fun i : ↥(Finset.univ : Finset (Fin 7)) => y i)) ≤
      Submodule.span ℂ (Set.range (cols y).col) := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  have hl := Submodule.finrank_mono hsub
  have hu := Submodule.finrank_le (Submodule.span ℂ (Set.range (cols y).col))
  rw [hr,Matrix.finrank_span_range_col] at hl
  rw [Matrix.finrank_span_range_col,Module.finrank_fin_fun] at hu
  exact le_antisymm hu hl

def N (y : List7) := LinearMap.ker (cols y).mulVecLin

lemma rank_N (y : List7) (hy : Spans y) : Module.finrank ℂ (N y) = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker (cols y).mulVecLin
  rw [Matrix.finrank_range_mulVecLin,rank_cols y hy,Module.finrank_fin_fun] at h
  unfold N
  omega

def weighted (x : List7) (w : Weights) : V →ₗ[ℂ] Weights where
  toFun f i := w i * ev f (x i)
  map_add' _ _ := by
    ext i
    change w i * ((_ + _) ⬝ᵥ x i) = _ + _
    rw [add_dotProduct,mul_add]
    rfl
  map_smul' _ _ := by
    ext i
    change w i * ((_ • _) ⬝ᵥ x i) = _ * _
    rw [smul_dotProduct,smul_eq_mul,mul_left_comm]
    rfl

def Cancel (x y : List7) (w : Weights) : Prop :=
  ∀ f : V, weighted x w f ∈ N y

lemma cancel_of_sum {x y : List7} {w : Weights}
    (hs : ∑ i, w i • tensorVecQ (x i) (y i) = 0) : Cancel x y w := by
  intro f
  apply LinearMap.mem_ker.mpr
  ext a
  have he := congrArg (firstEval f) hs
  simp only [map_sum,map_smul,firstEval_tensor,map_zero,smul_smul] at he
  change (∑ i, y i a * (w i * ev f (x i))) = 0
  simp only [fun i => mul_comm (y i a)]
  exact (show (∑ i, (w i * ev f (x i)) * y i a) = 0 by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun he a)

lemma cancel_of_sum_rev {x y : List7} {w : Weights}
    (hs : ∑ i, w i • tensorVecQ (x i) (y i) = 0) : Cancel y x w := by
  intro f
  apply LinearMap.mem_ker.mpr
  ext a
  have he := congrArg (lastEval f) hs
  simp only [map_sum,map_smul,lastEval_tensor,map_zero,smul_smul] at he
  change (∑ i, x i a * (w i * ev f (y i))) = 0
  simp only [fun i => mul_comm (x i a)]
  exact (show (∑ i, (w i * ev f (y i)) * x i a) = 0 by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun he a)

def system {x y : List7} {w t : Weights}
    (h₀ : Cancel x y w) (h₁ : Cancel x y (fun i => t i * w i)) :
    Triple →ₗ[ℂ] (↥(N y) × ↥(N y)) :=
  let A := (weighted x w).codRestrict (N y) h₀
  let B := (weighted x (fun i => t i * w i)).codRestrict (N y) h₁
  { toFun := fun p => (A p.2.1 - B p.1, A p.2.2 - B p.2.1)
    map_add' := by
      intro a b
      simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
      congr 1 <;> abel
    map_smul' := by
      intro a b
      simp [smul_sub] }

lemma system_solution {x y : List7} {w t : Weights} (hy : Spans y)
    (hw : ∀ i, w i ≠ 0) (h₀ : Cancel x y w) (h₁ : Cancel x y (fun i => t i * w i)) :
    ∃ p : Triple, p ≠ 0 ∧ ∀ i,
      ev p.2.1 (x i) = t i * ev p.1 (x i) ∧
      ev p.2.2 (x i) = t i * ev p.2.1 (x i) := by
  let L := system h₀ h₁
  have hne : LinearMap.ker L ≠ ⊥ := by
    intro he
    have hl := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    simp only [Triple,Module.finrank_prod,V,Qudit,Module.finrank_fin_fun,rank_N y hy] at hl
    omega
  obtain ⟨p,hp,hpn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have he := LinearMap.mem_ker.mp hp
  have aux (f g : V) (heq : weighted x w g - weighted x (fun i => t i * w i) f = 0)
      (i : Fin 7) : ev g (x i) = t i * ev f (x i) := by
    have hh : w i * ev g (x i) = t i * w i * ev f (x i) :=
      sub_eq_zero.mp (congrFun heq i)
    apply mul_left_cancel₀ (hw i)
    rw [hh,mul_comm (t i) (w i),mul_assoc]
  exact ⟨p,hpn,fun i =>
    ⟨aux _ _ (congrArg (fun r : ↥(N y) × ↥(N y) => r.1.val) he) i,
     aux _ _ (congrArg (fun r : ↥(N y) × ↥(N y) => r.2.val) he) i⟩⟩

def frame (p : Triple) : V →ₗ[ℂ] V where
  toFun v := ![ev p.1 v,ev p.2.1 v,ev p.2.2 v]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

lemma frame_ne {p : Triple} (hp : p ≠ 0) : frame p ≠ 0 := by
  intro he
  have hf (i j : Fin 3) : frame p (Pi.single j 1) i = 0 :=
    congrFun (LinearMap.congr_fun he _) i
  apply hp
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · exact (ev_single _ _).symm.trans (hf 0 j)
  · exact (ev_single _ _).symm.trans (hf 1 j)
  · exact (ev_single _ _).symm.trans (hf 2 j)

lemma four_nonzero {x : List7} (hx : Spans x) {σ : Weights}
    {F : V →ₗ[ℂ] V} (hF : F ≠ 0) {t : Weights}
    (he : ∀ i, F (x i) = σ i • chart (t i)) : 4 ≤ (Active σ).card := by
  by_contra! h
  let s := Finset.univ \ Active σ
  have hs : 4 ≤ s.card := by
    unfold s
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have htop : Submodule.span ℂ (Set.range (fun i : ↥s => x i)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((hx s hs).trans (Module.finrank_fin_fun ℂ).symm)
  have hle : Submodule.span ℂ (Set.range (fun i : ↥s => x i)) ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    have hi := (Finset.mem_sdiff.mp i.2).2
    have hz : σ i = 0 := Classical.byContradiction fun hne => hi ((active_mem _ _).mpr hne)
    rw [he,hz,zero_smul]
  rw [htop,top_le_iff] at hle
  exact hF (LinearMap.ker_eq_top.mp hle)

open Polynomial in
lemma chart_spans {ι : Type} [Fintype ι] {t : ι → ℂ} (ht : Function.Injective t)
    (hc : 3 ≤ Fintype.card ι) (z : V) (hz : ∀ i, ev z (chart (t i)) = 0) : z = 0 := by
  let f : ℂ[X] := C (z 0) + C (z 1) * X + C (z 2) * X ^ 2
  have he (i : ι) : f.eval (t i) = 0 := by
    simpa [f,ev_apply,chart,Fin.sum_univ_three] using hz i
  have hd : f.natDegree ≤ 2 := by
    unfold f
    compute_degree!
  have h0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero f ht he (by omega)
  ext i
  have hf := congrArg (fun p : ℂ[X] => p.coeff i.val) h0
  fin_cases i <;> simpa [f,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hf

lemma frame_bijective {x : List7} (hx : Spans x) {σ t : Weights}
    (ht : Function.Injective t) {F : V →ₗ[ℂ] V} (hF : F ≠ 0)
    (he : ∀ i, F (x i) = σ i • chart (t i)) : Function.Bijective F := by
  have hsurj : Function.Surjective F := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [Module.finrank_fin_fun]
    by_contra! hlt
    obtain ⟨z,hz,hann⟩ := EdgeRank.exists_annihilator _ hlt
    have hc : 3 ≤ Fintype.card ↥(Active σ) := by
      rw [Fintype.card_coe]
      exact le_trans (by decide : 3 ≤ 4) (four_nonzero hx hF he)
    apply hz
    apply chart_spans (ht.comp (Subtype.val_injective : Function.Injective
      (Subtype.val : ↥(Active σ) → Fin 7))) hc
    intro i
    have hv : ev z (F (x i)) = 0 := hann _ (LinearMap.mem_range_self _ _)
    rw [he,map_smul,smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left ((active_mem _ _).mp i.2)
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj,hsurj⟩

/-- A chart in the original vertex space, with the scalar factors recorded. -/
def Param (x : List7) (t : Weights) (E : V ≃ₗ[ℂ] V) : Prop :=
  ∀ i, ∃ c : ℂ, c ≠ 0 ∧ x i = c • E (chart (t i))

theorem make_chart {x y : List7} {w t : Weights}
    (hx : Spans x) (hy : Spans y) (hn : ∀ i, x i ≠ 0)
    (hw : ∀ i, w i ≠ 0) (ht : Function.Injective t) (h₀ : Cancel x y w)
    (h₁ : Cancel x y (fun i => t i * w i)) :
    ∃ E : V ≃ₗ[ℂ] V, Param x t E := by
  obtain ⟨p,hp,he⟩ := system_solution hy hw h₀ h₁
  let σ := fun i => ev p.1 (x i)
  have hF (i : Fin 7) : frame p (x i) = σ i • chart (t i) := by
    obtain ⟨h₁,h₂⟩ := he i
    ext j
    fin_cases j <;> simp [frame,chart,σ,h₁,h₂] <;> ring
  let D := LinearEquiv.ofBijective (frame p) (frame_bijective hx ht (frame_ne hp) hF)
  refine ⟨D.symm,fun i => ⟨σ i,?_,?_⟩⟩
  · intro hz
    have hh : D (x i) = 0 := (hF i).trans (by rw [hz,zero_smul])
    exact hn i (D.map_eq_zero_iff.mp hh)
  · rw [← map_smul,← hF]
    exact (D.symm_apply_apply _).symm

end Conic

namespace Path
open Conic
variable {h : TwoQuditOp 3}

lemma spans_src (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) : Spans p.src := by
  intro s hs
  apply p.src_full hn hk (Subtype.val : ↥s → Fin 7) Subtype.val_injective
  rwa [Fintype.card_coe]

lemma spans_dst (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) : Spans p.dst := by
  intro s hs
  apply p.dst_full hn hk (Subtype.val : ↥s → Fin 7) Subtype.val_injective
  rwa [Fintype.card_coe]

/-- Simultaneous quadratic charts, constructed without a classification
of curves or a choice of geometric component. -/
theorem charts (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) :
    ∃ (t : Weights) (E F : V ≃ₗ[ℂ] V), Function.Injective t ∧ Param p.src t E ∧
      Param p.dst t F := by
  obtain ⟨w,t,hw,ht,hr,hs⟩ := p.parameters hn hk
  have hx := p.spans_src hn hk
  have hy := p.spans_dst hn hk
  obtain ⟨E,hE⟩ := make_chart hx hy (fun _ => p.nz _) hw ht
    (cancel_of_sum hr) (cancel_of_sum hs)
  obtain ⟨F,hF⟩ := make_chart hy hx (fun _ => p.nz _) hw ht
    (cancel_of_sum_rev hr) (cancel_of_sum_rev hs)
  exact ⟨t,E,F,ht,hE,hF⟩

end Path

namespace Conic

def quad (x : V) := x 0 * x 2 - x 1 ^ 2
def pole : V := ![0,0,1]

lemma quad_smul (c : ℂ) (x : V) : quad (c • x) = c^2 * quad x := by
  simp only [quad,Pi.smul_apply,smul_eq_mul]
  ring

lemma quad_chart (t : ℂ) : quad (chart t) = 0 := by
  simp [quad,chart]

lemma quad_pole : quad pole = 0 := by
  simp [quad,pole]

lemma cases_of_quad {x : V} (hx : quad x = 0) :
    (∃ t c : ℂ, x = c • chart t) ∨ ∃ c : ℂ, x = c • pole := by
  unfold quad at hx
  by_cases h₀ : x 0 = 0
  · have h₁ : x 1 = 0 := by simpa [h₀] using hx
    right
    refine ⟨x 2,?_⟩
    ext i
    fin_cases i <;> simp [h₀,h₁,pole]
  · left
    refine ⟨x 1 / x 0,x 0,?_⟩
    ext i
    fin_cases i <;> simp [chart]
    · field_simp
    · field_simp
      linear_combination hx

end Conic
end
end QBranch
end PU2
