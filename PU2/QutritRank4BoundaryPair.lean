module

public import PU2.QutritRank4BoundaryBounds

@[expose] public section


/-!
# The two-site pencil for both remaining qutrit ranks

Choose just five independent kernel elements, even for a larger kernel.
The transposed evaluation pencil has full collective row support. The
verified 5 by 3 bounded-rank obstruction then gives a surjective contraction
unless those five elements have a common right annihilator. That exception
already supplies a product loop in a binary subspace.
-/

namespace PU2
namespace QBoundary

open scoped BigOperators Matrix
open Matrix
noncomputable section

variable {d : ℕ}

/-- Single-site linear functional with no conjugation. -/
def ev (z : Qudit d) : Qudit d →ₗ[ℂ] ℂ where
  toFun v := z ⬝ᵥ v
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

lemma ev_apply (z v : Qudit d) : ev z v = ∑ i, z i * v i := rfl

lemma ev_single (z : Qudit d) (i : Fin d) : ev z (Pi.single i 1) = z i := by
  simp [ev_apply, Pi.single_apply]

lemma ev_surjective {z : Qudit d} (hz : z ≠ 0) : Function.Surjective (ev z) := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  intro a
  refine ⟨(a / z i) • Pi.single i 1, ?_⟩
  rw [map_smul, ev_single, smul_eq_mul, div_mul_cancel₀ _ hi]

lemma plane_dim {z : Qudit 3} (hz : z ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (ev z)) = 2 := by
  have hr := LinearMap.finrank_range_add_finrank_ker (ev z)
  rw [LinearMap.range_eq_top.mpr (ev_surjective hz), finrank_top, Module.finrank_self] at hr
  have hv : Module.finrank ℂ (Qudit 3) = 3 := Module.finrank_fin_fun ℂ
  omega

/-- Each column of a pair in this subspace lies in the prescribed plane. -/
def pencil (h : TwoQuditOp d) (z : Qudit d) : Submodule ℂ (TwoQudit d) :=
  (LinearMap.ker (EdgeRank.left (opKerQ h) z)).map (opKerQ h).subtype

lemma pencil_iff (h : TwoQuditOp d) (z : Qudit d) (N : TwoQudit d) :
    N ∈ pencil h z ↔ N ∈ opKerQ h ∧ ∀ b, (fun a => N (a,b)) ∈ LinearMap.ker (ev z) := by
  constructor
  · rintro ⟨M,hM,rfl⟩
    exact ⟨M.2,fun b => congrFun (LinearMap.mem_ker.mp hM) b⟩
  · rintro ⟨hN,hcol⟩
    exact ⟨⟨N,hN⟩, LinearMap.mem_ker.mpr (funext fun b =>
      LinearMap.mem_ker.mp (hcol b)),rfl⟩

lemma pencil_tensor (h : TwoQuditOp d) (z : Qudit d) :
    pencil h z = opKerQ h ⊓ tensorSubspace (LinearMap.ker (ev z)) ⊤ := by
  ext M
  rw [pencil_iff, Submodule.mem_inf, mem_tensorSubspace_iff_slices]
  exact ⟨fun ⟨ha,hb⟩ => ⟨ha,hb,fun _ => trivial⟩, fun hM => ⟨hM.1,hM.2.1⟩⟩

lemma pencil_asPair (h : TwoQuditOp d) (z : Qudit d) :
    (D h 2 z).map (asPair h) = pencil h z := by
  have he (Φ : GroundSpace1DOpenQ h 2) :
      Φ ∈ D h 2 z ↔ ∀ b, (fun a => asPair h Φ (a,b)) ∈ LinearMap.ker (ev z) := by
    rw [mem_D_iff h 1]
    constructor
    · intro hΦ b
      exact hΦ ![b]
    · intro hΦ t
      have ht : t = ![t 0] := by funext i; fin_cases i; rfl
      rw [ht]
      exact LinearMap.mem_ker.mp (hΦ (t 0))
  ext M
  rw [pencil_iff]
  constructor
  · rintro ⟨Φ,hΦ,rfl⟩
    exact ⟨asPair_mem h Φ,(he Φ).mp hΦ⟩
  · rintro ⟨hM,hc⟩
    rw [← asPair_range] at hM
    obtain ⟨Φ,rfl⟩ := hM
    exact ⟨Φ,(he Φ).mpr hc,rfl⟩

lemma pencil_finrank (h : TwoQuditOp d) (z : Qudit d) :
    Module.finrank ℂ (D h 2 z) = Module.finrank ℂ (pencil h z) := by
  rw [← pencil_asPair]
  exact (Submodule.equivMapOfInjective (asPair h) (asPair_injective h) (D h 2 z)).finrank_eq

lemma pencil_rank_add (h : TwoQuditOp d) (z : Qudit d) :
    Module.finrank ℂ (LinearMap.range (EdgeRank.left (opKerQ h) z)) +
      Module.finrank ℂ (D h 2 z) = Module.finrank ℂ (opKerQ h) := by
  rw [pencil_finrank, pencil]
  let S := LinearMap.ker (EdgeRank.left (opKerQ h) z)
  have eq := (Submodule.equivMapOfInjective (opKerQ h).subtype Subtype.val_injective S).finrank_eq
  rw [← eq]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- A common annihilator on the right of any five-space is already
sufficient for a binary product state, irrespective of the other pairs. -/
theorem ff_of_five_on_plane (h : TwoQuditOp 3)
    (K : Submodule ℂ (TwoQudit 3)) (hK : K ≤ opKerQ h)
    (hk : 5 ≤ Module.finrank ℂ K) (z : Qudit 3) (hz : z ≠ 0)
    (hzK : ∀ M ∈ K, ∀ a, ev z (fun b => M (a,b)) = 0) :
    ∀ L, IsFF1DOpenQ h L := by
  let S := LinearMap.ker (ev z)
  have hs : Module.finrank ℂ S = 2 := plane_dim hz
  let l := EdgeRank.left K z
  have hl : LinearMap.range l ≤ S := by
    rintro _ ⟨M,rfl⟩
    rw [LinearMap.mem_ker]
    change (∑ b, z b * ∑ a, z a * M.val (a,b)) = 0
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have eq := hzK M.val M.2 a
    rw [ev_apply] at eq
    calc
      _ = z a * (∑ b, z b * M.val (a,b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [eq, mul_zero]
  have hl' := Submodule.finrank_mono hl
  have hr := LinearMap.finrank_range_add_finrank_ker l
  let T := LinearMap.ker l
  have ht : 3 ≤ Module.finrank ℂ T := by unfold T; omega
  have hsub : T.map K.subtype ≤ opKerQ h ⊓ tensorSubspace S S := by
    rintro _ ⟨M,hM,rfl⟩
    refine ⟨hK M.2, (mem_tensorSubspace_iff_slices S S _).mpr ⟨?_,?_⟩⟩
    · exact fun b => LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hM) b)
    · exact fun a => LinearMap.mem_ker.mpr (hzK M.val M.2 a)
  apply (qubit_subspace_dimK_ge_three_imp_prodState h S hs _).2
  exact ht.trans ((Submodule.equivMapOfInjective K.subtype Subtype.val_injective T).finrank_eq.le.trans
    (Submodule.finrank_mono hsub))

/-- Five independent pairs with no common right annihilator give a
surjective left evaluation for at least one covector. -/
theorem five_pencil (h : TwoQuditOp 3) (hk : 5 ≤ Module.finrank ℂ (opKerQ h))
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    ∃ z, Function.Surjective (EdgeRank.left (opKerQ h) z) := by
  classical
  let K := opKerQ h
  let e : Fin 5 → Fin (Module.finrank ℂ K) := Fin.castLE hk
  have he : Function.Injective e := by
    intro i j h₀
    have hval := congrArg Fin.val h₀
    exact Fin.ext hval
  let b : Fin 5 → K := (Module.finBasis ℂ K) ∘ e
  have hb : LinearIndependent ℂ b := (Module.finBasis ℂ K).linearIndependent.comp e he
  let W := Submodule.span ℂ (Set.range b)
  have hw : Module.finrank ℂ W = 5 := by
    rw [show W = Submodule.span ℂ (Set.range b) from rfl, finrank_span_eq_card hb, Fintype.card_fin]
  let M : Qudit 3 →ₗ[ℂ] Matrix (Fin 5) (Fin 3) ℂ :=
    { toFun := fun z => Matrix.of fun i j => EdgeRank.left K z (b i) j
      map_add' := fun z v => by
        ext i j
        simp [EdgeRank.left_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a z => by
        ext i j
        simp [EdgeRank.left_apply, Finset.mul_sum, mul_assoc] }
  have hentry (z v : Qudit 3) (i : Fin 5) :
      (M z *ᵥ v) i = v ⬝ᵥ EdgeRank.left K z (b i) := by
    rw [dotProduct_comm]
    rfl
  have hall : (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) = ⊤ := by
    let U := ⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin
    by_contra hne
    have hlt : Module.finrank ℂ U < 5 := by
      have ht := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      rw [finrank_top, Module.finrank_fin_fun] at ht
      exact ht
    obtain ⟨c,hc,hann⟩ := EdgeRank.exists_annihilator U hlt
    have hzero : ∑ i : Fin 5, c i • b i = 0 := by
      apply Subtype.ext
      funext p
      have hu (z v : Qudit 3) : M z *ᵥ v ∈ U :=
        Submodule.mem_iSup_of_mem z ⟨v,rfl⟩
      have hx := hann _ (hu (Pi.single p.1 1) (Pi.single p.2 1))
      rw [dotProduct] at hx
      simp_rw [hentry] at hx
      simpa [dotProduct, EdgeRank.left_apply, Pi.single_apply,
        Finset.sum_apply, Submodule.coe_sum] using hx
    exact hc (funext fun i => Fintype.linearIndependent_iff.mp hb c hzero i)
  have hright : ∀ v : Qudit 3, (∀ z, M z *ᵥ v = 0) → v = 0 := by
    intro v hv
    by_contra hne
    let L := W.map K.subtype
    have hl : Module.finrank ℂ L = 5 :=
      (Submodule.equivMapOfInjective K.subtype Subtype.val_injective W).finrank_eq.symm.trans hw
    refine hn (ff_of_five_on_plane h L (by rintro _ ⟨u,_,rfl⟩; exact u.2)
      hl.ge v hne ?_)
    rintro _ ⟨u,hu,rfl⟩ a
    let f := (ev v).comp (EdgeRank.left K (Pi.single a 1))
    have hsub : W ≤ LinearMap.ker f := by
      rw [show W = Submodule.span ℂ (Set.range b) from rfl, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      exact (hentry (Pi.single a 1) v i).symm.trans (congrFun (hv (Pi.single a 1)) i)
    have hx := LinearMap.mem_ker.mp (hsub hu)
    have hx' : EdgeRank.left K (Pi.single a 1) u = fun j => u.val (a,j) := by
      ext j
      simp [EdgeRank.left_apply, Pi.single_apply]
    change ev v (EdgeRank.left K (Pi.single a 1) u) = 0 at hx
    rwa [hx'] at hx
  by_contra! hnex
  refine bounded_rank2_mat53_impossible M ?_ hright hall
  intro z
  have hlt : Module.finrank ℂ (LinearMap.range (EdgeRank.left K z)) < 3 := by
    have hne : LinearMap.range (EdgeRank.left K z) ≠ ⊤ :=
      fun h₀ => hnex z (LinearMap.range_eq_top.mp h₀)
    have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top, Module.finrank_fin_fun] at h1
    exact h1
  obtain ⟨v,hv,ha⟩ := EdgeRank.exists_annihilator _ hlt
  have hker : v ∈ LinearMap.ker (M z).mulVecLin := by
    rw [LinearMap.mem_ker]
    ext i
    exact (hentry z v i).trans (ha _ (LinearMap.mem_range_self _ _))
  have hkpos : 0 < Module.finrank ℂ (LinearMap.ker (M z).mulVecLin) := by
    rw [Module.finrank_pos_iff]
    exact ⟨⟨v,hker⟩,0,fun h₀ => hv (congrArg Subtype.val h₀)⟩
  have hr := LinearMap.finrank_range_add_finrank_ker (M z).mulVecLin
  rw [Module.finrank_fin_fun] at hr
  omega


/-- The minimum nullity at a site of a two-qutrit chain is exactly the
dimension of the pair kernel minus three, for finite systems in the
large-kernel range. -/
theorem pair_dimension (h : TwoQuditOp 3) (hk : 5 ≤ Module.finrank ℂ (opKerQ h))
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    dim h 2 + 3 = Module.finrank ℂ (opKerQ h) := by
  obtain ⟨z,hz⟩ := five_pencil h hk hn
  have hr := pencil_rank_add h z
  rw [LinearMap.range_eq_top.mpr hz, finrank_top, Module.finrank_fin_fun] at hr
  have hu := dim_le h 2 z
  obtain ⟨w,hw⟩ := exists_dim_eq h 2
  have hr' := pencil_rank_add h w
  have hl := Submodule.finrank_le (LinearMap.range (EdgeRank.left (opKerQ h) w))
  rw [Module.finrank_fin_fun] at hl
  omega

theorem pair_dimension_rev (h : TwoQuditOp 3) (hk : 5 ≤ Module.finrank ℂ (opKerQ h))
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    dim (revOp h) 2 + 3 = Module.finrank ℂ (opKerQ h) := by
  have h' : ¬ ∀ L, IsFF1DOpenQ (revOp h) L :=
    fun hf => hn (fun L => (isFF1DOpenQ_revOp_iff h L).mp (hf L))
  rw [← finrank_opKerQ_revOp_b4 h] at hk ⊢
  exact pair_dimension _ hk h'

lemma mem_pencil_product (h : TwoQuditOp d) (z u v : Qudit d) (hv : v ≠ 0) :
    tensorVecQ u v ∈ pencil h z ↔ tensorVecQ u v ∈ opKerQ h ∧ ev z u = 0 := by
  rw [pencil_iff]
  apply and_congr_right
  intro _
  constructor
  · intro hcol
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h0
      exact hv (funext h0)
    have hc := LinearMap.mem_ker.mp (hcol i)
    apply (mul_eq_zero.mp (show ev z u * v i = 0 from ?_)).resolve_right hi
    rw [ev_apply, Finset.sum_mul]
    simpa [ev_apply, tensorVecQ, mul_assoc] using hc
  · intro he b
    rw [LinearMap.mem_ker, ev_apply]
    simpa [ev_apply, tensorVecQ, Finset.sum_mul, mul_assoc] using
      congrArg (fun t : ℂ => t * v b) he

end
end QBoundary

theorem qutrit_dimK_five_generic_d2 (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    QBoundary.dim h 2 = 2 ∧ QBoundary.dim (revOp h) 2 = 2 := by
  have h₁ := QBoundary.pair_dimension h hk.ge hn
  have h₂ := QBoundary.pair_dimension_rev h hk.ge hn
  omega

theorem qutrit_dimK_six_generic_d2 (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    QBoundary.dim h 2 = 3 ∧ QBoundary.dim (revOp h) 2 = 3 := by
  have h₁ := QBoundary.pair_dimension h (by omega) hn
  have h₂ := QBoundary.pair_dimension_rev h (by omega) hn
  omega


/-- In the rank-four finite case a minimizing cut is automatically
nonzero. This packages the actual pencil, not just its minimum. -/
theorem qutrit_dimK_five_pencil_exists (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    ∃ z : Qudit 3, z ≠ 0 ∧ Module.finrank ℂ (QBoundary.pencil h z) = 2 := by
  obtain ⟨z,hz⟩ := QBoundary.exists_dim_eq h 2
  rw [(qutrit_dimK_five_generic_d2 h hk hn).1] at hz
  refine ⟨z,?_,(QBoundary.pencil_finrank h z).symm.trans hz⟩
  intro he
  subst z
  have hzero : EdgeRank.left (opKerQ h) 0 = 0 := by
    ext M i
    simp [EdgeRank.left_apply]
  have hr := QBoundary.pencil_rank_add h 0
  rw [hzero, LinearMap.range_zero, finrank_bot, hk, hz] at hr
  omega

end PU2
