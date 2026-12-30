module

public import PU2.QutritRank4SevenLines

@[expose] public section


/-!
# Sparse relations among seven consecutive product edges

A weighted relation gives a zero matrix product whose inner dimension is
the support size. Four or fewer terms lead to a binary rectangle. Five
terms force one of the two sides to lie on a line, where the projection
bound from the preceding module shortens the relation.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix
open Matrix QBoundary

noncomputable section

variable {ι : Type} [Fintype ι]

/-- Bilinear cancellation on a finite support. -/
lemma product_rank_sum (x y : ι → V) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (he : ∑ i, c i • tensorVecQ (x i) (y i) = 0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range x)) +
    Module.finrank ℂ (Submodule.span ℂ (Set.range y)) ≤ Fintype.card ι := by
  let A : Matrix (Fin 3) ι ℂ := Matrix.of fun a i => c i * x i a
  let B : Matrix ι (Fin 3) ℂ := Matrix.of fun i b => y i b
  have hzero : A * B = 0 := by
    ext a b
    have ht := congrFun he (a,b)
    simpa only [A,B,Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
      tensorVecQ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_assoc] using ht
  have hle : Submodule.span ℂ (Set.range x) ≤ Submodule.span ℂ (Set.range A.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    apply ((Submodule.span ℂ (Set.range A.col)).smul_mem_iff (hc i)).mp
    exact Submodule.subset_span ⟨i,rfl⟩
  have h₁ := (Submodule.finrank_mono hle).trans_eq A.finrank_span_range_col
  have h₂ : Module.finrank ℂ (Submodule.span ℂ (Set.range y)) = B.rank :=
    B.finrank_span_range_row
  exact (Nat.add_le_add h₁ h₂.le).trans (Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero)

def Active (c : ι → ℂ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => c i ≠ 0

lemma active_mem (c : ι → ℂ) (i : ι) : i ∈ Active c ↔ c i ≠ 0 := by
  classical
  simp [Active]

lemma sum_on_active (c : ι → ℂ) (w : ι → Pair) :
    ∑ i : ↥(Active c), c i • w i = ∑ i, c i • w i := by
  classical
  have h₁ := Finset.sum_attach (Active c) (fun i => c i • w i)
  change (∑ i ∈ (Active c).attach, c i.val • w i.val) = _
  rw [h₁]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hnot
  have hc : c i = 0 := Classical.byContradiction fun hn => hnot ((active_mem _ _).mpr hn)
  rw [hc,zero_smul]

lemma small_support_rank (x : ι → V)
    (hli : ∀ i j, i ≠ j → LinearIndependent ℂ ![x i,x j])
    (hcard : 1 < Fintype.card ι) :
    2 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range x)) := by
  have := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  exact rank_of_pair (hli i j hij) (Submodule.subset_span ⟨i,rfl⟩)
    (Submodule.subset_span ⟨j,rfl⟩)

lemma choose_four (hcard : 4 ≤ Fintype.card ι) :
    ∃ f : Fin 4 → ι, Function.Injective f := by
  let e := Fintype.equivFin ι
  let f : Fin 4 → ι := fun i => e.symm (Fin.castLE hcard i)
  refine ⟨f,fun i j h => ?_⟩
  have hv := congrArg Fin.val (e.symm.injective h)
  exact Fin.ext hv

namespace Path

variable {h : TwoQuditOp 3}

def pairAt (p : Path h 8) (i : Fin 7) : Pair := tensorVecQ (p.src i) (p.dst i)

lemma pairAt_ne (p : Path h 8) (i : Fin 7) : p.pairAt i ≠ 0 :=
  tensor_ne_zero (p.nz _) (p.nz _)

lemma sparse_rank (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (e : ι → Fin 7) (he : Function.Injective e)
    (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (hz : ∑ i, c i • p.pairAt (e i) = 0) (hpos : 0 < Fintype.card ι) :
    2 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (p.src ∘ e))) ∧
    2 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (p.dst ∘ e))) ∧
    Module.finrank ℂ (Submodule.span ℂ (Set.range (p.src ∘ e))) +
      Module.finrank ℂ (Submodule.span ℂ (Set.range (p.dst ∘ e))) ≤ Fintype.card ι := by
  classical
  have hcard : 1 < Fintype.card ι := by
    by_contra! hle
    have heq : Fintype.card ι = 1 := by omega
    obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp heq
    rw [Finset.sum_eq_single i] at hz
    · exact (smul_ne_zero (hc i) (p.pairAt_ne _)) hz
    · intro j _ hji
      exact (hji (hi j)).elim
    · simp
  exact ⟨small_support_rank _ (fun _ _ hij => p.src_li hn (he.ne hij)) hcard,
    small_support_rank _ (fun _ _ hij => p.dst_li hn (he.ne hij)) hcard,
    product_rank_sum _ _ c hc hz⟩

lemma four_independent (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (e : ι → Fin 7) (he : Function.Injective e) (hcard : Fintype.card ι ≤ 4) :
    LinearIndependent ℂ (p.pairAt ∘ e) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hz i
  by_contra hne
  let s := Active c
  have hci : i ∈ s := (active_mem _ _).mpr hne
  let f : ↥s → Fin 7 := fun i => e i.val
  have hf : Function.Injective f := he.comp Subtype.val_injective
  have ho : 0 < Fintype.card ↥s := Fintype.card_pos_iff.mpr ⟨⟨i,hci⟩⟩
  have hle : Fintype.card ↥s ≤ 4 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hcard
  have hzero : ∑ j : ↥s, c j • p.pairAt (f j) = 0 :=
    (sum_on_active c (p.pairAt ∘ e)).trans hz
  obtain ⟨hx,hy,hs⟩ := p.sparse_rank hn f hf (fun j => c j)
    (fun j => (active_mem c j).mp j.2) hzero ho
  have eq2 {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hsum : a+b ≤ n) (hle : n ≤ 4) : a = 2 ∧ b = 2 := by omega
  obtain ⟨hP,hQ⟩ := eq2 hx hy hs hle
  let P : Plane := ⟨Submodule.span ℂ (Set.range (p.src ∘ f)), hP⟩
  let Q : Plane := ⟨Submodule.span ℂ (Set.range (p.dst ∘ f)), hQ⟩
  have hh : 2 < s.card := by
    rw [← Fintype.card_coe]
    omega
  obtain ⟨a,b,k,ha,hb,hk',hab,hak,hbk⟩ := Finset.two_lt_card_iff.mp hh
  have hm (r : ↥s) : p.Rect P Q (f r) :=
    ⟨Submodule.subset_span ⟨r,rfl⟩, Submodule.subset_span ⟨r,rfl⟩⟩
  exact p.triple_not_rect hn hk P Q
    (hf.ne (show (⟨a,ha⟩ : ↥s) ≠ ⟨b,hb⟩ from fun q => hab (congrArg Subtype.val q)))
    (hf.ne (show (⟨a,ha⟩ : ↥s) ≠ ⟨k,hk'⟩ from fun q => hak (congrArg Subtype.val q)))
    (hf.ne (fun q => hbk (congrArg Subtype.val q))) (hm _) (hm _) (hm _)

lemma small_kernel_rank {K : Submodule ℂ Pair} {T : Pair →ₗ[ℂ] V}
    (hk : Module.finrank ℂ K = 5)
    (ht : 2 ≤ Module.finrank ℂ (K.map T)) :
    Module.finrank ℂ ↥(K ⊓ LinearMap.ker T) ≤ 3 := by
  have hr := projection_rank K T
  omega

lemma four_not_in_ker (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (T : Pair →ₗ[ℂ] V)
    (ht : 2 ≤ Module.finrank ℂ ((opKerQ h).map T))
    (e : ι → Fin 7) (he : Function.Injective e) (hcard : 4 ≤ Fintype.card ι)
    (hker : ∀ i, T (p.pairAt (e i)) = 0) : False := by
  obtain ⟨f,hf⟩ := choose_four hcard
  have hli := p.four_independent hn hk (e ∘ f) (he.comp hf) (by simp)
  have hs : Submodule.span ℂ (Set.range (p.pairAt ∘ (e ∘ f))) ≤
      opKerQ h ⊓ LinearMap.ker T := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨p.adj _,LinearMap.mem_ker.mpr (hker _)⟩
  have hr := (Submodule.finrank_mono hs).trans (small_kernel_rank hk ht)
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hr
  omega


lemma src_full (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (e : ι → Fin 7) (he : Function.Injective e) (hcard : 4 ≤ Fintype.card ι) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (p.src ∘ e))) = 3 := by
  have h₂ := small_support_rank (p.src ∘ e)
    (fun _ _ hij => p.src_li hn (he.ne hij)) (by omega)
  have h₃ := Submodule.finrank_le (Submodule.span ℂ (Set.range (p.src ∘ e)))
  rw [Module.finrank_fin_fun] at h₃
  by_contra hn₃
  let P : Plane := ⟨Submodule.span ℂ (Set.range (p.src ∘ e)),(show ∀ m : ℕ, 2 ≤ m → m ≤ 3 → m ≠ 3 → m = 2 by omega) _ h₂ h₃ hn₃⟩
  obtain ⟨T,hT,_,ht,_⟩ := p.project_src hn P
  exact p.four_not_in_ker hn hk T ht e he hcard
    (fun i => (hT _ _).mpr (Or.inl (Submodule.subset_span ⟨i,rfl⟩)))

lemma dst_full (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (e : ι → Fin 7) (he : Function.Injective e) (hcard : 4 ≤ Fintype.card ι) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (p.dst ∘ e))) = 3 := by
  have h₂ := small_support_rank (p.dst ∘ e)
    (fun _ _ hij => p.dst_li hn (he.ne hij)) (by omega)
  have h₃ := Submodule.finrank_le (Submodule.span ℂ (Set.range (p.dst ∘ e)))
  rw [Module.finrank_fin_fun] at h₃
  by_contra hn₃
  let P : Plane := ⟨Submodule.span ℂ (Set.range (p.dst ∘ e)),(show ∀ m : ℕ, 2 ≤ m → m ≤ 3 → m ≠ 3 → m = 2 by omega) _ h₂ h₃ hn₃⟩
  obtain ⟨T,hT,_,ht,_⟩ := p.project_dst hn P
  exact p.four_not_in_ker hn hk T ht e he hcard
    (fun i => (hT _ _).mpr (Or.inl (Submodule.subset_span ⟨i,rfl⟩)))

/-- Every nonzero dependence uses six or more positions. -/
theorem active_six (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (c : Fin 7 → ℂ)
    (hc : c ≠ 0) (hz : ∑ i, c i • p.pairAt i = 0) :
    6 ≤ (Active c).card := by
  let s := Active c
  have he : Function.Injective (Subtype.val : ↥s → Fin 7) := Subtype.val_injective
  have hzero : ∑ i : ↥s, c i • p.pairAt i = 0 := (sum_on_active c p.pairAt).trans hz
  have hh : 4 ≤ Fintype.card ↥s := by
    by_contra! hlt
    have hl := p.four_independent hn hk _ he hlt.le
    have hall := Fintype.linearIndependent_iff.mp hl (fun i => c i) hzero
    apply hc
    ext i
    by_contra hi
    have hci : i ∈ s := (active_mem _ _).mpr hi
    exact hi (hall ⟨i,hci⟩)
  have hs := product_rank_sum (p.src ∘ (Subtype.val : ↥s → Fin 7))
    (p.dst ∘ (Subtype.val : ↥s → Fin 7)) (fun i => c i)
    (fun i => (active_mem _ _).mp i.2) hzero
  rw [p.src_full hn hk _ he hh,p.dst_full hn hk _ he hh,Fintype.card_coe] at hs
  exact hs

lemma two_zeros (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (c : Fin 7 → ℂ)
    (hz : ∑ i, c i • p.pairAt i = 0) {i j : Fin 7} (hi : c i = 0) (hj : c j = 0)
    (hij : i ≠ j) : c = 0 := by
  classical
  by_contra hne
  have h₁ := p.active_six hn hk c hne hz
  have hsub : Active c ⊆ Finset.univ \ {i,j} := by
    intro k hk'
    have hv := (active_mem _ _).mp hk'
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl) <;> contradiction⟩
  have h₂ := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at h₂
  simp [hij] at h₂
  omega

/-- The linear map whose kernel supplies the two binary parameters. -/
def combine (p : Path h 8) : (Fin 7 → ℂ) →ₗ[ℂ] Pair where
  toFun c := ∑ i, c i • p.pairAt i
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,smul_smul]

theorem two_relations (p : Path h 8) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    2 ≤ Module.finrank ℂ (LinearMap.ker p.combine) := by
  have hsub : LinearMap.range p.combine ≤ opKerQ h := by
    rintro _ ⟨c,rfl⟩
    change (∑ i, c i • p.pairAt i) ∈ opKerQ h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (p.adj i)
  have hr := LinearMap.finrank_range_add_finrank_ker p.combine
  have hle := (Submodule.finrank_mono hsub).trans hk.le
  rw [Module.finrank_fin_fun] at hr
  omega


def coords (p : Path h 8) : LinearMap.ker p.combine →ₗ[ℂ] (ℂ × ℂ) where
  toFun c := (c.val 0,c.val 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coords_surj (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) : Function.Surjective p.coords := by
  have hi : Function.Injective p.coords := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    apply Subtype.ext
    exact p.two_zeros hn hk c.val c.property
      (congrArg Prod.fst hc) (congrArg Prod.snd hc) (by decide : (0 : Fin 7) ≠ 1)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have h₁ := Submodule.finrank_le (LinearMap.range p.coords)
  have h₂ := p.two_relations hk
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_prod, Module.finrank_self] at h₁ ⊢
  omega

/-- A full-support relation and a second relation with distinct ratios. -/
theorem parameters (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) :
    ∃ w t : Fin 7 → ℂ, (∀ i, w i ≠ 0) ∧ Function.Injective t ∧
      (∑ i, w i • p.pairAt i) = 0 ∧ (∑ i, (t i * w i) • p.pairAt i) = 0 := by
  obtain ⟨c,hc⟩ := p.coords_surj hn hk (1,0)
  obtain ⟨d,hd⟩ := p.coords_surj hn hk (0,1)
  have hc₀ : c.val 0 = 1 := congrArg Prod.fst hc
  have hc₁ : c.val 1 = 0 := congrArg Prod.snd hc
  have hd₀ : d.val 0 = 0 := congrArg Prod.fst hd
  have hd₁ : d.val 1 = 1 := congrArg Prod.snd hd
  have hcd (i : Fin 7) (hi : d.val i = 0) : c.val i ≠ 0 := by
    intro hz
    by_cases h₀ : i = 0
    · rw [h₀,hc₀] at hz
      exact one_ne_zero hz
    have he := p.two_zeros hn hk d.val d.property hi hd₀ h₀
    exact one_ne_zero (hd₁.symm.trans (congrFun he _))
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => -c.val i / d.val i)).exists_notMem
  let w : LinearMap.ker p.combine := c + a • d
  have hw (i : Fin 7) : w.val i ≠ 0 := by
    change c.val i + a * d.val i ≠ 0
    by_cases hi : d.val i = 0
    · simpa [hi] using hcd i hi
    intro he
    exact ha ⟨i,(div_eq_iff hi).mpr (by linear_combination -he)⟩
  let t := fun i => d.val i / w.val i
  have ht (i : Fin 7) : t i * w.val i = d.val i := div_mul_cancel₀ _ (hw i)
  refine ⟨w.val,t,hw,?_,w.property,?_⟩
  · intro i j hij
    by_contra h
    let u := d - t i • w
    have hu : u.val = 0 := by
      apply p.two_zeros hn hk u.val u.property (i := i) (j := j) _ _ h
      · exact sub_eq_zero.mpr (ht i).symm
      · exact sub_eq_zero.mpr (by rw [hij]; exact (ht j).symm)
    have h₀ : d.val 0 - t i * (c.val 0 + a * d.val 0) = 0 := congrFun hu 0
    have h₁ : d.val 1 - t i * (c.val 1 + a * d.val 1) = 0 := congrFun hu 1
    simp [hd₀,hc₀] at h₀
    simp [hd₁,h₀] at h₁
  · simp_rw [ht]
    exact d.property

end Path
end
end QBranch
end PU2
