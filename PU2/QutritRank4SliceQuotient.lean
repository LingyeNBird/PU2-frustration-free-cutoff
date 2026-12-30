module

public import PU2.QutritRank4SevenEdges

@[expose] public section


/-!
# Exact last-slice lifting after boundary vanishing

All statements below apply without a positivity assumption.

We work directly on Gₙ modulo the image of contraction from Gₙ₊₁. This
quotient is dual to the kernel of multiplication on the word quotient.
When the preceding first contraction is injective, the last slices
detect the quotient faithfully. The lifting argument separately checks
the last bond. All other bonds are preserved by construction.
-/

namespace PU2
namespace QBoundary
open QEnd
open scoped BigOperators Matrix

noncomputable section

variable {d n : ℕ} {h : TwoQuditOp d}

/-- Last pair as a function of its two entries. -/
def lastPair (ψ : QState d (Fin (n+2))) (t : Fin n → Fin d) : TwoQudit d :=
  fun p => ψ (Fin.snoc (Fin.snoc t p.1) p.2)

lemma lastPair_eq (ψ : QState d (Fin (n+2))) (s : Fin (n+2) → Fin d) :
    lastPair ψ (Fin.init (Fin.init s)) = atPair n s ψ := by
  funext p
  change ψ (Fin.snoc (Fin.snoc (Fin.init (Fin.init s)) p.1) p.2) =
      ψ (fun k => if k.val = n then p.1 else if k.val = n+1 then p.2 else s k)
  apply congrArg ψ
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro k
      simp [Fin.init, k.isLt.ne, show k.val ≠ n+1 by omega]

lemma lastPair_mem {ψ : QState d (Fin (n+2))} (hψ : ψ ∈ GroundSpace1DOpenQ h (n+2))
    (t : Fin n → Fin d) : lastPair ψ t ∈ opKerQ h := by
  apply LinearMap.mem_ker.mpr
  funext p
  let s : Fin (n+2) → Fin d := Fin.snoc (Fin.snoc t p.1) p.2
  have hm : atPair n s ψ ∈ opKerQ h :=
    support_le_ker hψ (j := n) (by omega) (Submodule.subset_span ⟨s,rfl⟩)
  rw [← lastPair_eq] at hm
  simp only [s,Fin.init_snoc] at hm
  exact congrFun (LinearMap.mem_ker.mp hm) p

lemma ground_of_lastPair {ψ : QState d (Fin (n+2))}
    (hback : ∀ b, back ψ b ∈ GroundSpace1DOpenQ h (n+1))
    (hlast : ∀ t, lastPair ψ t ∈ opKerQ h) :
    ψ ∈ GroundSpace1DOpenQ h (n+2) := by
  apply gs_of_support
  intro j hj
  rw [support, Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  change atPair j s ψ ∈ opKerQ h
  by_cases hn : j = n
  · subst j
    rw [← lastPair_eq]
    exact hlast _
  · have hlt : j+1 < n+1 := by omega
    have hm : atPair j (Fin.init s) (back ψ (s (Fin.last (n+1)))) ∈ opKerQ h :=
      support_le_ker (hback _) hlt (Submodule.subset_span ⟨_,rfl⟩)
    rwa [atPair_back _ _ hlt,Fin.snoc_init_self] at hm

/-- The two last slices combined with a row of the local constraint. -/
lemma last_row (Φ : GroundSpace1DOpenQ h (n+2)) (j : Fin d × Fin d) :
    ∑ p : Fin d × Fin d, h j p • dropLast h n p.1 (dropLast h (n+1) p.2 Φ) = 0 := by
  apply Subtype.ext
  funext t
  have he := congrFun (LinearMap.mem_ker.mp (lastPair_mem Φ.property t)) j
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul]
  exact he

def assemble (f : Fin d → GroundSpace1DOpenQ h (n+1)) : QState d (Fin (n+2)) :=
  fun t => (f (t (Fin.last (n+1)))).val (Fin.init t)

lemma assemble_back (f : Fin d → GroundSpace1DOpenQ h (n+1)) (b : Fin d) :
    back (assemble f) b = (f b).val := by
  funext t
  simp [back,assemble]

lemma assemble_gs (f : Fin d → GroundSpace1DOpenQ h (n+1))
    (hf : ∀ j, ∑ p : Fin d × Fin d, h j p • dropLast h n p.1 (f p.2) = 0) :
    assemble f ∈ GroundSpace1DOpenQ h (n+2) := by
  apply ground_of_lastPair
  · intro b
    rw [assemble_back]
    exact (f b).property
  · intro t
    apply LinearMap.mem_ker.mpr
    funext j
    have he := congrFun (congrArg Subtype.val (hf j)) t
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul] at he
    change (∑ p, h j p * assemble f (Fin.snoc (Fin.snoc t p.1) p.2)) = 0
    simp only [assemble,Fin.snoc_last,Fin.init_snoc]
    exact he

lemma assemble_drop (f : Fin d → GroundSpace1DOpenQ h (n+1))
    (hf : assemble f ∈ GroundSpace1DOpenQ h (n+2)) (b : Fin d) :
    dropLast h (n+1) b ⟨assemble f,hf⟩ = f b :=
  Subtype.ext (assemble_back f b)

lemma eq_of_drop_eq {Φ Ψ : GroundSpace1DOpenQ h (n+1)}
    (he : ∀ a, dropLast h n a Φ = dropLast h n a Ψ) : Φ = Ψ := by
  apply Subtype.ext
  funext t
  have hh := congrFun (congrArg Subtype.val (he (t (Fin.last n)))) (Fin.init t)
  change Φ.val (Fin.snoc (Fin.init t) (t (Fin.last n))) =
    Ψ.val (Fin.snoc (Fin.init t) (t (Fin.last n))) at hh
  rwa [Fin.snoc_init_self] at hh

/-- All shorter lifts exist separately. Vanishing of D at length n+1
forces their residual in the last bond to vanish exactly. -/
lemma lift_last {z : Qudit d} (hz : D h (n+1) z = ⊥)
    (Φ : GroundSpace1DOpenQ h (n+2))
    (hΦ : ∀ b, dropLast h (n+1) b Φ ∈ LinearMap.range (cut h (n+1) z)) :
    Φ ∈ LinearMap.range (cut h (n+2) z) := by
  have hin : Function.Injective (cut h n z) := LinearMap.ker_eq_bot.mp hz
  have hex (b : Fin d) : ∃ u, cut h (n+1) z u = dropLast h (n+1) b Φ := hΦ b
  choose f hf using hex
  have hm : assemble f ∈ GroundSpace1DOpenQ h (n+3) := by
    apply assemble_gs
    intro j
    apply hin
    simp only [map_sum,map_smul,cut_dropLast,hf,map_zero]
    exact last_row Φ j
  refine ⟨⟨assemble f,hm⟩,eq_of_drop_eq ?_⟩
  intro b
  rw [← cut_dropLast,assemble_drop, hf]

/-- Duals of the degree-n kernels of left multiplication. -/
abbrev W (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :=
  (GroundSpace1DOpenQ h n) ⧸ LinearMap.range (cut h n z)

def project (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    GroundSpace1DOpenQ h n →ₗ[ℂ] W h n z :=
  (LinearMap.range (cut h n z)).mkQ

lemma project_surj (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    Function.Surjective (project h n z) :=
  Submodule.mkQ_surjective _

lemma project_zero (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (Φ : GroundSpace1DOpenQ h n) :
    project h n z Φ = 0 ↔ Φ ∈ LinearMap.range (cut h n z) :=
  Submodule.Quotient.mk_eq_zero _

lemma W_rank (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    Module.finrank ℂ (W h n z) + Module.finrank ℂ (LinearMap.range (cut h n z)) =
      Module.finrank ℂ (GroundSpace1DOpenQ h n) :=
  Submodule.finrank_quotient_add_finrank _

lemma W_difference {z : Qudit d} (hz : D h (n+1) z = ⊥) :
    Module.finrank ℂ (W h n z) + Module.finrank ℂ (GroundSpace1DOpenQ h (n+1)) =
      Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
  have hr := cut_rank_nullity h n z
  rw [hz,finrank_bot,add_zero] at hr
  exact hr ▸ W_rank h n z

def step (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) (a : Fin d) :
    W h (n+1) z →ₗ[ℂ] W h n z :=
  (LinearMap.range (cut h (n+1) z)).liftQ
    ((project h n z).comp (dropLast h n a)) (by
      rintro _ ⟨Φ,rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply,project_zero]
      exact ⟨_,cut_dropLast _ _ _ _ Φ⟩)

lemma step_project (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) (a : Fin d)
    (Φ : GroundSpace1DOpenQ h (n+1)) :
    step h n z a (project h (n+1) z Φ) = project h n z (dropLast h n a Φ) :=
  rfl

lemma steps_detect_succ {z : Qudit d} (hz : D h (n+1) z = ⊥)
    (u : W h (n+2) z) (hu : ∀ a, step h (n+1) z a u = 0) : u = 0 := by
  obtain ⟨Φ,rfl⟩ := project_surj _ _ _ u
  apply (project_zero _ _ _ _).mpr
  apply lift_last hz
  intro a
  exact (project_zero _ _ _ _).mp (hu a)

/-- Primal recurrence dual to generation by right multiplication. -/
theorem steps_detect {z : Qudit d} (hn : 1 ≤ n) (hz : D h n z = ⊥)
    (u : W h (n+1) z) (hu : ∀ a, step h n z a u = 0) : u = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  exact steps_detect_succ hz u hu

theorem step_relation (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (u : W h (n+2) z) (j : Fin d × Fin d) :
    ∑ p : Fin d × Fin d, h j p • step h n z p.1 (step h (n+1) z p.2 u) = 0 := by
  obtain ⟨Φ,rfl⟩ := project_surj _ _ _ u
  have he := congrArg (project h n z) (last_row Φ j)
  simp only [step_project]
  simpa only [map_sum,map_smul,map_zero] using he

/-- A two-letter contraction of the quotient sequence, tested by
any functional on the shorter quotient, is a permitted pair. -/
theorem step_pair (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) (u : W h (n+2) z)
    (f : Module.Dual ℂ (W h n z)) :
    (fun p : Fin d × Fin d => f (step h n z p.1 (step h (n+1) z p.2 u))) ∈ opKerQ h := by
  apply LinearMap.mem_ker.mpr
  funext j
  have he := congrArg f (step_relation h n z u j)
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at he
  exact he

/-- A line at the lower level exposes the entire next quotient in one
copy of the single-site space. -/
def expose (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (f : Module.Dual ℂ (W h n z)) : W h (n+1) z →ₗ[ℂ] Qudit d where
  toFun u a := f (step h n z a u)
  map_add' _ _ := by ext a; simp
  map_smul' _ _ := by ext a; simp

lemma expose_inj {z : Qudit d} (hn : 1 ≤ n) (hz : D h n z = ⊥)
    {f : Module.Dual ℂ (W h n z)} (hf : Function.Injective f) :
    Function.Injective (expose h n z f) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply steps_detect hn hz
  intro a
  apply hf
  rw [map_zero]
  exact congrFun hu a

lemma exists_coordinate (U : Type) [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (hu : Module.finrank ℂ U = 1) : Nonempty (U ≃ₗ[ℂ] ℂ) :=
  ⟨LinearEquiv.ofFinrankEq U ℂ (hu.trans (Module.finrank_self ℂ).symm)⟩

lemma expose_rank {z : Qudit d} (hn : 1 ≤ n) (hz : D h n z = ⊥)
    (f : W h n z ≃ₗ[ℂ] ℂ) :
    Module.finrank ℂ (LinearMap.range (expose h n z f.toLinearMap)) =
      Module.finrank ℂ (W h (n+1) z) :=
  LinearMap.finrank_range_of_inj (expose_inj hn hz f.injective)

lemma expose_product {z : Qudit d}
    (f : W h n z ≃ₗ[ℂ] ℂ) (g : W h (n+1) z ≃ₗ[ℂ] ℂ) (u : W h (n+2) z) :
    tensorVecQ (expose h n z f.toLinearMap (g.symm 1))
      (expose h (n+1) z g.toLinearMap u) ∈ opKerQ h := by
  have he : tensorVecQ (expose h n z f.toLinearMap (g.symm 1))
      (expose h (n+1) z g.toLinearMap u) =
      (fun p : Fin d × Fin d => f (step h n z p.1 (step h (n+1) z p.2 u))) := by
    funext p
    have hv (v : W h (n+1) z) : g v • g.symm 1 = v := by
      apply g.injective
      rw [map_smul,g.apply_symm_apply,smul_eq_mul,mul_one]
    change f (step h n z p.1 (g.symm 1)) * g (step h (n+1) z p.2 u) = _
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul,hv]
  rw [he]
  exact step_pair _ _ _ _ f.toLinearMap

lemma expose_ne {z : Qudit d} (hn : 1 ≤ n) (hz : D h n z = ⊥)
    (f : W h n z ≃ₗ[ℂ] ℂ) (g : W h (n+1) z ≃ₗ[ℂ] ℂ) :
    expose h n z f.toLinearMap (g.symm 1) ≠ 0 := by
  intro he
  have hi := expose_inj hn hz (f := f.toLinearMap) f.injective
  have h₁ := (injective_iff_map_eq_zero _).mp hi _ he
  exact one_ne_zero (g.symm.map_eq_zero_iff.mp h₁)

/-- The multiplicity jump 1,1,2 produces a genuine plane of successors. -/
theorem jump_plane {z : Qudit 3} {k : TwoQuditOp 3} (hn : 2 ≤ n)
    (hz : D k n z = ⊥) (h₀ : Module.finrank ℂ (W k n z) = 1)
    (h₁ : Module.finrank ℂ (W k (n+1) z) = 1)
    (h₂ : Module.finrank ℂ (W k (n+2) z) = 2) :
    ∃ a : Qudit 3, a ≠ 0 ∧ 2 ≤ Module.finrank ℂ (QBranch.succ k a) := by
  obtain ⟨f⟩ := exists_coordinate _ h₀
  obtain ⟨g⟩ := exists_coordinate _ h₁
  refine ⟨_,expose_ne (by omega) hz f g,?_⟩
  rw [← h₂,← expose_rank (by omega : 1 ≤ n+1) (D_vanish_step k hn hz) g]
  apply Submodule.finrank_mono
  rintro _ ⟨u,rfl⟩
  exact expose_product f g u

/-- One more line on the left also produces an incoming edge. -/
theorem jump_edge {z : Qudit 3} {k : TwoQuditOp 3} (hn : 2 ≤ n)
    (hz : D k n z = ⊥) (h₀ : Module.finrank ℂ (W k n z) = 1)
    (h₁ : Module.finrank ℂ (W k (n+1) z) = 1)
    (h₂ : Module.finrank ℂ (W k (n+2) z) = 1)
    (h₃ : Module.finrank ℂ (W k (n+3) z) = 2) :
    ∃ x a : Qudit 3, x ≠ 0 ∧ a ≠ 0 ∧ tensorVecQ x a ∈ opKerQ k ∧
      2 ≤ Module.finrank ℂ (QBranch.succ k a) := by
  obtain ⟨f⟩ := exists_coordinate _ h₀
  obtain ⟨g⟩ := exists_coordinate _ h₁
  obtain ⟨l⟩ := exists_coordinate _ h₂
  have hz₁ := D_vanish_step k hn hz
  refine ⟨_,_,expose_ne (by omega) hz f g,expose_ne (by omega) hz₁ g l,
    expose_product f g (l.symm 1),?_⟩
  rw [← h₃,← expose_rank (by omega : 1 ≤ n+2) (D_vanish_step k (by omega) hz₁) l]
  apply Submodule.finrank_mono
  rintro _ ⟨u,rfl⟩
  exact expose_product g l u

end
end QBoundary
end PU2
