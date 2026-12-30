module

public import PU2.QutritRank4Theory

@[expose] public section


/-!
# End supports of a long ground tensor

The support at a bond is defined as a span of actual two-site slices of
one fixed tensor. Inclusion between the two end contraction spans shifts
each bond support into its neighbour. The endpoint bound uses the dual
of the complementary ground space, so it counts entangled continuations.
-/

namespace PU2
namespace QEnd

open scoped BigOperators Matrix
noncomputable section

variable {d n : ℕ}

def front (ψ : QState d (Fin (n+1))) (a : Fin d) : QState d (Fin n) :=
  fun s => ψ (Fin.cons a s)

def back (ψ : QState d (Fin (n+1))) (b : Fin d) : QState d (Fin n) :=
  fun s => ψ (Fin.snoc s b)

def F (ψ : QState d (Fin (n+1))) : Submodule ℂ (QState d (Fin n)) :=
  Submodule.span ℂ (Set.range (front ψ))

def B (ψ : QState d (Fin (n+1))) : Submodule ℂ (QState d (Fin n)) :=
  Submodule.span ℂ (Set.range (back ψ))

lemma F_le {h : TwoQuditOp d} {ψ : QState d (Fin (n+1))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+1)) : F ψ ≤ GroundSpace1DOpenQ h n := by
  rw [F,Submodule.span_le]
  rintro _ ⟨a,rfl⟩
  exact cons_mem_groundSpace1DOpenQ hψ a

lemma B_le {h : TwoQuditOp d} {ψ : QState d (Fin (n+1))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+1)) : B ψ ≤ GroundSpace1DOpenQ h n := by
  rw [B,Submodule.span_le]
  rintro _ ⟨b,rfl⟩
  exact snoc_mem_groundSpace1DOpenQ hψ b

def atPair (j : ℕ) (s : Fin n → Fin d) :
    QState d (Fin n) →ₗ[ℂ] TwoQudit d where
  toFun ψ p := ψ fun k => if k.val = j then p.1 else if k.val = j+1 then p.2 else s k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def support (ψ : QState d (Fin n)) (j : ℕ) : Submodule ℂ (TwoQudit d) :=
  Submodule.span ℂ (Set.range fun s => atPair j s ψ)

lemma atPair_eq (ψ : QState d (Fin n)) (j : ℕ) (hj : j+1 < n) (s : Fin n → Fin d) :
    atPair j s ψ = sliceQ ψ ⟨j,by omega⟩ ⟨j+1,hj⟩ s := by
  funext p
  simp only [atPair, LinearMap.coe_mk, AddHom.coe_mk, sliceQ]
  apply congrArg ψ
  funext k
  simp only [setTwoQ, Fin.ext_iff]

lemma support_le_ker {h : TwoQuditOp d} {ψ : QState d (Fin n)}
    (hψ : ψ ∈ GroundSpace1DOpenQ h n) {j : ℕ} (hj : j+1 < n) :
    support ψ j ≤ opKerQ h := by
  rw [support, Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  change atPair j s ψ ∈ opKerQ h
  rw [atPair_eq ψ j hj]
  exact (applyTwoSiteQ_eq_zero_iff h
    (by intro he; have := congrArg Fin.val he; simp at this :
      (⟨j,by omega⟩ : Fin n) ≠ ⟨j+1,hj⟩) ψ).mp (hψ ⟨j,by omega⟩ hj) s

lemma gs_of_support {h : TwoQuditOp d} {ψ : QState d (Fin n)}
    (hsub : ∀ j : ℕ, j+1 < n → support ψ j ≤ opKerQ h) :
    ψ ∈ GroundSpace1DOpenQ h n := by
  intro i hi
  have hne : i ≠ (⟨i.val+1,hi⟩ : Fin n) := by
    intro he
    have := congrArg Fin.val he
    simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro s
  have hs : atPair i.val s ψ ∈ support ψ i.val :=
    Submodule.subset_span ⟨s,rfl⟩
  rw [atPair_eq ψ i.val hi] at hs
  exact hsub i.val hi hs

lemma atPair_front (ψ : QState d (Fin (n+1))) (j : ℕ)
    (a : Fin d) (s : Fin n → Fin d) :
    atPair j s (front ψ a) = atPair (j+1) (Fin.cons a s) ψ := by
  funext p
  simp only [atPair, LinearMap.coe_mk, AddHom.coe_mk, front]
  apply congrArg ψ
  funext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro i
    simp [Fin.val_succ]

lemma atPair_back (ψ : QState d (Fin (n+1))) (j : ℕ) (hj : j+1 < n)
    (b : Fin d) (s : Fin n → Fin d) :
    atPair j s (back ψ b) = atPair j (Fin.snoc s b) ψ := by
  funext p
  simp only [atPair, LinearMap.coe_mk, AddHom.coe_mk, back]
  apply congrArg ψ
  funext k
  refine Fin.lastCases ?_ ?_ k
  · simp [show n ≠ j by omega,show n ≠ j+1 by omega]
  · intro i
    simp

lemma right_to_left {ψ : QState d (Fin (n+1))} (hsub : F ψ ≤ B ψ)
    {j : ℕ} (hj : j+1 < n) : support ψ (j+1) ≤ support ψ j := by
  rw [support, Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  let t := Fin.tail s
  have hh : B ψ ≤ Submodule.comap (atPair j t) (support ψ j) := by
    rw [B,Submodule.span_le]
    rintro _ ⟨b,rfl⟩
    change atPair j t (back ψ b) ∈ support ψ j
    rw [atPair_back ψ j hj]
    exact Submodule.subset_span ⟨_,rfl⟩
  have ha : front ψ (s 0) ∈ F ψ := Submodule.subset_span ⟨s 0,rfl⟩
  have he : atPair j t (front ψ (s 0)) ∈ support ψ j := hh (hsub ha)
  rw [atPair_front] at he
  unfold t at he
  rwa [Fin.cons_self_tail] at he

lemma left_to_right {ψ : QState d (Fin (n+1))} (hsub : B ψ ≤ F ψ)
    {j : ℕ} (hj : j+1 < n) : support ψ j ≤ support ψ (j+1) := by
  rw [support, Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  let t := Fin.init s
  have hh : F ψ ≤ Submodule.comap (atPair j t) (support ψ (j+1)) := by
    rw [F,Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    change atPair j t (front ψ a) ∈ support ψ (j+1)
    rw [atPair_front]
    exact Submodule.subset_span ⟨_,rfl⟩
  have ha : back ψ (s (Fin.last n)) ∈ B ψ := Submodule.subset_span ⟨_,rfl⟩
  have he : atPair j t (back ψ (s (Fin.last n))) ∈ support ψ (j+1) := hh (hsub ha)
  rw [atPair_back ψ j hj] at he
  unfold t at he
  rwa [Fin.snoc_init_self] at he

lemma nested_first {ψ : QState d (Fin (n+2))} (hsub : F ψ ≤ B ψ)
    (j : ℕ) (hj : j ≤ n) : support ψ j ≤ support ψ 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact (right_to_left hsub (j := j) (by omega)).trans (ih (by omega))

lemma nested_last {ψ : QState d (Fin (n+2))} (hsub : B ψ ≤ F ψ)
    (j : ℕ) (hj : j ≤ n) : support ψ j ≤ support ψ n := by
  have aux (l : ℕ) (hl : l ≤ n) : support ψ (n-l) ≤ support ψ n := by
    induction l with
    | zero => exact le_rfl
    | succ l ih =>
      have hs := left_to_right hsub (j := n-(l+1)) (by omega)
      rw [show n-(l+1)+1 = n-l by omega] at hs
      exact hs.trans (ih (by omega))
  simpa [Nat.sub_sub_self hj] using aux (n-j) (by omega)

def evalAt (h : TwoQuditOp d) (s : Fin n → Fin d) :
    Module.Dual ℂ (GroundSpace1DOpenQ h n) where
  toFun Φ := Φ.val s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Both endpoint bounds follow by evaluation from the dual of a
complementary n-site ground space. -/
lemma first_rank {h : TwoQuditOp d} {ψ : QState d (Fin (n+2))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+2)) :
    Module.finrank ℂ (support ψ 0) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
  let A : Fin d × Fin d → GroundSpace1DOpenQ h n := fun p =>
    ⟨front (front ψ p.1) p.2,cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hψ _) _⟩
  let T : Module.Dual ℂ (GroundSpace1DOpenQ h n) →ₗ[ℂ] TwoQudit d :=
    { toFun := fun f p => f (A p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsub : support ψ 0 ≤ LinearMap.range T := by
    rw [support,Submodule.span_le]
    rintro _ ⟨s,rfl⟩
    refine ⟨evalAt h (Fin.tail (Fin.tail s)),?_⟩
    funext p
    change ψ (Fin.cons p.1 (Fin.cons p.2 (Fin.tail (Fin.tail s)))) =
      ψ (fun k => if k.val = 0 then p.1 else if k.val = 1 then p.2 else s k)
    apply congrArg ψ
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro k
        simp [Fin.tail]
  exact (Submodule.finrank_mono hsub).trans
    ((LinearMap.finrank_range_le T).trans_eq Subspace.dual_finrank_eq)

lemma last_rank {h : TwoQuditOp d} {ψ : QState d (Fin (n+2))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+2)) :
    Module.finrank ℂ (support ψ n) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
  let A : Fin d × Fin d → GroundSpace1DOpenQ h n := fun p =>
    ⟨back (back ψ p.2) p.1,snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ hψ _) _⟩
  let T : Module.Dual ℂ (GroundSpace1DOpenQ h n) →ₗ[ℂ] TwoQudit d :=
    { toFun := fun f p => f (A p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsub : support ψ n ≤ LinearMap.range T := by
    rw [support,Submodule.span_le]
    rintro _ ⟨s,rfl⟩
    refine ⟨evalAt h (Fin.init (Fin.init s)),?_⟩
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
  exact (Submodule.finrank_mono hsub).trans
    ((LinearMap.finrank_range_le T).trans_eq Subspace.dual_finrank_eq)


/-- A nested tensor lives in a single smaller kernel on every bond.
The input kernel need not be positive or self-adjoint. -/
theorem nested_kernel {h : TwoQuditOp d} {ψ : QState d (Fin (n+2))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+2)) (hn : ψ ≠ 0)
    (hs : F ψ ≤ B ψ ∨ B ψ ≤ F ψ) :
    ∃ g : TwoQuditOp d, opKerQ g ≤ opKerQ h ∧
      Module.finrank ℂ (opKerQ g) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h n) ∧
      IsFF1DOpenQ g (n+2) := by
  have he : ∃ i : ℕ, i ≤ n ∧
      Module.finrank ℂ (support ψ i) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h n) ∧
      ∀ j, j ≤ n → support ψ j ≤ support ψ i := by
    rcases hs with hl | hr
    · exact ⟨0,Nat.zero_le n,first_rank hψ,nested_first hl⟩
    · exact ⟨n,le_rfl,last_rank hψ,nested_last hr⟩
  obtain ⟨i,hi,hf,hall⟩ := he
  let g := opOfSubspace (support ψ i)
  have hk : opKerQ g = support ψ i := opKerQ_opOfSubspace _
  refine ⟨g, hk.symm ▸ support_le_ker hψ (j := i) (by omega), ?_, ψ, hn, ?_⟩
  · rwa [hk]
  · exact gs_of_support (fun j hj => by rw [hk]; exact hall j (by omega))

lemma ff_of_nested {h : TwoQuditOp 3} {ψ : QState 3 (Fin (n+2))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+2)) (hn : ψ ≠ 0)
    (hs : F ψ ≤ B ψ ∨ B ψ ≤ F ψ) (hn4 : 4 ≤ n)
    (hsmall : Module.finrank ℂ (GroundSpace1DOpenQ h n) ≤ 4) :
    ∀ L, IsFF1DOpenQ h L := by
  obtain ⟨g,hg,hk,hf⟩ := nested_kernel hψ hn hs
  have h4 := (Submodule.finrank_mono (subKernelPQ_le_opKerQ g 0 0)).trans
    (hk.trans hsmall)
  have hall := subKernelPQ_dim_le_four_ff g 0 0 h4 (isFF1DOpenQ_mono (by omega) hf)
  exact fun L => isFF1DOpenQ_of_opKerQ_le hg (hall L)

/-- If the preceding space has dimension at most two, the alternative
to the small kernel is a split at both ends. -/
theorem split_of_no_nesting {h : TwoQuditOp d} {ψ : QState d (Fin (n+1))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+1))
    (h₂ : Module.finrank ℂ (GroundSpace1DOpenQ h n) ≤ 2)
    (hn : ¬ (F ψ ≤ B ψ ∨ B ψ ≤ F ψ)) :
    Module.finrank ℂ (F ψ) ≤ 1 ∧ Module.finrank ℂ (B ψ) ≤ 1 := by
  have hF : F ψ < GroundSpace1DOpenQ h n :=
    lt_of_le_of_ne (F_le hψ) (fun eq => hn (Or.inr (eq.symm ▸ B_le hψ)))
  have hB : B ψ < GroundSpace1DOpenQ h n :=
    lt_of_le_of_ne (B_le hψ) (fun eq => hn (Or.inl (eq.symm ▸ F_le hψ)))
  have h₁ := Submodule.finrank_lt_finrank_of_lt hF
  have h₃ := Submodule.finrank_lt_finrank_of_lt hB
  omega

theorem split_ends {h : TwoQuditOp 3} {ψ : QState 3 (Fin (n+2))}
    (hn4 : 4 ≤ n) (hψ : ψ ∈ GroundSpace1DOpenQ h (n+2)) (hne : ψ ≠ 0)
    (hsmall : Module.finrank ℂ (GroundSpace1DOpenQ h n) ≤ 4)
    (h₂ : Module.finrank ℂ (GroundSpace1DOpenQ h (n+1)) ≤ 2)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (F ψ) ≤ 1 ∧ Module.finrank ℂ (B ψ) ≤ 1 :=
  split_of_no_nesting hψ h₂ (fun hs => hn (ff_of_nested hψ hne hs hn4 hsmall))


lemma back_ne_bot {ψ : QState d (Fin (n+1))} (hne : ψ ≠ 0) :
    B ψ ≠ ⊥ := by
  intro hb
  apply hne
  funext s
  have hm : back ψ (s (Fin.last n)) ∈ B ψ := Submodule.subset_span ⟨_,rfl⟩
  rw [hb,Submodule.mem_bot] at hm
  have he := congrFun hm (Fin.init s)
  simpa only [back, Fin.snoc_init_self, Pi.zero_apply] using he

/-- The rank-one end condition exhibits a single final vector, and
retains membership in the original ground space for the prefix. -/
theorem final_factor {h : TwoQuditOp d} {ψ : QState d (Fin (n+1))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+1)) (hne : ψ ≠ 0)
    (hd : Module.finrank ℂ (B ψ) ≤ 1) :
    ∃ Φ ∈ GroundSpace1DOpenQ h n, Φ ≠ 0 ∧ ∃ v : Qudit d, v ≠ 0 ∧
      ∀ (s : Fin n → Fin d) (c : Fin d), ψ (Fin.snoc s c) = Φ s * v c := by
  obtain ⟨Φ,hΦ,hΦn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (back_ne_bot hne)
  have hl : Submodule.span ℂ {Φ} ≤ B ψ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hΦ)
  have hb := Submodule.eq_of_le_of_finrank_eq hl
    (le_antisymm (Submodule.finrank_mono hl) (by rwa [finrank_span_singleton hΦn]))
  have hmem (c : Fin d) : back ψ c ∈ Submodule.span ℂ {Φ} := by
    rw [hb]
    exact Submodule.subset_span ⟨c,rfl⟩
  choose v hv using fun c => Submodule.mem_span_singleton.mp (hmem c)
  have he (s : Fin n → Fin d) (c : Fin d) : ψ (Fin.snoc s c) = Φ s * v c := by
    rw [mul_comm]
    exact (congrFun (hv c) s).symm
  refine ⟨Φ,B_le hψ hΦ,hΦn,v,?_,he⟩
  · intro h0
    apply hne
    funext s
    have hh := he (Fin.init s) (s (Fin.last n))
    simpa only [Fin.snoc_init_self, h0, Pi.zero_apply, mul_zero] using hh

end
end QEnd
end PU2
