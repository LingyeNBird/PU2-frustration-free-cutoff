module

public import PU2.QutritRank5PeriodicFactor
public import PU2.QutritRank5Branch4

@[expose] public section


/-!
# End contractions on pairs and triples

All dualities here are complex bilinear. The pair and triple spaces are
literally the canonical ground spaces in the PU2 library.
-/
namespace PU2.PeriodicFive

noncomputable section

abbrev Op := TwoQuditOp 3
abbrev Mat := TwoQudit 3
abbrev PairSpace (h : Op) := ↥(opKerQ h)
abbrev TripleSpace (h : Op) := ↥(GroundSpace1DOpenQ h 3)
abbrev Trip := QState 3 (Fin 3)

def unit3 (i : I3) : V3 := Pi.single i 1

def dot (x : V3) : V3 →ₗ[ℂ] ℂ where
  toFun y := ∑ i, x i * y i
  map_add' := by intro y z; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma dot_apply (x y : V3) : dot x y = ∑ i, x i * y i := rfl

@[simp] lemma dot_unit3 (x : V3) (i : I3) : dot x (unit3 i) = x i := by
  simp [dot_apply,unit3,Pi.single_apply]

@[simp] lemma unit3_dot (x : V3) (i : I3) : dot (unit3 i) x = x i := by
  simp [dot_apply,unit3,Pi.single_apply]

lemma dot_swap (x y : V3) : dot x y = dot y x := by
  simp only [dot_apply,mul_comm]

lemma dot_kernel {x : V3} (hx : x ≠ 0) : Module.finrank ℂ (LinearMap.ker (dot x)) = 2 := by
  have hsurj : Function.Surjective (dot x) := by
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    intro a
    refine ⟨(a / x i) • unit3 i, ?_⟩
    rw [map_smul, dot_unit3, smul_eq_mul, div_mul_cancel₀ _ hi]
  have hn := (dot x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top] at hn
  simp only [Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at hn
  omega

/-- Contract the first index of a pair. -/
def firstPair (z : V3) : Mat →ₗ[ℂ] V3 where
  toFun M j := ∑ i, z i * M (i,j)
  map_add' := by intro A B; ext j; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c M
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def lastPair (z : V3) : Mat →ₗ[ℂ] V3 where
  toFun M i := ∑ j, z j * M (i,j)
  map_add' := by intro A B; ext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c M
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def pairForm (M : Mat) : Form V3 where
  toFun x := { toFun y := dot y (firstPair x M)
               map_add' := by intro a b; rw [dot_swap, map_add, dot_swap a, dot_swap b]
               map_smul' := by intro c a; rw [dot_swap,map_smul,dot_swap a]; rfl }
  map_add' := by
    intro a b
    ext y
    simp [firstPair,dot_apply,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro y
    change (∑ j, y j * ∑ i, (c * a i) * M (i,j)) =
      c * ∑ j, y j * ∑ i, a i * M (i,j)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

lemma pairForm_eq (M : Mat) (x y : V3) :
    pairForm M x y = ∑ j, y j * ∑ i, x i * M (i,j) := rfl

lemma pairForm_right (M : Mat) (x y : V3) : pairForm M x y = dot x (lastPair y M) := by
  simp only [pairForm_eq,dot_apply,lastPair,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

@[simp] lemma first_unit (i : I3) (M : Mat) (j : I3) : firstPair (unit3 i) M j = M (i,j) := by
  simp [firstPair,unit3,Pi.single_apply]

@[simp] lemma pair_units (M : Mat) (i j : I3) : pairForm M (unit3 i) (unit3 j) = M (i,j) := by
  change dot (unit3 j) (firstPair (unit3 i) M) = _
  rw [unit3_dot,first_unit]

lemma pair_tensor (m n x y : V3) :
    pairForm (tensorVecQ m n) x y = dot x m * dot y n := by
  simp only [pairForm_eq,dot_apply,tensorVecQ,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def first (h : Op) (z : V3) : TripleSpace h →ₗ[ℂ] PairSpace h where
  toFun Φ := ⟨∑ a : I3, z a • (fun p : II => Φ.val ![a,p.1,p.2]),
    Submodule.sum_mem _ (fun a _ => (opKerQ h).smul_mem _
      (sliceSpanR3_le_opKerQ h (Submodule.subset_span ⟨Φ.val, Φ.2,a,rfl⟩)))⟩
  map_add' := by
    intro A B
    apply Subtype.ext
    funext p
    simp [Finset.sum_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c A
    apply Subtype.ext
    funext p
    simp [Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def last (h : Op) (z : V3) : TripleSpace h →ₗ[ℂ] PairSpace h where
  toFun Φ := ⟨∑ c : I3, z c • (fun p : II => Φ.val ![p.1,p.2,c]),
    Submodule.sum_mem _ (fun c _ => (opKerQ h).smul_mem _
      (sliceSpanL3_le_opKerQ h (Submodule.subset_span ⟨Φ.val, Φ.2,c,rfl⟩)))⟩
  map_add' := by
    intro A B
    apply Subtype.ext
    funext p
    simp [Finset.sum_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c A
    apply Subtype.ext
    funext p
    simp [Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {h : Op}

lemma first_apply (z : V3) (Φ : TripleSpace h) (p : II) :
    (first h z Φ).val p = ∑ a, z a * Φ.val ![a,p.1,p.2] := by
  simp [first,Finset.sum_apply]

lemma last_apply (z : V3) (Φ : TripleSpace h) (p : II) :
    (last h z Φ).val p = ∑ a, z a * Φ.val ![p.1,p.2,a] := by
  simp [last,Finset.sum_apply]

@[simp] lemma first_unit3 (i : I3) (Φ : TripleSpace h) (p : II) :
    (first h (unit3 i) Φ).val p = Φ.val ![i,p.1,p.2] := by
  simp [first_apply,unit3,Pi.single_apply]

@[simp] lemma last_unit3 (i : I3) (Φ : TripleSpace h) (p : II) :
    (last h (unit3 i) Φ).val p = Φ.val ![p.1,p.2,i] := by
  simp [last_apply,unit3,Pi.single_apply]

lemma overlap (z x : V3) (Φ : TripleSpace h) (j : I3) :
    firstPair x (first h z Φ).val j = pairForm (last h (unit3 j) Φ).val z x := by
  simp only [firstPair,LinearMap.coe_mk,AddHom.coe_mk,first_apply,pairForm_eq,last_unit3]

abbrev evalL (h : Op) (z : V3) := (firstPair z).comp (opKerQ h).subtype
abbrev evalR (h : Op) (z : V3) := (lastPair z).comp (opKerQ h).subtype

lemma rank_loss (hk : Module.finrank ℂ (opKerQ h) = 4) (z x : V3)
    (hz : ∀ M : PairSpace h, pairForm M.val z x = 0)
    (hr : 2 ≤ Module.finrank ℂ (LinearMap.range (evalL h x))) :
    Module.finrank ℂ (LinearMap.range (first h z)) ≤ 2 := by
  have sub : LinearMap.range (first h z) ≤ LinearMap.ker (evalL h x) := by
    rintro _ ⟨Φ,rfl⟩
    rw [LinearMap.mem_ker]
    exact funext fun j => (overlap z x Φ j).trans (hz _)
  have hd := (evalL h x).finrank_range_add_finrank_ker
  refine (Submodule.finrank_mono sub).trans ?_
  rw [hk] at hd
  apply Nat.le_of_add_le_add_left (a := 2)
  exact (Nat.add_le_add_right hr _).trans hd.le

/-- A full pair space together with a regular contraction at each end.
These are exactly the data used below from a nonextendible cyclic state. -/
structure Regular (h : Op) : Prop where
  pairs : Module.finrank ℂ (opKerQ h) = 4
  triples : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4
  reg : ∃ u, Function.Bijective (first h u) ∧ Function.Bijective (last h u)
  dead : ¬ IsFF1DOpenQ h 6

lemma annihilator (S : Submodule ℂ V3) (hr : Module.finrank ℂ S < 3) :
    ∃ z : V3, z ≠ 0 ∧ ∀ y ∈ S, dot z y = 0 := by
  let e : V3 →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
    { toFun := fun z => (dot z).comp S.subtype
      map_add' := by
        intro x y
        ext w
        simp [dot_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext w
        simp [dot_apply,Finset.mul_sum,mul_assoc] }
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker e) := by
    have he := e.finrank_range_add_finrank_ker
    have hf := Submodule.finrank_le (LinearMap.range e)
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at hf
    rw [show Module.finrank ℂ V3 = 3 from Module.finrank_fin_fun ℂ] at he
    omega
  rw [Module.finrank_pos_iff] at hpos
  obtain ⟨⟨z,hz⟩,hn⟩ := exists_ne (0 : LinearMap.ker e)
  exact ⟨z, fun he => hn (Subtype.ext he), fun y hy => LinearMap.congr_fun hz ⟨y,hy⟩⟩

lemma Regular.full_left (reg : Regular h) (x : V3) (hx : x ≠ 0) :
    ∃ M : PairSpace h, firstPair x M.val ≠ 0 := by
  by_contra! h0
  obtain ⟨u,_,hl⟩ := reg.reg
  let S := LinearMap.ker (dot x)
  have hp : opKerQ h ≤ tensorSubspace S S := by
    intro M hM
    rw [mem_tensorSubspace_iff_slices]
    constructor
    · intro j
      exact LinearMap.mem_ker.mpr (congrFun (h0 ⟨M,hM⟩) j)
    · intro i
      obtain ⟨Φ,hΦ⟩ := hl.2 ⟨M,hM⟩
      rw [LinearMap.mem_ker]
      change ∑ j, x j * M (i,j) = 0
      have he : M = (last h u Φ).val := (congrArg Subtype.val hΦ).symm
      rw [he]
      simp only [last_apply,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have he' := congrFun (h0 (first h (unit3 i) Φ)) k
      change ∑ j, x j * (first h (unit3 i) Φ).val (j,k) = 0 at he'
      simp only [first_unit3] at he'
      rw [← mul_zero (u k), ← he', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hk : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) := by
    rw [inf_eq_left.mpr hp, reg.pairs]; decide
  exact reg.dead ((qubit_subspace_dimK_ge_three_imp_prodState h S (dot_kernel hx) hk).2 6)

lemma Regular.full_right (reg : Regular h) (x : V3) (hx : x ≠ 0) :
    ∃ M : PairSpace h, lastPair x M.val ≠ 0 := by
  by_contra! h0
  obtain ⟨u,hf,_⟩ := reg.reg
  obtain ⟨M,hM⟩ := reg.full_left x hx
  obtain ⟨Φ,rfl⟩ := hf.2 M
  apply hM
  funext j
  rw [overlap,pairForm_right,h0,map_zero]
  rfl

lemma Regular.evalL_full (reg : Regular h) {z : V3} (hz : Function.Surjective (first h z)) :
    Module.finrank ℂ (LinearMap.range (evalL h z)) = 3 := by
  have hl := Submodule.finrank_le (LinearMap.range (evalL h z))
  rw [show Module.finrank ℂ V3 = 3 from Module.finrank_fin_fun ℂ] at hl
  by_contra hne
  obtain ⟨x,hx,hsub⟩ := annihilator _ (lt_of_le_of_ne hl hne)
  obtain ⟨M,hM⟩ := reg.full_left x hx
  obtain ⟨Φ,rfl⟩ := hz M
  apply hM
  funext j
  rw [overlap]
  exact hsub (evalL h z (last h (unit3 j) Φ)) ⟨last h (unit3 j) Φ,rfl⟩

lemma Regular.evalR_full (reg : Regular h) {z : V3} (hz : Function.Surjective (last h z)) :
    Module.finrank ℂ (LinearMap.range (evalR h z)) = 3 := by
  have hl := Submodule.finrank_le (LinearMap.range (evalR h z))
  rw [show Module.finrank ℂ V3 = 3 from Module.finrank_fin_fun ℂ] at hl
  by_contra hne
  obtain ⟨x,hx,hsub⟩ := annihilator _ (lt_of_le_of_ne hl hne)
  obtain ⟨M,hM⟩ := reg.full_right x hx
  obtain ⟨Φ,rfl⟩ := hz M
  apply hM
  funext j
  have ha := hsub _ (show evalR h z (first h (unit3 j) Φ) ∈ LinearMap.range (evalR h z)
    from ⟨_,rfl⟩)
  change dot x (lastPair z (first h (unit3 j) Φ).val) = 0 at ha
  simp only [lastPair,dot_apply,LinearMap.coe_mk,AddHom.coe_mk,last_apply,first_unit3] at ha ⊢
  exact ha

/-- The only additional geometric input needed after constructing the seam. -/
def DoubleLine (h : Op) : Prop :=
  ∀ q : Form V3, (∀ z, q z z = 0 → Module.finrank ℂ (LinearMap.range (first h z)) ≤ 2) →
    ∃ u : V3, q u u ≠ 0 ∧ ∀ v, q v v = q u u * polarAt q u v ^ 2

end

end PU2.PeriodicFive
