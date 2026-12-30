module

public import PU2.QutritRank3SquareTable

@[expose] public section


/-!
# A first-bond presentation on actual open-chain ground spaces

A word with all but the first bond imposed is a family of three shorter
ground tensors. The zz condition just restricts the z-combination of
this family to D. The other two relations give a linear map to two
copies of a still shorter ground space. We identify its precise kernels
for unrestricted words, words with binary first letter, and words with
binary second letter.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

namespace Head

variable {R S : Pair}

abbrev Family (h : TwoQuditOp 3) (n : ℕ) := Fin 3 → GS h n

def pieces (h : TwoQuditOp 3) (n : ℕ) : GS h (n+1) →ₗ[ℂ] Family h n where
  toFun Φ i := ⟨QEnd.front Φ.val i,cons_mem_groundSpace1DOpenQ Φ.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pieces_apply (Φ : GS h (n+1)) (i : Fin 3) (t : Fin n → Fin 3) :
    (pieces h n Φ i).val t = Φ.val (Fin.cons i t) := rfl

lemma pieces_cut (Φ : GS h (n+1)) (i : Fin 3) :
    pieces h n Φ i = cut h n (unitV i) Φ := by
  apply Subtype.ext
  funext t
  exact (unit_eval (letter Φ.val t) i).symm

def read (h : TwoQuditOp 3) (n : ℕ) (z : V) : Family h n →ₗ[ℂ] GS h n :=
  ∑ i, z i • LinearMap.proj i

lemma read_apply (A : Family h n) (z : V) : read h n z A = ∑ i, z i • A i := by
  simp [read,LinearMap.sum_apply]

lemma read_eval (A : Family h n) (z : V) (t : Fin n → Fin 3) :
    (read h n z A).val t = ∑ i, z i * (A i).val t := by
  simp only [read_apply,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul]

lemma read_pieces (Φ : GS h (n+1)) (z : V) : read h n z (pieces h n Φ) = cut h n z Φ :=
  Subtype.ext (funext fun t => read_eval _ _ t)

lemma pieces_inj (h : TwoQuditOp 3) (n : ℕ) : Function.Injective (pieces h n) := by
  rw [injective_iff_map_eq_zero]
  intro Φ he
  apply QSkew.read_gen_zero
  intro z
  rw [← read_pieces,he,map_zero]

def place (u : V) (Φ : GS h n) : Family h n := fun i => u i • Φ

lemma read_place (u : V) (Φ : GS h n) (z : V) :
    read h n z (place u Φ) = ev z u • Φ := by
  simp only [read_apply,place,smul_smul,← Finset.sum_smul,ev_apply]

lemma read_onto (h : TwoQuditOp 3) (n : ℕ) (hz : z ≠ 0) :
    Function.Surjective (read h n z) := by
  obtain ⟨u,hu⟩ := ev_surjective hz 1
  exact fun Φ => ⟨place u Φ,by rw [read_place,hu,one_smul]⟩

def bond (h : TwoQuditOp 3) (n : ℕ) (R : Pair) : Family h (n+1) →ₗ[ℂ] GS h n :=
  ∑ i, (cut h n (rowAt i R)).comp (LinearMap.proj i)

def both (h : TwoQuditOp 3) (n : ℕ) (R S : Pair) :
    Family h (n+1) →ₗ[ℂ] (GS h n × GS h n) :=
  (bond h n R).prod (bond h n S)

lemma both_apply (A : Family h (n+1)) (R S : Pair) :
    both h n R S A = (bond h n R A,bond h n S A) := rfl

lemma bond_apply (A : Family h (n+1)) (R : Pair) :
    bond h n R A = ∑ i, cut h n (rowAt i R) (A i) := by
  simp [bond,LinearMap.sum_apply]

def join (A : Family h n) : QState 3 (Fin (n+1)) := fun s => (A (s 0)).val (Fin.tail s)

lemma join_cons (A : Family h n) (i : Fin 3) (t : Fin n → Fin 3) :
    join A (Fin.cons i t) = (A i).val t := by simp [join]

lemma join_pieces (Φ : GS h (n+1)) : join (pieces h n Φ) = Φ.val :=
  funext fun s => congrArg Φ.val (Fin.cons_self_tail s)

lemma bond_eval (A : Family h (n+1)) (R : Pair) (t : Fin n → Fin 3) :
    (bond h n R A).val t = R ⬝ᵥ firstPair (join A) t := by
  simp only [bond_apply,Submodule.coe_sum,Finset.sum_apply,cut_apply,dotProduct,
    Fintype.sum_prod_type,firstPair,join_cons]
  rfl

lemma bond_place (u : V) (Φ : GS h (n+1)) (R : Pair) :
    bond h n R (place u Φ) = cut h n (firstEval u R) Φ := by
  apply Subtype.ext
  funext t
  rw [bond_eval]
  have h₁ : firstPair (join (place u Φ)) t = tensorVecQ u (letter Φ.val t) := by
    funext p
    rw [firstPair,join_cons]
    rfl
  rw [h₁,Table.dot_first,ev_comm]
  rfl

lemma bond_tensor (A : Family h (n+1)) (z w : V) :
    bond h n (tensorVecQ z w) A = cut h n w (read h (n+1) z A) := by
  apply Subtype.ext
  funext t
  rw [bond_eval,← QSkew.val₂_sum,QSkew.val₂]
  have he : firstEval z (firstPair (join A) t) = letter (read h (n+1) z A).val t := by
    funext i
    rw [← col_eval,letter,read_eval]
    simp only [ev_apply,colAt,LinearMap.coe_mk,AddHom.coe_mk,firstPair,join_cons]
  rw [he]
  rfl


lemma bond_zero (Φ : GS h (n+2)) (hr : R ∈ rowSpaceQ h) :
    bond h n R (pieces h (n+1) Φ) = 0 := by
  apply Subtype.ext
  funext t
  rw [bond_eval,join_pieces]
  exact (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp (firstPair_mem Φ.property _) _ hr

def allowed (h : TwoQuditOp 3) (n : ℕ) (z : V) : Submodule ℂ (Family h n) :=
  (D h n z).comap (read h n z)

def first (h : TwoQuditOp 3) (n : ℕ) (z : V) := LinearMap.ker (read h n z)

def allSlices (h : TwoQuditOp 3) (n : ℕ) (z : V) : Submodule ℂ (Family h n) where
  carrier := {A | ∀ i, A i ∈ D h n z}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' ha hb i := Submodule.add_mem _ (ha i) (hb i)
  smul_mem' c _ ha i := Submodule.smul_mem _ c (ha i)

def middle (h : TwoQuditOp 3) (n : ℕ) (z : V) : Submodule ℂ (GS h (n+1)) :=
  (allSlices h n z).comap (pieces h n)

lemma slices_iff (A : Family h n) : A ∈ allSlices h n z ↔ ∀ i, A i ∈ D h n z := Iff.rfl

lemma middle_iff (Φ : GS h (n+1)) :
    Φ ∈ middle h n z ↔ ∀ i, pieces h n Φ i ∈ D h n z := Iff.rfl

lemma slices_read {A : Family h n} (ha : A ∈ allSlices h n z) (x : V) :
    read h n x A ∈ D h n z := by
  rw [read_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((slices_iff A).mp ha i)

lemma middle_cut {Φ : GS h (n+1)} (hΦ : Φ ∈ middle h n z) (x : V) :
    cut h n x Φ ∈ D h n z := by
  rw [← read_pieces]
  exact slices_read hΦ x

lemma first_le (h : TwoQuditOp 3) (n : ℕ) (z : V) : first h n z ≤ allowed h n z := by
  intro A ha
  rw [allowed,Submodule.mem_comap,LinearMap.mem_ker.mp ha]
  exact Submodule.zero_mem _

lemma slices_le (h : TwoQuditOp 3) (n : ℕ) (z : V) : allSlices h n z ≤ allowed h n z :=
  fun _ ha => slices_read ha z

lemma join_mem (T : Table h z R S) {A : Family h (n+1)}
    (ha : A ∈ allowed h (n+1) z) (hb : both h n R S A = 0) :
    join A ∈ GroundSpace1DOpenQ h (n+2) := by
  have hz : bond h n (tensorVecQ z z) A = 0 := by
    rw [bond_tensor]
    exact LinearMap.mem_ker.mp ha
  have hr : bond h n R A = 0 := congrArg Prod.fst hb
  have hs : bond h n S A = 0 := congrArg Prod.snd hb
  apply ground_of_firstPair
  · intro b
    have he : QEnd.front (join A) b = (A b).val := funext fun t => join_cons A b t
    rw [he]
    exact (A b).property
  · intro t
    rw [T.pair,← bond_eval,← bond_eval,← bond_eval,hz,hr,hs]
    exact ⟨rfl,rfl,rfl⟩

lemma pieces_join (A : Family h n) (ha : join A ∈ GroundSpace1DOpenQ h (n+1)) :
    pieces h n ⟨join A,ha⟩ = A := by
  funext i
  exact Subtype.ext (funext fun t => join_cons A i t)

theorem range_pieces (T : Table h z R S) (n : ℕ) :
    LinearMap.range (pieces h (n+1)) =
      allowed h (n+1) z ⊓ LinearMap.ker (both h n R S) := by
  apply le_antisymm
  · rintro _ ⟨Φ,rfl⟩
    refine ⟨?_,LinearMap.mem_ker.mpr (Prod.ext (bond_zero Φ T.fst) (bond_zero Φ T.snd))⟩
    change read h (n+1) z (pieces h (n+1) Φ) ∈ D h (n+1) z
    rw [read_pieces]
    exact T.sq.vanish.cut_D Φ
  · rintro A ⟨ha,hb⟩
    have hh := join_mem T ha (LinearMap.mem_ker.mp hb)
    exact ⟨⟨join A,hh⟩,pieces_join A hh⟩

lemma image_restriction (T : Table h z R S)
    {U : Submodule ℂ (Family h (n+1))} (hu : U ≤ allowed h (n+1) z) :
    (U.comap (pieces h (n+1))).map (pieces h (n+1)) = U ⊓ LinearMap.ker (both h n R S) := by
  rw [Submodule.map_comap_eq,range_pieces T,inf_comm _ U,← inf_assoc,inf_eq_left.mpr hu]

theorem restricted_range (T : Table h z R S) (n : ℕ) :
    (D h (n+2) z).map (pieces h (n+1)) = first h (n+1) z ⊓ LinearMap.ker (both h n R S) := by
  rw [← image_restriction T (first_le _ _ _)]
  apply congrArg (fun U : Submodule ℂ (GS h (n+2)) => U.map (pieces h (n+1)))
  ext Φ
  rw [D_succ,LinearMap.mem_ker,Submodule.mem_comap,first,LinearMap.mem_ker,read_pieces]

lemma middle_range (T : Table h z R S) (n : ℕ) :
    (middle h (n+1) z).map (pieces h (n+1)) =
      allSlices h (n+1) z ⊓ LinearMap.ker (both h n R S) :=
  image_restriction T (slices_le _ _ _)

lemma family_rank (h : TwoQuditOp 3) (n : ℕ) :
    Module.finrank ℂ (Family h n) = 3 * hilb h n := by
  rw [Module.finrank_pi_fintype]
  simp [hilb,GS]

lemma first_rank (h : TwoQuditOp 3) (n : ℕ) (hz : z ≠ 0) :
    Module.finrank ℂ (first h n z) = 2 * hilb h n := by
  have he := LinearMap.finrank_range_add_finrank_ker (read h n z)
  rw [LinearMap.range_eq_top.mpr (read_onto h n hz),finrank_top,family_rank] at he
  change hilb h n + Module.finrank ℂ (first h n z) = _ at he
  omega

lemma allowed_rank (h : TwoQuditOp 3) (n : ℕ) (hz : z ≠ 0) :
    Module.finrank ℂ (allowed h n z) = 2 * hilb h n + Module.finrank ℂ (D h n z) := by
  have he := rank_map_ker (allowed h n z) (read h n z)
  have hi : (allowed h n z).map (read h n z) = D h n z := by
    rw [allowed,Submodule.map_comap_eq,LinearMap.range_eq_top.mpr (read_onto h n hz),top_inf_eq]
  change Module.finrank ℂ ((allowed h n z).map (read h n z)) +
    Module.finrank ℂ ↥(allowed h n z ⊓ first h n z) = _ at he
  rw [hi,inf_eq_right.mpr (first_le h n z),first_rank h n hz] at he
  exact he.symm.trans (Nat.add_comm _ _)

def pack (h : TwoQuditOp 3) (n : ℕ) (z : V) : (Fin 3 → D h n z) →ₗ[ℂ] Family h n where
  toFun f i := (f i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rank_three_fun (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    Module.finrank ℂ (Fin 3 → E) = 3 * Module.finrank ℂ E := by
  rw [Module.finrank_pi_fintype]
  simp

lemma mid_rank (h : TwoQuditOp 3) (n : ℕ) (z : V) :
    Module.finrank ℂ (allSlices h n z) = 3 * Module.finrank ℂ (D h n z) := by
  have he : LinearMap.range (pack h n z) = allSlices h n z := by
    apply le_antisymm
    · rintro _ ⟨f,rfl⟩
      exact fun i => (f i).property
    · intro A hA
      exact ⟨fun i => ⟨_,(slices_iff A).mp hA i⟩,rfl⟩
  have hi : Function.Injective (pack h n z) :=
    fun _ _ he => funext fun i => Subtype.ext (congrFun he i)
  rw [← he,LinearMap.finrank_range_of_inj hi]
  exact rank_three_fun ↥(D h n z)

end Head
end
end QR3
end PU2
