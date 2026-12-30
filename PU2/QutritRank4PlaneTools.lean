module

public import PU2.QutritRank4ProductPath

@[expose] public section


/-!
# Planes and products for the seven-edge argument

Three products whose factors are pairwise independent on each side are
linearly independent. When the factors lie in two binary planes, every
first direction in that plane therefore has a successor in the other.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix
open QBoundary

noncomputable section

abbrev V := Qudit 3
abbrev Pair := TwoQudit 3

variable {d : ℕ}

lemma pairLI_left_ne {a b : Qudit d} (hab : LinearIndependent ℂ ![a,b]) : a ≠ 0 :=
  hab.ne_zero 0

lemma pairLI_right_ne {a b : Qudit d} (hab : LinearIndependent ℂ ![a,b]) : b ≠ 0 :=
  hab.ne_zero 1

lemma pairLI_smul {a b : Qudit d} (hab : LinearIndependent ℂ ![a,b])
    {r : ℂ} (he : r • a = b) : False := by
  have h0 : r • a + (-1 : ℂ) • b = 0 := by rw [he,neg_one_smul,add_neg_cancel]
  exact (by norm_num : (-1 : ℂ) ≠ 0) (LinearIndependent.pair_iff.mp hab _ _ h0).2

lemma pairLI_flip {a b : Qudit d} (hab : LinearIndependent ℂ ![a,b]) :
    LinearIndependent ℂ ![b,a] := by
  apply LinearIndependent.pair_iff.mpr
  intro c d' he
  rw [add_comm] at he
  exact (LinearIndependent.pair_iff.mp hab _ _ he).symm

lemma sep_eval {a b : Qudit d} (hab : LinearIndependent ℂ ![a,b]) :
    ∃ z : Qudit d, ev z a ≠ 0 ∧ ev z b = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h0
    exact pairLI_right_ne hab (funext h0)
  have aux (i : Fin d) (x : Qudit d) : ev (Pi.single i 1) x = x i := by
    simp [ev_apply,Pi.single_apply]
  by_contra! hbad
  apply pairLI_smul (pairLI_flip hab) (r := a i / b i)
  ext j
  let z : Qudit d := Pi.single j 1 - (b j / b i) • Pi.single i 1
  have evz (x : Qudit d) : ev z x = x j - b j / b i * x i := by
    change (Pi.single j (1 : ℂ) - (b j / b i) • Pi.single i 1) ⬝ᵥ x = _
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    exact congrArg₂ (· - ·) (aux j x) (congrArg _ (aux i x))
  have he : ev z a = 0 := by
    by_contra hn
    exact hbad z hn (by rw [evz,div_mul_cancel₀ _ hi,sub_self])
  rw [evz,sub_eq_zero] at he
  change a i / b i * b j = a j
  rw [he]
  ring

def firstEval (z : Qudit d) : TwoQudit d →ₗ[ℂ] Qudit d where
  toFun M j := ∑ i, z i * M (i,j)
  map_add' _ _ := by ext j; simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext j
    simp [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def lastEval (z : Qudit d) : TwoQudit d →ₗ[ℂ] Qudit d where
  toFun M i := ∑ j, z j * M (i,j)
  map_add' _ _ := by ext j; simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext j
    simp [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma firstEval_tensor (z a b : Qudit d) :
    firstEval z (tensorVecQ a b) = ev z a • b := by
  ext i
  simp [firstEval,ev_apply,tensorVecQ,Finset.sum_mul,mul_assoc]

lemma lastEval_tensor (z a b : Qudit d) :
    lastEval z (tensorVecQ a b) = ev z b • a := by
  ext i
  simp only [lastEval,LinearMap.coe_mk,AddHom.coe_mk,ev_apply,tensorVecQ,
    Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma tensor_ne_zero {a b : Qudit d} (ha : a ≠ 0) (hb : b ≠ 0) :
    tensorVecQ a b ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! he
    exact ha (funext he)
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! he
    exact hb (funext he)
  exact fun h0 => mul_ne_zero hi hj (congrFun h0 (i,j))

lemma triple_products {a b c u v w : Qudit d}
    (hac : LinearIndependent ℂ ![a,c]) (hbc : LinearIndependent ℂ ![b,c])
    (huv : LinearIndependent ℂ ![u,v]) (hw : w ≠ 0) :
    LinearIndependent ℂ ![tensorVecQ a u,tensorVecQ b v,tensorVecQ c w] := by
  rw [Fintype.linearIndependent_iff]
  intro t ht
  rw [Fin.sum_univ_three] at ht
  change t 0 • tensorVecQ a u + t 1 • tensorVecQ b v + t 2 • tensorVecQ c w = 0 at ht
  have aux (z : Qudit d) (hz : ev z c = 0) :
      t 0 * ev z a = 0 ∧ t 1 * ev z b = 0 := by
    have he := congrArg (firstEval z) ht
    simp only [map_add,map_smul,map_zero,firstEval_tensor,hz,zero_smul,smul_zero,
      add_zero,smul_smul] at he
    exact LinearIndependent.pair_iff.mp huv _ _ he
  obtain ⟨x,hx,hxc⟩ := sep_eval hac
  obtain ⟨y,hy,hyc⟩ := sep_eval hbc
  have h0 := (mul_eq_zero.mp (aux x hxc).1).resolve_right hx
  have h1 := (mul_eq_zero.mp (aux y hyc).2).resolve_right hy
  rw [h0,h1,zero_smul,zero_smul,zero_add,zero_add] at ht
  have h2 := (smul_eq_zero.mp ht).resolve_right (tensor_ne_zero (pairLI_right_ne hac) hw)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma rank_of_pair {a b : Qudit d} (hab : LinearIndependent ℂ ![a,b])
    {S : Submodule ℂ (Qudit d)} (ha : a ∈ S) (hb : b ∈ S) :
    2 ≤ Module.finrank ℂ S := by
  have hs : Submodule.span ℂ (Set.range ![a,b]) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ha
    · exact hb
  have hl := Submodule.finrank_mono hs
  rwa [finrank_span_eq_card hab, Fintype.card_fin] at hl

lemma rank_of_triple {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {a b c : U} (habc : LinearIndependent ℂ ![a,b,c])
    {S : Submodule ℂ U} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    3 ≤ Module.finrank ℂ S := by
  have hs : Submodule.span ℂ (Set.range ![a,b,c]) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hl := Submodule.finrank_mono hs
  rwa [finrank_span_eq_card habc, Fintype.card_fin] at hl

structure Plane where
  space : Submodule ℂ V
  rank : Module.finrank ℂ space = 2

namespace Plane

lemma equation (P : Plane) : ∃ z : V, z ≠ 0 ∧ P.space = LinearMap.ker (ev z) := by
  obtain ⟨z,hz,he⟩ := EdgeRank.exists_annihilator P.space (by rw [P.rank]; decide)
  refine ⟨z,hz,Submodule.eq_of_le_of_finrank_eq ?_ (P.rank.trans (plane_dim hz).symm)⟩
  exact fun v hv => LinearMap.mem_ker.mpr (he v hv)

lemma eq_of_points (P Q : Plane) {a b : V} (hab : LinearIndependent ℂ ![a,b])
    (ha : a ∈ P.space) (hb : b ∈ P.space) (ha' : a ∈ Q.space) (hb' : b ∈ Q.space) :
    P.space = Q.space := by
  have hd : 2 ≤ Module.finrank ℂ ↥(P.space ⊓ Q.space) :=
    rank_of_pair hab ⟨ha,ha'⟩ ⟨hb,hb'⟩
  have hP := Submodule.eq_of_le_of_finrank_eq (inf_le_left : P.space ⊓ Q.space ≤ P.space)
    (le_antisymm (Submodule.finrank_mono inf_le_left) (P.rank.le.trans hd))
  have hQ := Submodule.eq_of_le_of_finrank_eq (inf_le_right : P.space ⊓ Q.space ≤ Q.space)
    (le_antisymm (Submodule.finrank_mono inf_le_right) (Q.rank.le.trans hd))
  exact hP.symm.trans hQ

lemma exists_point (P : Plane) : ∃ a ∈ P.space, a ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro he
  have hr := P.rank
  rw [he,finrank_bot] at hr
  omega

lemma spanned (P : Plane) {a b : V} (hab : LinearIndependent ℂ ![a,b])
    (ha : a ∈ P.space) (hb : b ∈ P.space) :
    P.space = Submodule.span ℂ (Set.range ![a,b]) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ha
    · exact hb
  · rw [finrank_span_eq_card hab,Fintype.card_fin,P.rank]

end Plane


lemma tensor_mem {S T : Submodule ℂ V} {a b : V} (ha : a ∈ S) (hb : b ∈ T) :
    tensorVecQ a b ∈ tensorSubspace S T :=
  Submodule.subset_span ⟨a,ha,b,hb,rfl⟩

def makeRight (a : V) : V →ₗ[ℂ] Pair where
  toFun b := tensorVecQ a b
  map_add' _ _ := by ext p; simp [tensorVecQ,mul_add]
  map_smul' _ _ := by ext p; simp [tensorVecQ]; ring

def makeLeft (b : V) : V →ₗ[ℂ] Pair where
  toFun a := tensorVecQ a b
  map_add' _ _ := by ext p; simp [tensorVecQ,add_mul]
  map_smul' _ _ := by ext p; simp [tensorVecQ,mul_assoc]

lemma makeRight_inj {a : V} (ha : a ≠ 0) : Function.Injective (makeRight a) := by
  rw [injective_iff_map_eq_zero]
  exact fun b hb => Classical.byContradiction fun hn => tensor_ne_zero ha hn hb

lemma makeLeft_inj {b : V} (hb : b ≠ 0) : Function.Injective (makeLeft b) := by
  rw [injective_iff_map_eq_zero]
  exact fun a ha => Classical.byContradiction fun hn => tensor_ne_zero hn hb ha

lemma tensor_rank_le (P Q : Plane) :
    Module.finrank ℂ (tensorSubspace P.space Q.space) ≤ 4 := by
  let b := Module.finBasisOfFinrankEq ℂ P.space P.rank
  let X := Q.space.map (makeRight (b 0).val)
  let Y := Q.space.map (makeRight (b 1).val)
  have hl : tensorSubspace P.space Q.space ≤ X ⊔ Y := by
    rw [tensorSubspace,Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have he := congrArg Subtype.val (b.sum_repr ⟨x,hx⟩)
    rw [Fin.sum_univ_two] at he
    let c := b.repr ⟨x,hx⟩
    change c 0 • (b 0).val + c 1 • (b 1).val = x at he
    change makeLeft y x ∈ X ⊔ Y
    rw [← he, map_add, map_smul, map_smul]
    exact Submodule.add_mem_sup
      (X.smul_mem _ (show makeLeft y (b 0).val ∈ X from ⟨y,hy,rfl⟩))
      (Y.smul_mem _ (show makeLeft y (b 1).val ∈ Y from ⟨y,hy,rfl⟩))
  have hr := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have hx : Module.finrank ℂ X ≤ 2 := (Submodule.finrank_map_le _ _).trans Q.rank.le
  have hy : Module.finrank ℂ Y ≤ 2 := (Submodule.finrank_map_le _ _).trans Q.rank.le
  exact (Submodule.finrank_mono hl).trans ((Nat.le_add_right _ _).trans
    (hr.le.trans (Nat.add_le_add hx hy)))

/-- A plane transition allows a successor in Q from every nonzero point of P. -/
def Across (h : TwoQuditOp 3) (P Q : Plane) : Prop :=
  ∀ a ∈ P.space, a ≠ 0 → ∃ b ∈ Q.space, b ≠ 0 ∧ tensorVecQ a b ∈ opKerQ h

lemma across_of_rank {h : TwoQuditOp 3} (P Q : Plane)
    (hd : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace P.space Q.space)) :
    Across h P Q := by
  intro a ha hn
  let S := opKerQ h ⊓ tensorSubspace P.space Q.space
  let T := Q.space.map (makeRight a)
  have ht : Module.finrank ℂ T = 2 :=
    (Submodule.equivMapOfInjective _ (makeRight_inj hn) Q.space).finrank_eq.symm.trans Q.rank
  have hl : S ⊔ T ≤ tensorSubspace P.space Q.space := by
    apply sup_le inf_le_right
    rintro _ ⟨v,hv,rfl⟩
    exact tensor_mem ha hv
  have hs : 3 ≤ Module.finrank ℂ S := hd
  have hu := (Submodule.finrank_mono hl).trans (tensor_rank_le P Q)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hne : S ⊓ T ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,add_zero] at hr
    exact (by decide : ¬(3+2 ≤ 4)) ((Nat.add_le_add hs ht.ge).trans (hr.ge.trans hu))
  obtain ⟨M,⟨hM,⟨b,hb,rfl⟩⟩,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨b,hb,fun e => h0 (by rw [e,map_zero]),hM.1⟩

lemma across_cycle {h : TwoQuditOp 3} {P Q : Plane}
    (hp : Across h P Q) (hq : Across h Q P) : ∀ L, IsFF1DOpenQ h L := by
  let S := {x : V | x ≠ 0 ∧ (x ∈ P.space ∨ x ∈ Q.space)}
  obtain ⟨a,ha,hn⟩ := P.exists_point
  refine ff_of_closed_vertices S ⟨a,hn,Or.inl ha⟩ (fun _ ht => ht.1) ?_
  rintro x ⟨hx,hxP|hxQ⟩
  · obtain ⟨b,hb,hbn,he⟩ := hp x hxP hx
    exact ⟨b,⟨hbn,Or.inr hb⟩,he⟩
  · obtain ⟨b,hb,hbn,he⟩ := hq x hxQ hx
    exact ⟨b,⟨hbn,Or.inl hb⟩,he⟩


lemma across_congr {h : TwoQuditOp 3} {P Q P' Q' : Plane}
    (hp : P.space = P'.space) (hq : Q.space = Q'.space) (hc : Across h P Q) :
    Across h P' Q' := by
  unfold Across at hc ⊢
  rwa [hp,hq] at hc

lemma across_distinct {h : TwoQuditOp 3} {P Q : Plane}
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hc : Across h P Q) :
    P.space ≠ Q.space := by
  intro he
  exact hn (across_cycle hc (across_congr he he.symm hc))

lemma pair_mem_of_nonzero_mul {S : Submodule ℂ V} {u v : V}
    (z : Qudit 3) (hzu : ev z u ≠ 0)
    (h : firstEval z (tensorVecQ u v) ∈ S) : v ∈ S := by
  rw [firstEval_tensor] at h
  exact (S.smul_mem_iff hzu).mp h

end
end QBranch
end PU2
