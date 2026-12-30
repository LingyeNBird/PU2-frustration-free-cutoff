module

public import PU2.QutritRank3G10ExtraProd

@[expose] public section


/-!
# The first-site splitting at an off-binary branch

Write B n for the restricted space with leading z coordinate zero.
The full space in positive degree is the direct sum of B n and the
preceding restricted space prefixed by the branching letter. The
projection defines binary contractions without a quotient algebra.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Mixed
variable {E : Axes z} {a b c d e f o : V} {i j k l p q r s : ℂ}

abbrev B (h : TwoQuditOp 3) (z : V) (n : ℕ) := ↥(D h n z)
abbrev useGroup {U : Type} [AddCommGroup U] [Module ℂ U] (S : Submodule ℂ U) :
    AddCommGroup S := inferInstance

scoped instance groupB (h : TwoQuditOp 3) (z : V) (n : ℕ) : AddCommGroup (B h z n) :=
  useGroup (D h n z)

abbrev useModule {U : Type} [AddCommGroup U] [Module ℂ U] (S : Submodule ℂ U) :
    Module ℂ S := inferInstance

scoped instance moduleB (h : TwoQuditOp 3) (z : V) (n : ℕ) : Module ℂ (B h z n) :=
  useModule (D h n z)

abbrev useFinite {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (S : Submodule ℂ U) : FiniteDimensional ℂ S := inferInstance

scoped instance finiteB (h : TwoQuditOp 3) (z : V) (n : ℕ) : FiniteDimensional ℂ (B h z n) :=
  useFinite (D h n z)

def size (h : TwoQuditOp 3) (z : V) (n : ℕ) := finrank ℂ (B h z n)

structure Off (h : TwoQuditOp 3) (z o : V) : Prop where
  sq : Square h z
  simple : SimpleOut h z
  norm : ev z o = 1
  edge : succ h o = binary z

lemma cut_zero (A : Square h z) (Φ : GS h (n+2)) :
    cut h n z (cut h (n+1) z Φ) = 0 := by
  apply (atom_zero _).mp
  rw [← atom_read,← atom_read,mul_assoc,QSkew.mul_zero_of_vanish A.vanish,mul_zero]

lemma on_plane (Φ : B h z (n+1)) : cut h n z Φ.val = 0 := LinearMap.mem_ker.mp Φ.property

lemma mem_plane (Φ : GS h (n+1)) {v : V} : Φ ∈ D h (n+1) v ↔ cut h n v Φ = 0 :=
  LinearMap.mem_ker

namespace Off
variable (O : Off h z o)
include O

lemma nz : o ≠ 0 := fun he => zero_ne_one (by rw [← O.norm,he,map_zero])

lemma binary_back (hv : ev z v = 0) : tensorVecQ o v ∈ opKerQ h := by
  apply (mem_succ _ _ _).mp
  rw [O.edge]
  exact mem_binary.mpr hv

lemma no_back (hv : ev z v = 0) (he : tensorVecQ v o ∈ opKerQ h) : v = 0 := by
  by_contra hn
  exact no_two_cycle O.sq.base.finite O.nz hn (O.binary_back hv) he

lemma padded (Φ : B h z n) : prepend o Φ.val.val ∈ GroundSpace1DOpenQ h (n+1) := by
  cases n with
  | zero => exact fun _ hi => by omega
  | succ n =>
    apply prepend_mem
    rw [O.edge,binary,restrict_plane]
    exact Φ.property

def pad (O : Off h z o) (n : ℕ) : B h z n →ₗ[ℂ] GS h (n+1) where
  toFun Φ := ⟨prepend o Φ.val.val,O.padded Φ⟩
  map_add' Φ Ψ := by
    apply Subtype.ext
    funext t
    exact mul_add _ _ _
  map_smul' c Φ := by
    apply Subtype.ext
    funext t
    exact mul_left_comm (o (t 0)) c _

lemma pad_read (Φ : B h z n) (x : V) : cut h n x (O.pad n Φ) = ev x o • Φ.val := by
  apply Subtype.ext
  funext t
  simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,cut_apply,prepend_cons,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,ev_apply,Finset.sum_mul,mul_assoc]

lemma range_z (Φ : GS h (n+1)) : cut h n z Φ ∈ D h n z := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n => exact (mem_plane _).mpr (cut_zero O.sq _)

def takeZ (O : Off h z o) (n : ℕ) : GS h (n+1) →ₗ[ℂ] B h z n :=
  (cut h n z).codRestrict (D h n z) O.range_z

lemma takeZ_val (Φ : GS h (n+1)) : (O.takeZ n Φ).val = cut h n z Φ := rfl

lemma take_pad (Φ : B h z n) : O.takeZ n (O.pad n Φ) = Φ := by
  apply Subtype.ext
  rw [O.takeZ_val,O.pad_read,O.norm,one_smul]

lemma split_dim (n : ℕ) : hilb h (n+1) = size h z (n+1) + size h z n := by
  have he : LinearMap.range (cut h n z) = D h n z := by
    apply le_antisymm
    · rintro _ ⟨Φ,rfl⟩
      exact O.range_z _
    intro Φ hm
    exact ⟨O.pad _ ⟨Φ,hm⟩,by rw [O.pad_read,O.norm,one_smul]⟩
  have hh := cut_rank_nullity h n z
  rw [he,add_comm] at hh
  exact hh.symm

def strip (O : Off h z o) (n : ℕ) : GS h n →ₗ[ℂ] B h z n :=
  match n with
  | 0 => (LinearMap.id (R := ℂ) (M := GS h 0)).codRestrict (D h 0 z) (fun _ => Submodule.mem_top)
  | n+1 => (LinearMap.id - (O.pad n).comp (O.takeZ n)).codRestrict (D h (n+1) z) (by
      intro Φ
      apply (mem_plane _).mpr
      change cut h n z (Φ - O.pad n (O.takeZ n Φ)) = 0
      rw [map_sub,O.pad_read,O.norm,one_smul,O.takeZ_val,sub_self])

lemma strip_val (Φ : GS h (n+1)) : (O.strip (n+1) Φ).val = Φ - O.pad n (O.takeZ n Φ) := rfl

lemma strip_on (Φ : B h z n) : O.strip n Φ.val = Φ := by
  cases n with
  | zero => rfl
  | succ n =>
    have he : O.takeZ n Φ.val = 0 := Subtype.ext (on_plane Φ)
    apply Subtype.ext
    rw [O.strip_val,he,map_zero,sub_zero]

lemma strip_pad (Φ : B h z n) : O.strip (n+1) (O.pad n Φ) = 0 := by
  apply Subtype.ext
  rw [O.strip_val,O.take_pad,sub_self]
  rfl

lemma binary_read (Φ : GS h (n+1)) (hx : ev x o = 0) :
    cut h n x (O.strip (n+1) Φ).val = cut h n x Φ := by
  rw [O.strip_val,map_sub,O.pad_read,hx,zero_smul,sub_zero]

def read (O : Off h z o) (x : V) (n : ℕ) : B h z (n+1) →ₗ[ℂ] B h z n :=
  (O.strip n).comp ((cut h n x).domRestrict (D h (n+1) z))

lemma read_val (Φ : B h z (n+1)) (x : V) : O.read x n Φ = O.strip n (cut h n x Φ.val) := rfl

def jump (O : Off h z o) (x : V) (n : ℕ) : B h z (n+2) →ₗ[ℂ] B h z n :=
  (O.takeZ n).comp ((cut h (n+1) x).domRestrict (D h (n+2) z))

lemma jump_val (Φ : B h z (n+2)) (x : V) :
    (O.jump x n Φ).val = cut h n z (cut h (n+1) x Φ.val) := rfl

lemma restore (Φ : B h z (n+2)) (x : V) :
    cut h (n+1) x Φ.val = (O.read x _ Φ).val + O.pad n (O.jump x n Φ) := by
  rw [O.read_val,O.strip_val]
  exact (sub_add_cancel _ _).symm

end Off
end Mixed


namespace Mixed
variable {E : Axes z} {o : V}

def backCut (h : TwoQuditOp 3) (z : V) (n : ℕ) (i : Fin 3) :
    B h z (n+2) →ₗ[ℂ] B h z (n+1) :=
  ((dropLast h (n+1) i).domRestrict (D h (n+2) z)).codRestrict (D h (n+1) z)
    fun Φ => (D_slices _ _ _ _).mp Φ.property i

lemma back_val (Φ : B h z (n+2)) (i : Fin 3) :
    (backCut h z n i Φ).val = dropLast h (n+1) i Φ.val := rfl

lemma back_ext {Φ Ψ : B h z (n+2)} (he : ∀ i, backCut h z n i Φ = backCut h z n i Ψ) :
    Φ = Ψ :=
  Subtype.ext (eq_of_drop_eq fun i => congrArg Subtype.val (he i))

lemma back_row (Φ : B h z (n+3)) (j : Fin 3 × Fin 3) :
    ∑ p : Fin 3 × Fin 3, h j p • backCut h z n p.1 (backCut h z (n+1) p.2 Φ) = 0 := by
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,back_val,Submodule.coe_zero]
  exact last_row Φ.val j

lemma glue (f : Fin 3 → B h z (n+2))
    (hf : ∀ j, ∑ p : Fin 3 × Fin 3, h j p • backCut h z n p.1 (f p.2) = 0) :
    ∃ Φ : B h z (n+3), ∀ i, backCut h z (n+1) i Φ = f i := by
  let g := fun i => (f i).val
  have hm : assemble g ∈ GroundSpace1DOpenQ h (n+3) := by
    apply assemble_gs
    intro j
    have hh := congrArg Subtype.val (hf j)
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,back_val,Submodule.coe_zero] at hh
    exact hh
  let Φ : GS h (n+3) := ⟨_,hm⟩
  have hd (i : Fin 3) : dropLast h (n+2) i Φ = (f i).val := assemble_drop _ hm i
  have hs : Φ ∈ D h (n+3) z := (D_slices _ _ _ _).mpr fun i => by
    rw [hd]
    exact (f i).property
  exact ⟨⟨_,hs⟩,fun i => Subtype.ext (hd i)⟩

namespace Off
variable (O : Off h z o)
include O

lemma pad_last (Φ : B h z (n+2)) (i : Fin 3) :
    dropLast h (n+2) i (O.pad (n+2) Φ) = O.pad (n+1) (backCut h z n i Φ) := by
  apply Subtype.ext
  funext t
  change prepend o Φ.val.val (Fin.snoc t i) = prepend o (QEnd.back Φ.val.val i) t
  have ht : t = Fin.cons (t 0) (Fin.tail t) := (Fin.cons_self_tail t).symm
  conv_lhs => rw [ht,snoc_cons,prepend_cons]
  rfl

lemma strip_last (Φ : GS h (n+3)) (i : Fin 3) :
    O.strip (n+2) (dropLast h (n+2) i Φ) = backCut h z (n+1) i (O.strip (n+3) Φ) := by
  apply Subtype.ext
  rw [back_val,O.strip_val,O.strip_val,map_sub,O.pad_last]
  have he : O.takeZ (n+1) (dropLast h (n+2) i Φ) =
      backCut h z n i (O.takeZ (n+2) Φ) := Subtype.ext (cut_dropLast _ _ _ _ _)
  rw [he]

lemma read_last (Φ : B h z (n+4)) (x : V) (i : Fin 3) :
    O.read x (n+2) (backCut h z (n+2) i Φ) =
      backCut h z (n+1) i (O.read x (n+3) Φ) := by
  rw [O.read_val,O.read_val,back_val,cut_dropLast,O.strip_last]

lemma keep_inj (hn : 2 ≤ n) (hi : Function.Injective (O.read x n)) (hm : n ≤ m) :
    Function.Injective (O.read x m) := by
  induction m,hm using Nat.le_induction with
  | base => exact hi
  | succ m hl ih =>
    obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
    intro Φ Ψ he
    apply back_ext
    intro i
    apply ih
    rw [O.read_last,O.read_last,he]

lemma lift (hi : Function.Injective (O.read x (n+2))) (hs : Function.Surjective (O.read x (n+3))) :
    Function.Surjective (O.read x (n+4)) := by
  intro Φ
  choose f hf using fun i => hs (backCut h z (n+2) i Φ)
  have ht (j : Fin 3 × Fin 3) :
      ∑ p : Fin 3 × Fin 3, h j p • backCut h z (n+2) p.1 (f p.2) = 0 := by
    apply hi
    simp only [map_sum,map_smul,O.read_last,hf,map_zero]
    exact back_row Φ j
  obtain ⟨Ψ,hΨ⟩ := glue f ht
  refine ⟨Ψ,back_ext ?_⟩
  intro i
  rw [← O.read_last,hΨ,hf]

lemma stop (x : V) (n : ℕ) (hi : Function.Injective (O.read x (n+2)))
    (hs : Function.Surjective (O.read x (n+3))) : size h z (n+3) = 0 := by
  have ht (k : ℕ) (hk : n+3 ≤ k) : Function.Surjective (O.read x k) := by
    induction k,hk using Nat.le_induction with
    | base => exact hs
    | succ k hk ih =>
      obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
      exact O.lift (O.keep_inj (by omega) hi (by omega)) ih
  have he (k : ℕ) (hk : n+3 ≤ k) : size h z (n+3) ≤ size h z k := by
    induction k,hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (LinearMap.finrank_le_finrank_of_surjective (ht _ hk))
  obtain ⟨N,hN⟩ := not_forall.mp O.sq.base.finite
  have h₀ := hilb_mono_zero (hilb_zero.mpr hN) (by omega : N ≤ N+n+3)
  rw [O.split_dim (N+n+2)] at h₀
  exact Nat.eq_zero_of_le_zero ((he (N+n+3) (by omega)).trans (Nat.le_of_add_right_le h₀.le))

omit O in
lemma onto_of_eq (f : B h z n →ₗ[ℂ] B h z m) (hi : Function.Injective f)
    (he : size h z n = size h z m) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [LinearMap.finrank_range_of_inj hi]
  exact he

lemma drop_from (hi : Function.Injective (O.read x (n+2)))
    (hp : 0 < size h z (n+3)) : size h z (n+4) < size h z (n+3) := by
  have hi' : Function.Injective (O.read x (n+3)) :=
    O.keep_inj (x := x) (n := n+2) (m := n+3) (by omega) hi (Nat.le_succ _)
  have hh : size h z (n+4) ≤ size h z (n+3) :=
    LinearMap.finrank_le_finrank_of_injective hi'
  refine lt_of_le_of_ne hh fun he => ?_
  have htop := onto_of_eq (O.read x (n+3)) hi' he
  exact (Nat.ne_of_gt hp) (O.stop x n hi htop)

lemma drop (hm : 2 ≤ m) (hi : Function.Injective (O.read x m)) (hn : m < n)
    (hp : 0 < size h z n) : size h z (n+1) < size h z n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  have ht := O.keep_inj (x := x) (n := m) (m := k+2) hm hi (by omega)
  exact O.drop_from (x := x) (n := k) ht hp

lemma four : size h z 4 = 8 := by
  have h₁ := O.split_dim 2
  have h₂ := O.split_dim 3
  have he : size h z 2 = 4 := O.sq.D2
  simp only [Nat.reduceAdd,O.sq.g3,O.sq.bounds.g4] at h₁ h₂
  omega

lemma distant (n : ℕ) : ∃ m, n ≤ m ∧ size h z m = 0 := by
  obtain ⟨N,hN⟩ := not_forall.mp O.sq.base.finite
  have h₀ := hilb_mono_zero (hilb_zero.mpr hN) (by omega : N ≤ N+n+1)
  rw [O.split_dim] at h₀
  exact ⟨N+n+1,by omega,by omega⟩

lemma smaller (hn : 2 ≤ n) (hi : Function.Injective (O.read x n)) (hm : n ≤ m) :
    size h z (m+1) ≤ size h z m :=
  LinearMap.finrank_le_finrank_of_injective (O.keep_inj hn hi hm)

lemma pairs_until (hn : Function.Injective (O.read x 6)) (h₇ : size h z 7 ≤ 10)
    (he : ∀ n, 7 ≤ n → Even (size h z n)) :
    ¬ IsFF1DOpenQ h 14 := by
  have hd (k : ℕ) (hk : 7 ≤ k) :
      size h z (k+1) + 2 ≤ size h z k ∨ size h z k = 0 := by
    by_cases hx : 0 < size h z k
    · have hl := O.drop (by decide) hn (by omega : 6 < k) hx
      obtain ⟨a,ha⟩ := he k hk
      obtain ⟨b,hb⟩ := he (k+1) (by omega)
      left
      omega
    right
    omega
  have h₈ := hd 7 (by decide)
  have h₉ := hd 8 (by decide)
  have h₁₀ := hd 9 (by decide)
  have h₁₁ := hd 10 (by decide)
  have h₁₂ := hd 11 (by decide)
  have h₁₃ := hd 12 (by decide)
  have h₁₄ := O.smaller (by decide) hn (by decide : 6 ≤ 13)
  have he₈ := O.smaller (by decide) hn (by decide : 6 ≤ 7)
  have he₉ := O.smaller (by decide) hn (by decide : 6 ≤ 8)
  have he₁₀ := O.smaller (by decide) hn (by decide : 6 ≤ 9)
  have he₁₁ := O.smaller (by decide) hn (by decide : 6 ≤ 10)
  have he₁₂ := O.smaller (by decide) hn (by decide : 6 ≤ 11)
  have he₁₃ := O.smaller (by decide) hn (by decide : 6 ≤ 12)
  apply hilb_zero.mp
  rw [O.split_dim 13]
  simp only [Nat.reduceAdd] at *
  omega

end Off
end Mixed


namespace Mixed

lemma size_zero : size h z n = 0 ↔ ∀ Φ : B h z n, Φ = 0 := by
  constructor
  · intro he Φ
    have hb : D h n z = ⊥ := Submodule.finrank_eq_zero.mp he
    obtain ⟨Φ,hΦ⟩ := Φ
    rw [hb,Submodule.mem_bot] at hΦ
    exact Subtype.ext hΦ
  intro he
  have hb : D h n z = ⊥ := by
    apply eq_bot_iff.mpr
    intro Φ hΦ
    exact congrArg Subtype.val (he ⟨Φ,hΦ⟩)
  exact Submodule.finrank_eq_zero.mpr hb

lemma next_zero (hz : size h z (n+1) = 0) : size h z (n+2) = 0 := by
  apply size_zero.mpr
  intro Φ
  apply back_ext
  intro i
  rw [map_zero]
  exact size_zero.mp hz _

lemma later_zero (hn : 1 ≤ n) (hz : size h z n = 0) (hm : n ≤ m) : size h z m = 0 := by
  induction m,hm using Nat.le_induction with
  | base => exact hz
  | succ m hl ih =>
    obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
    exact next_zero ih

lemma Off.cutoff {o : V} (O : Off h z o) (hn : 1 ≤ n) (hm : n ≤ 13) (hz : size h z n = 0) :
    ¬ IsFF1DOpenQ h 14 := by
  apply hilb_zero.mp
  rw [O.split_dim 13,later_zero hn hz hm,later_zero hn hz (by omega : n ≤ 13+1)]

end Mixed

end
end G10
end QR3
end PU2
