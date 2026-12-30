module

public import PU2.QutritRank3G10OffBinarySplit
public import PU2.QutritRank3G10OffBinaryNormal

@[expose] public section


/-!
# Dimension and recurrence tools for binary contractions

The pair of children determines its parent. A single contraction
whose kernel can be read inside a smaller subspace gives the
one-step estimate (82). Equal ranks of the two cubic tests give
evenness. All dimension identities below use actual linear maps.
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

section Linear
variable {U W T : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

lemma product_rank (A D : Submodule ℂ W) :
    finrank ℂ (A.prod D) = finrank ℂ A + finrank ℂ D := by
  let g : ↥(A.prod D) ≃ₗ[ℂ] (↥A × ↥D) :=
    { toFun := fun t => (⟨t.val.1,t.property.1⟩,⟨t.val.2,t.property.2⟩)
      invFun := fun t => ⟨(t.1.val,t.2.val),t.1.property,t.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [g.finrank_eq,Module.finrank_prod]

omit [FiniteDimensional ℂ U] in
lemma split_rank (x y : U →ₗ[ℂ] W) (A D : Submodule ℂ W)
    (hi : ∀ t, x t = 0 → y t = 0 → t = 0)
    (hp : ∀ a b, (∃ t, x t = a ∧ y t = b) ↔ a ∈ A ∧ b ∈ D) :
    finrank ℂ U = finrank ℂ A + finrank ℂ D := by
  have hr : LinearMap.range (x.prod y) = A.prod D := by
    ext ⟨a,b⟩
    change (∃ t, ((x t,y t) : W × W) = (a,b)) ↔ a ∈ A ∧ b ∈ D
    simp only [Prod.mk.injEq]
    exact hp a b
  have hin : Function.Injective (x.prod y) := by
    rw [injective_iff_map_eq_zero]
    exact fun t ht => hi t (congrArg Prod.fst ht) (congrArg Prod.snd ht)
  rw [← LinearMap.finrank_range_of_inj hin,hr,product_rank]

lemma rank_kernel_le (f : U →ₗ[ℂ] W) (g : U →ₗ[ℂ] T) (K : Submodule ℂ T)
    (hi : ∀ t, f t = 0 → g t = 0 → t = 0) (hm : ∀ t, f t = 0 → g t ∈ K) :
    finrank ℂ U ≤ finrank ℂ W + finrank ℂ K := by
  let e := (g.domRestrict (LinearMap.ker f)).codRestrict K
    (fun t => hm t.val (LinearMap.mem_ker.mp t.property))
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    exact Subtype.ext (hi _ (LinearMap.mem_ker.mp t.property) (congrArg Subtype.val ht))
  rw [← LinearMap.finrank_range_add_finrank_ker f]
  exact Nat.add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective he)

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ T] in
lemma kernel_size (f : U →ₗ[ℂ] W) (g : U →ₗ[ℂ] T) (K : Submodule ℂ T)
    (hi : ∀ t, f t = 0 → g t = 0 → t = 0)
    (hm : ∀ v, (∃ t, f t = 0 ∧ g t = v) ↔ v ∈ K) :
    finrank ℂ (LinearMap.ker f) = finrank ℂ K := by
  have hi' : Function.Injective (g.domRestrict (LinearMap.ker f)) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    exact Subtype.ext (hi _ (LinearMap.mem_ker.mp t.property) ht)
  have he : LinearMap.range (g.domRestrict (LinearMap.ker f)) = K := by
    ext v
    rw [← hm]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,LinearMap.mem_ker.mp t.property,rfl⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,LinearMap.mem_ker.mpr ht⟩,rfl⟩
  rw [← LinearMap.finrank_range_of_inj hi',he]

omit [FiniteDimensional ℂ W] in
lemma same_nullity (f g : U →ₗ[ℂ] W) (he : LinearMap.range f = LinearMap.range g) :
    finrank ℂ (LinearMap.ker f) = finrank ℂ (LinearMap.ker g) := by
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hg := LinearMap.finrank_range_add_finrank_ker g
  rw [he] at hf
  exact Nat.add_left_cancel (hf.trans hg.symm)

omit [FiniteDimensional ℂ U] in
lemma line_inj (A : Submodule ℂ U) (f : U →ₗ[ℂ] W) (K : Submodule ℂ W)
    (hi : ∀ t ∈ A, f t = 0 → t = 0) (hm : ∀ t ∈ A, f t ∈ K) :
    finrank ℂ A ≤ finrank ℂ K := by
  let e := (f.domRestrict A).codRestrict K fun t => hm t.val t.property
  apply LinearMap.finrank_le_finrank_of_injective (f := e)
  rw [injective_iff_map_eq_zero]
  exact fun t ht => Subtype.ext (hi t.val t.property (congrArg Subtype.val ht))

omit [FiniteDimensional ℂ U] in
lemma common_le (A C : Submodule ℂ W) (x y : U →ₗ[ℂ] W) (K : Submodule ℂ U)
    (hi : ∀ t, x t = 0 → y t = 0 → t = 0)
    (he : ∀ t ∈ K, x t ∈ A ∧ y t ∈ C) :
    finrank ℂ K ≤ finrank ℂ A + finrank ℂ C := by
  rw [← product_rank]
  apply line_inj K (x.prod y)
  · exact fun t _ h => hi t (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact he

omit [FiniteDimensional ℂ U] in
lemma linear_eliminate {α β γ δ : ℂ} (hn : α*δ-β*γ ≠ 0) {u v : U}
    (h₁ : α • u + β • v = 0) (h₂ : γ • u + δ • v = 0) :
    u = 0 ∧ v = 0 := by
  have h₃ : (α*δ-β*γ) • u = 0 := by
    linear_combination (norm := module) δ • h₁ - β • h₂
  have h₄ : (α*δ-β*γ) • v = 0 := by
    linear_combination (norm := module) α • h₂ - γ • h₁
  exact ⟨(smul_eq_zero.mp h₃).resolve_left hn,(smul_eq_zero.mp h₄).resolve_left hn⟩

omit [FiniteDimensional ℂ U] in
lemma cancel {α : ℂ} (ha : α ≠ 0) {u : U} (he : α • u = 0) : u = 0 :=
  (smul_eq_zero.mp he).resolve_left ha

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
lemma range_sum (A D : U →ₗ[ℂ] W) (i j : ℂ) (hi : i ≠ 0) (hj : j ≠ 0)
    (hs : ∀ u v, ∃ t, A t = A u ∧ D t = D v) :
    LinearMap.range (i • A + j • D) = LinearMap.range A ⊔ LinearMap.range D := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨i • u,rfl⟩,_,⟨j • u,rfl⟩,by
      rw [map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]⟩
  intro w hw
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨t,ht,ht'⟩ := hs (i⁻¹ • u) (j⁻¹ • v)
  exact ⟨t,by rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,ht,ht',map_smul,
    map_smul,smul_inv_smul₀ hi,smul_inv_smul₀ hj]⟩

end Linear


/-- An exact pair of projected contractions in degrees zero and one,
with joint detection in every degree. -/
structure Node (h : TwoQuditOp 3) (z : V) (E : Axes z) where
  O : Off h z E.d
  detect : ∀ {n} (F : B h z (n+1)), O.read E.x _ F = 0 → O.read E.y _ F = 0 → F = 0
  first : ∀ F G : B h z 0, ∃ H : B h z 1, O.read E.x _ H = F ∧ O.read E.y _ H = G
  two : ∀ F G : B h z 1, ∃ H : B h z 2, O.read E.x _ H = F ∧ O.read E.y _ H = G
  start : ∃ F : B h z 0, F ≠ 0

namespace Node
variable (C : Node h z E)

abbrev X (C : Node h z E) (n : ℕ) := C.O.read E.x n
abbrev Y (C : Node h z E) (n : ℕ) := C.O.read E.y n

def joins (C : Node h z E) (F G : B h z n) :=
  ∃ Φ : B h z (n+1), C.X _ Φ = F ∧ C.Y _ Φ = G

lemma turn (C : Node h z E) : Node h z (Additional.turnAxes E) where
  O := C.O
  detect F hx hy := C.detect F hy hx
  first F G := by
    obtain ⟨Φ,hx,hy⟩ := C.first G F
    exact ⟨Φ,hy,hx⟩
  two F G := by
    obtain ⟨Φ,hx,hy⟩ := C.two G F
    exact ⟨Φ,hy,hx⟩
  start := C.start

lemma turn_joins (F G : B h z n) : C.turn.joins F G ↔ C.joins G F := by
  constructor
  · rintro ⟨Φ,hx,hy⟩
    exact ⟨Φ,hy,hx⟩
  rintro ⟨Φ,hx,hy⟩
  exact ⟨Φ,hy,hx⟩

lemma actual (F : B h z (n+1)) : C.joins (C.X _ F) (C.Y _ F) := ⟨F,rfl,rfl⟩

lemma pair_inj (F G : B h z (n+1)) (hx : C.X _ F = C.X _ G) (hy : C.Y _ F = C.Y _ G) :
    F = G := by
  apply sub_eq_zero.mp
  exact C.detect _ (by rw [map_sub,hx,sub_self]) (by rw [map_sub,hy,sub_self])

lemma size_pair {A D : Submodule ℂ (B h z n)}
    (hp : ∀ F G, C.joins F G ↔ F ∈ A ∧ G ∈ D) :
    size h z (n+1) = finrank ℂ A + finrank ℂ D :=
  split_rank _ _ A D C.detect hp

lemma read_line (F : B h z (n+1)) (a b : ℂ) :
    C.O.read (a • E.x + b • E.y) n F = a • C.X n F + b • C.Y n F := by
  rw [C.O.read_val,cut_add,QSkew.cut_smul,QSkew.cut_smul,map_add,map_smul,map_smul]
  rfl

lemma read_sum (F : B h z (n+1)) :
    C.O.read (E.x+E.y) n F = C.X n F + C.Y n F := by
  rw [C.O.read_val,cut_add,map_add]
  rfl

lemma forcing_le (x : V) (K : Submodule ℂ (B h z n))
    (hd : ∀ F : B h z (n+1), C.O.read x _ F = 0 → C.Y n F = 0 → F = 0)
    (he : ∀ F : B h z (n+1), C.O.read x _ F = 0 → C.Y n F ∈ K) :
    size h z (n+1) ≤ size h z n + finrank ℂ K :=
  rank_kernel_le (C.O.read x n) (C.Y n) K hd he

lemma sum_detect (F : B h z (n+1)) (he : C.O.read (E.x+E.y) _ F = 0) (hy : C.Y _ F = 0) :
    F = 0 := by
  rw [C.read_sum,hy,add_zero] at he
  exact C.detect F he hy

lemma sum_inject (he : ∀ F : B h z (n+1), C.O.read (E.x+E.y) _ F = 0 → C.Y n F = 0) :
    Function.Injective (C.O.read (E.x+E.y) n) := by
  rw [injective_iff_map_eq_zero]
  exact fun F hx => C.sum_detect F hx (he F hx)

lemma even_chain {x : V}
    (hi : Function.Injective (C.O.read x 6))
    (h₅ : size h z 5 ≤ size h z 4 + 1) (h₆ : size h z 6 ≤ size h z 5 + 1)
    (he : ∀ n, 7 ≤ n → Even (size h z n)) :
    ¬ IsFF1DOpenQ h 14 := by
  have h₄ := C.O.four
  have h₇ : size h z 7 ≤ size h z 6 := LinearMap.finrank_le_finrank_of_injective hi
  exact C.O.pairs_until hi (by omega) he

lemma first_X : ∃ F : B h z 1, F ≠ 0 ∧ C.Y 0 F = 0 := by
  obtain ⟨A,ha⟩ := C.start
  obtain ⟨F,hx,hy⟩ := C.first A 0
  exact ⟨F,fun he => ha (by rw [← hx,he,map_zero]),hy⟩

lemma two_X : ∃ F : B h z 2, F ≠ 0 ∧ C.Y 1 F = 0 := by
  obtain ⟨A,ha,_⟩ := C.first_X
  obtain ⟨F,hx,hy⟩ := C.two A 0
  exact ⟨F,fun he => ha (by rw [← hx,he,map_zero]),hy⟩

lemma no_constant
    (he : ∀ n, ∀ F : B h z (n+2), C.Y _ F = 0 → C.joins F 0) : False := by
  have hh (n : ℕ) : ∃ F : B h z (n+2), F ≠ 0 ∧ C.Y _ F = 0 := by
    induction n with
    | zero => exact C.two_X
    | succ n ih =>
      obtain ⟨F,hn,hy⟩ := ih
      obtain ⟨G,hx,hg⟩ := he n F hy
      exact ⟨G,fun h₀ => hn (by rw [← hx,h₀,map_zero]),hg⟩
  obtain ⟨m,hm,hm'⟩ := C.O.distant 2
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨F,hn,_⟩ := hh n
  exact hn (size_zero.mp hm' F)

end Node


/- A finite list of allowed pair kernels. A transition into a given
sequence gives extension of arbitrary solutions in the other sequence. -/
namespace TwoPaths

def Stops (a : ℕ → ℕ) : Prop := ∃ k, ∀ n, k ≤ n → a n = 0
def Extend (a b : ℕ → ℕ) : Prop :=
  ∀ n, 2 ≤ n → 0 < a n → ∃ m, n < m ∧ 0 < b m

def Ends (a : ℕ → ℕ) : Prop := ∀ n, 4 ≤ n → a n = 0

def Next (a b : ℕ → ℕ) : Prop :=
  ∀ n, 4 ≤ n → 0 < a n →
    (Extend a a ∨ Extend b a ∧ (a n ≤ b (n-1) ∨ a n ≤ b (n-2)))

structure FinitePath (a : ℕ → ℕ) : Prop where
  small : a 2 ≤ 1
  third : a 3 ≤ 1
  finite : Stops a

variable {a b : ℕ → ℕ}

lemma no_self (h : Stops a) (he : Extend a a) (hn : 2 ≤ n) (ha : 0 < a n) : False := by
  have ht (k : ℕ) : ∃ m, k ≤ m ∧ 2 ≤ m ∧ 0 < a m := by
    induction k with
    | zero => exact ⟨n,by omega,hn,ha⟩
    | succ k ih =>
      obtain ⟨m,hm,h₂,h₀⟩ := ih
      obtain ⟨j,hj,hj'⟩ := he m h₂ h₀
      exact ⟨j,by omega,by omega,hj'⟩
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm,_,h₀⟩ := ht k
  exact Nat.ne_of_gt h₀ (hk _ hm)

lemma Extend.comp (hab : Extend a b) (hba : Extend b a) : Extend a a := by
  intro n hn ha
  obtain ⟨m,hm,hm'⟩ := hab n hn ha
  obtain ⟨k,hk,hk'⟩ := hba m (by omega) hm'
  exact ⟨k,by omega,hk'⟩

lemma starts_or_ends (h : FinitePath a) (ha : Next a b) : Ends a ∨ Extend b a := by
  by_cases he : Ends a
  · exact Or.inl he
  unfold Ends at he
  push Not at he
  obtain ⟨n,hn,hn'⟩ := he
  have ht := ha n hn (Nat.pos_of_ne_zero hn')
  exact Or.inr (ht.resolve_left (fun hs => no_self h.finite hs (by omega) (Nat.pos_of_ne_zero hn'))).1

lemma one_end (f : FinitePath a) (g : FinitePath b) (ha : Next a b) (hb : Next b a) :
    Ends a ∨ Ends b := by
  rcases starts_or_ends f ha with he|h₁
  · exact .inl he
  rcases starts_or_ends g hb with he|h₂
  · exact .inr he
  left
  intro n hn
  by_contra! ht
  exact no_self f.finite (h₂.comp h₁) (by omega) (Nat.pos_of_ne_zero ht)

lemma end_bound (f : FinitePath a) (g : FinitePath b) (ha : Next a b) (he : Ends b)
    (n : ℕ) (hn : 4 ≤ n) : a n ≤ 1 ∧ (6 ≤ n → a n = 0) := by
  by_cases ht : 0 < a n
  · obtain ⟨_,hh⟩ := (ha n hn ht).resolve_left (fun hs => no_self f.finite hs (by omega) ht)
    have hh' (k : ℕ) (hk : 2 ≤ k) : b k ≤ 1 := by
      rcases eq_or_lt_of_le hk with rfl|hl
      · exact g.small
      by_cases hx : k = 3
      · rw [hx]; exact g.third
      rw [he k (by omega)]
      decide
    constructor
    · exact hh.elim (fun hx => hx.trans (hh' _ (by omega))) (fun hx => hx.trans (hh' _ (by omega)))
    intro h₆
    rw [he (n-1) (by omega),he (n-2) (by omega)] at hh
    omega
  omega

lemma bounds (f : FinitePath a) (g : FinitePath b) (ha : Next a b) (hb : Next b a) :
    a 4 + b 4 ≤ 1 ∧ a 5 + b 5 ≤ 1 ∧ a 6 + b 6 = 0 := by
  rcases one_end f g ha hb with he|he
  · rw [he 4 (by decide),he 5 (by decide),he 6 (by decide),zero_add,zero_add,zero_add]
    exact ⟨(end_bound g f hb he 4 (by decide)).1,(end_bound g f hb he 5 (by decide)).1,
      (end_bound g f hb he 6 (by decide)).2 le_rfl⟩
  rw [he 4 (by decide),he 5 (by decide),he 6 (by decide),add_zero,add_zero,add_zero]
  exact ⟨(end_bound f g ha he 4 (by decide)).1,(end_bound f g ha he 5 (by decide)).1,
    (end_bound f g ha he 6 (by decide)).2 le_rfl⟩

end TwoPaths
end Mixed


namespace Mixed

lemma size_zero_site (h : TwoQuditOp 3) (z : V) : size h z 0 = 1 := by
  have ht : finrank ℂ ↥(⊤ : Submodule ℂ (GS h 0)) = 1 := by rw [finrank_top,QCert.degree_zero]
  exact ht

lemma stops_sub {o : V} (O : Off h z o) {a : ℕ → ℕ}
    (he : ∀ n, 2 ≤ n → a n ≤ size h z (n-1)) : TwoPaths.Stops a := by
  obtain ⟨m,hm,h₀⟩ := O.distant 1
  refine ⟨m+1,?_⟩
  intro n hn
  exact Nat.eq_zero_of_le_zero ((he n (by omega)).trans (later_zero hm h₀ (by omega : m ≤ n-1)).le)

lemma positive_sub {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (I : Submodule ℂ U) : 0 < finrank ℂ I ↔ ∃ u ∈ I, u ≠ 0 := by
  constructor
  · intro hi
    exact Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp hi)
  rintro ⟨u,hu,hn⟩
  apply Submodule.one_le_finrank_iff.mpr
  intro hh
  rw [hh,Submodule.mem_bot] at hu
  exact hn hu

end Mixed

end
end G10
end QR3
end PU2
