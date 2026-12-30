module

public import PU2.QutritRank4CommutingCuts

@[expose] public section


/-!
# A concrete word algebra for homogeneous identities

Work on the product of the canonical ground spaces. The action of a
letter in degree n reads the coordinate at n+1 and contracts its first
letter. Opposite multiplication puts the letters in their written order.
The two-letter evaluation tests are consequently valid in every degree.

A list of normal words covers degree n if vanishing of their actions at
an arbitrary starting coordinate forces the original coordinate n places
later to vanish. Covers extend on either side and give dimension bounds
without any assumptions of independence or confluence.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
open scoped Matrix BigOperators
noncomputable section

abbrev Series (h : TwoQuditOp 3) := ∀ n, GS h n
abbrev WAlg (h : TwoQuditOp 3) := (Module.End ℂ (Series h))ᵐᵒᵖ

variable {h : TwoQuditOp 3} {x y z : V} {n m k l : ℕ}

def action (h : TwoQuditOp 3) (x : V) : Module.End ℂ (Series h) where
  toFun ψ n := cut h n x (ψ (n+1))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c ψ := funext fun n => map_smul (cut h n x) c (ψ (n+1))

def gen (h : TwoQuditOp 3) : V →ₗ[ℂ] WAlg h where
  toFun x := MulOpposite.op (action h x)
  map_add' x y := congrArg MulOpposite.op
    (show action h (x+y) = action h x + action h y by
      apply LinearMap.ext
      intro ψ
      exact funext fun n => cut_add (h := h) (n := n) (ψ (n+1)) x y)
  map_smul' c x := congrArg MulOpposite.op
    (show action h (c • x) = c • action h x by
      apply LinearMap.ext
      intro ψ
      exact funext fun n => cut_smul (h := h) (n := n) (ψ (n+1)) c x)

def readAt (ψ : Series h) (m : ℕ) : WAlg h →ₗ[ℂ] GS h m where
  toFun F := F.unop ψ m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coeffAt (ψ : Series h) (m : ℕ) (s : Fin m → Fin 3) : WAlg h →ₗ[ℂ] ℂ where
  toFun F := (readAt ψ m F).val s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma read_prod (ψ : Series h) (m : ℕ) (A B : WAlg h) :
    readAt ψ m (A*B) = readAt (A.unop ψ) m B := rfl

lemma read_append (ψ : Series h) (m : ℕ) (A : WAlg h) (x : V) :
    readAt ψ m (A * gen h x) = cut h m x (readAt ψ (m+1) A) := rfl

lemma read_gen (ψ : Series h) (m : ℕ) (x : V) :
    readAt ψ m (gen h x) = cut h m x (ψ (m+1)) := rfl

lemma read_one (ψ : Series h) (m : ℕ) : readAt ψ m 1 = ψ m := rfl

lemma coeff_pair (ψ : Series h) (m : ℕ) (s : Fin m → Fin 3) (x y : V) :
    coeffAt ψ m s (gen h x * gen h y) = val₂ (firstPair (ψ (m+2)).val s) x y := rfl

lemma coeff_ext {A B : WAlg h} (he : ∀ (ψ : Series h) (m : ℕ) (s : Fin m → Fin 3),
    coeffAt ψ m s A = coeffAt ψ m s B) : A = B := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro ψ
  funext m
  exact Subtype.ext (funext (he ψ m))

lemma Comm.mul (hc : Comm h x y) : gen h x * gen h y = gen h y * gen h x := by
  apply coeff_ext
  intro ψ m s
  rw [coeff_pair,coeff_pair]
  exact hc _ (firstPair_mem (ψ (m+2)).property s)

lemma mul_zero_of_vanish (hv : Vanishes h x y) : gen h x * gen h y = 0 := by
  apply coeff_ext
  intro ψ m s
  rw [coeff_pair,map_zero]
  exact hv.first _ (firstPair_mem (ψ (m+2)).property s)

def singleton (h : TwoQuditOp 3) (n : ℕ) : GS h n →ₗ[ℂ] Series h :=
  LinearMap.single ℂ (fun n => GS h n) n

lemma singleton_at (Φ : GS h n) : singleton h n Φ n = Φ := by
  simp [singleton]

lemma read_gen_zero {Φ : GS h (n+1)} (he : ∀ x, cut h n x Φ = 0) : Φ = 0 := by
  apply Subtype.ext
  funext t
  have hh := congrFun (congrArg Subtype.val (he (Pi.single (t 0) 1))) (Fin.tail t)
  simp [cut_apply,Pi.single_apply,Fin.cons_self_tail] at hh
  exact hh

/-- Vanishing tested on a generating list at arbitrary output degree. -/
def Covers (h : TwoQuditOp 3) (n : ℕ) {k : ℕ} (v : Fin k → WAlg h) : Prop :=
  ∀ (ψ : Series h) (m : ℕ), (∀ i, readAt ψ m (v i) = 0) → ψ (m+n) = 0

variable {v : Fin k → WAlg h} {w : Fin l → WAlg h}

lemma Covers.zero (h : TwoQuditOp 3) : Covers h 0 ![1] :=
  fun _ _ he => he 0

lemma Covers.replace (hv : Covers h n v)
    (hr : ∀ f : WAlg h →ₗ[ℂ] ℂ, (∀ i, f (w i) = 0) → ∀ i, f (v i) = 0) :
    Covers h n w := by
  intro ψ m he
  apply hv ψ m
  intro i
  apply Subtype.ext
  funext s
  exact hr (coeffAt ψ m s) (fun j => congrFun (congrArg Subtype.val (he j)) s) i

lemma Covers.left (hv : Covers h n v)
    (hr : ∀ f : WAlg h →ₗ[ℂ] ℂ, (∀ i, f (w i) = 0) →
      ∀ i x, f (gen h x * v i) = 0) :
    Covers h (n+1) w := by
  intro ψ m he
  apply read_gen_zero
  intro x
  change (gen h x).unop ψ (m+n) = 0
  apply hv _ m
  intro i
  apply Subtype.ext
  funext s
  exact hr (coeffAt ψ m s) (fun j => congrFun (congrArg Subtype.val (he j)) s) i x

lemma Covers.right (hv : Covers h n v)
    (hr : ∀ f : WAlg h →ₗ[ℂ] ℂ, (∀ i, f (w i) = 0) →
      ∀ i x, f (v i * gen h x) = 0) :
    Covers h (n+1) w := by
  intro ψ m he
  rw [show m + (n+1) = (m+1)+n by omega]
  apply hv _ (m+1)
  intro i
  apply read_gen_zero
  intro x
  rw [← read_append]
  apply Subtype.ext
  funext s
  exact hr (coeffAt ψ m s) (fun j => congrFun (congrArg Subtype.val (he j)) s) i x

lemma Covers.left_three (hv : Covers h n v) (e : Frame)
    (hr : ∀ f : WAlg h →ₗ[ℂ] ℂ, (∀ i, f (w i) = 0) →
      ∀ i, f (gen h e.a * v i) = 0 ∧ f (gen h e.b * v i) = 0 ∧ f (gen h e.c * v i) = 0) :
    Covers h (n+1) w := by
  apply hv.left
  intro f hf i x
  obtain ⟨a,b,c,rfl⟩ := e.expansion x
  obtain ⟨h₁,h₂,h₃⟩ := hr f hf i
  simp only [map_add,map_smul,add_mul,smul_mul_assoc,h₁,h₂,h₃,smul_zero,add_zero]

lemma Covers.right_three (hv : Covers h n v) (e : Frame)
    (hr : ∀ f : WAlg h →ₗ[ℂ] ℂ, (∀ i, f (w i) = 0) →
      ∀ i, f (v i * gen h e.a) = 0 ∧ f (v i * gen h e.b) = 0 ∧ f (v i * gen h e.c) = 0) :
    Covers h (n+1) w := by
  apply hv.right
  intro f hf i x
  obtain ⟨a,b,c,rfl⟩ := e.expansion x
  obtain ⟨h₁,h₂,h₃⟩ := hr f hf i
  simp only [map_add,map_smul,mul_add,mul_smul_comm,h₁,h₂,h₃,smul_zero,add_zero]

lemma Covers.one (h : TwoQuditOp 3) (e : Frame) :
    Covers h 1 ![gen h e.a,gen h e.b,gen h e.c] := by
  apply (Covers.zero h).left_three e
  intro f hf i
  fin_cases i
  change f (gen h e.a * 1) = 0 ∧ f (gen h e.b * 1) = 0 ∧ f (gen h e.c * 1) = 0
  rw [mul_one,mul_one,mul_one]
  exact ⟨hf 0,hf 1,hf 2⟩

/-- The value of a homogeneous operator on a length-n vector. -/
def evaluate (h : TwoQuditOp 3) (n : ℕ) (A : WAlg h) : GS h n →ₗ[ℂ] ℂ where
  toFun Φ := coeffAt (singleton h n Φ) 0 ![] A
  map_add' u v := by
    rw [map_add]
    change (A.unop (_ + _) 0).val ![] = _
    rw [map_add]
    rfl
  map_smul' c v := by
    rw [map_smul]
    change (A.unop (c • _) 0).val ![] = _
    rw [map_smul]
    rfl

def coordinates (n : ℕ) (v : Fin k → WAlg h) : GS h n →ₗ[ℂ] Qudit k :=
  LinearMap.pi fun i => evaluate h n (v i)

lemma coordinates_apply (Φ : GS h n) (i : Fin k) :
    coordinates n v Φ i = coeffAt (singleton h n Φ) 0 ![] (v i) := rfl

lemma Covers.injective (hv : Covers h n v) : Function.Injective (coordinates n v) := by
  rw [injective_iff_map_eq_zero]
  intro Φ he
  have hh : ∀ i, readAt (singleton h n Φ) 0 (v i) = 0 := by
    intro i
    apply Subtype.ext
    funext t
    rw [Subsingleton.elim t ![]]
    exact congrFun he i
  have hz := hv (singleton h n Φ) 0 hh
  rw [zero_add,singleton_at] at hz
  exact hz

theorem Covers.bound (hv : Covers h n v) :
    Module.finrank ℂ (GroundSpace1DOpenQ h n) ≤ k := by
  have he := LinearMap.finrank_range_of_inj hv.injective
  have hl := Submodule.finrank_le (LinearMap.range (coordinates n v))
  rwa [he,Module.finrank_fin_fun] at hl

lemma Covers.surjective (hv : Covers h n v)
    (hk : k ≤ Module.finrank ℂ (GroundSpace1DOpenQ h n)) :
    Function.Surjective (coordinates n v) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hv.injective,Module.finrank_fin_fun]
  exact le_antisymm hv.bound hk

lemma Covers.dual (hv : Covers h n v)
    (hk : k ≤ Module.finrank ℂ (GroundSpace1DOpenQ h n)) (q : Qudit k) :
    ∃ f : WAlg h →ₗ[ℂ] ℂ, ∀ i, f (v i) = q i := by
  obtain ⟨Φ,hΦ⟩ := hv.surjective hk q
  exact ⟨coeffAt (singleton h n Φ) 0 ![],fun i => congrFun hΦ i⟩

theorem Covers.independent (hv : Covers h n v)
    (hk : k ≤ Module.finrank ℂ (GroundSpace1DOpenQ h n)) :
    ∀ a : Qudit k, ∑ i, a i • v i = 0 → ∀ i, a i = 0 := by
  intro a ha j
  obtain ⟨f,hf⟩ := hv.dual hk (Pi.single j 1)
  have he := congrArg f ha
  simp [map_sum,hf,Pi.single_apply] at he
  exact he

lemma Covers.impossible (hv : Covers h n v) (hz : ∀ i, v i = 0) : ¬ IsFF1DOpenQ h n := by
  intro hf
  obtain ⟨ψ,hne,hψ⟩ := hf
  let Φ : GS h n := ⟨ψ,hψ⟩
  have he := hv (singleton h n Φ) 0 (fun i => by rw [hz i,map_zero])
  rw [zero_add,singleton_at] at he
  exact hne (congrArg Subtype.val he)

lemma Covers.kill (hv : Covers h n v)
    (he : ∀ f : WAlg h →ₗ[ℂ] ℂ, ∀ i, f (v i) = 0) : ¬ IsFF1DOpenQ h n := by
  apply hv.impossible
  intro i
  apply coeff_ext
  intro ψ m t
  rw [map_zero]
  exact he _ _

end
end QSkew
end PU2
