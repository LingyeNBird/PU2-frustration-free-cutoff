module

public import PU2.QutritRank4ConicCharts

@[expose] public section


/-!
# Seven consecutive allowed products imply arbitrary length

Interpolation on the two common charts gives all edges between corresponding
conic points. Interpolation on the six internal vertices puts every target
back on the source conic. Both interpolations include the pole.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix Polynomial
open Matrix QBoundary

noncomputable section

section Tensors

variable {d : ℕ}

lemma tensor_add_left (x y z : Qudit d) :
    tensorVecQ (x+y) z = tensorVecQ x z + tensorVecQ y z := by
  ext p
  simp [tensorVecQ,add_mul]

lemma tensor_add_right (x y z : Qudit d) :
    tensorVecQ x (y+z) = tensorVecQ x y + tensorVecQ x z := by
  ext p
  simp [tensorVecQ,mul_add]

lemma tensor_scale_left (a : ℂ) (x y : Qudit d) :
    tensorVecQ (a • x) y = a • tensorVecQ x y := by
  ext p
  simp [tensorVecQ,mul_assoc]

lemma tensor_scale_right (a : ℂ) (x y : Qudit d) :
    tensorVecQ x (a • y) = a • tensorVecQ x y := by
  ext p
  simp [tensorVecQ,mul_left_comm]

lemma tensor_scale_mem {K : Submodule ℂ (TwoQudit d)} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y : Qudit d} :
    tensorVecQ (a • x) (b • y) ∈ K ↔ tensorVecQ x y ∈ K := by
  rw [tensor_scale_left,tensor_scale_right,K.smul_mem_iff ha,K.smul_mem_iff hb]

/-- Tensoring as a curried linear map. -/
def tensorLm (d : ℕ) : Qudit d →ₗ[ℂ] Qudit d →ₗ[ℂ] TwoQudit d where
  toFun x :=
    { toFun := tensorVecQ x
      map_add' := tensor_add_right x
      map_smul' := fun c y => tensor_scale_right c x y }
  map_add' a b := by
    apply LinearMap.ext
    intro x
    exact tensor_add_left a b x
  map_smul' a b := by
    apply LinearMap.ext
    intro x
    exact tensor_scale_left a b x

/-- The row form of a two-site test, with separate changes of basis. -/
def testForm (r : TwoQudit d) (E F : Qudit d →ₗ[ℂ] Qudit d) :
    Qudit d →ₗ[ℂ] Qudit d →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => r ⬝ᵥ tensorVecQ (E x) (F y)
      map_add' := by
        intro a b
        rw [map_add,tensor_add_right,dotProduct_add]
      map_smul' := by
        intro a b
        rw [map_smul,tensor_scale_right,dotProduct_smul]
        rfl }
  map_add' a b := by
    apply LinearMap.ext
    intro y
    change r ⬝ᵥ tensorVecQ (E (a+b)) (F y) = _ + _
    rw [map_add,tensor_add_left,dotProduct_add]
    rfl
  map_smul' a b := by
    apply LinearMap.ext
    intro y
    change r ⬝ᵥ tensorVecQ (E (a • b)) (F y) = a • _
    rw [map_smul,tensor_scale_left,dotProduct_smul]
    rfl

lemma testForm_apply (r : TwoQudit d) (E F : Qudit d →ₗ[ℂ] Qudit d) (x y : Qudit d) :
    testForm r E F x y = r ⬝ᵥ tensorVecQ (E x) (F y) := rfl

end Tensors

namespace Conic

abbrev Form := V →ₗ[ℂ] V →ₗ[ℂ] ℂ

def e (i : Fin 3) : V := Pi.single i 1

lemma chart_decompose (t : ℂ) : chart t = e 0 + t • e 1 + t^2 • e 2 := by
  ext i
  fin_cases i <;> simp [chart,e]

lemma pole_eq : pole = e 2 := by
  ext i
  fin_cases i <;> simp [pole,e]

open Polynomial

def quartic (B : Form) : ℂ[X] :=
  C (B (e 0) (e 0)) +
  C (B (e 0) (e 1) + B (e 1) (e 0)) * X +
  C (B (e 0) (e 2) + B (e 1) (e 1) + B (e 2) (e 0)) * X^2 +
  C (B (e 1) (e 2) + B (e 2) (e 1)) * X^3 +
  C (B (e 2) (e 2)) * X^4

lemma quartic_eval (B : Form) (t : ℂ) :
    (quartic B).eval t = B (chart t) (chart t) := by
  rw [chart_decompose]
  simp only [quartic,eval_add,eval_mul,eval_C,eval_X,eval_pow,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma quartic_pole (B : Form) : (quartic B).coeff 4 = B pole pole := by
  simp [quartic,pole_eq,-map_add]

lemma quartic_degree (B : Form) : (quartic B).natDegree ≤ 4 := by
  unfold quartic
  compute_degree!

/-- Five distinct parameter values force a bilinear form to vanish on the
entire diagonal of the conic, by a polynomial of degree at most four. -/
theorem interpolate {ι : Type} [Fintype ι] {t : ι → ℂ}
    (ht : Function.Injective t) (hc : 5 ≤ Fintype.card ι) (B : Form)
    (hz : ∀ i, B (chart (t i)) (chart (t i)) = 0) {x : V} (hx : quad x = 0) :
    B x x = 0 := by
  have hd := quartic_degree B
  have hf : quartic B = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht
    (fun i => (quartic_eval _ _).trans (hz i)) (by omega)
  rcases cases_of_quad hx with ⟨s,c,rfl⟩ | ⟨c,rfl⟩
  · rw [map_smul,map_smul,LinearMap.smul_apply,← quartic_eval,hf,eval_zero,
      smul_zero,smul_zero]
  · rw [map_smul,map_smul,LinearMap.smul_apply,← quartic_pole,hf,coeff_zero,
      smul_zero,smul_zero]

def pulledQuad (T : V →ₗ[ℂ] V) : Form where
  toFun x :=
    { toFun := fun y => T x 0 * T y 2 - T x 1 * T y 1
      map_add' := by
        intro a b
        simp only [map_add,Pi.add_apply]
        ring
      map_smul' := by
        intro a b
        simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change T (a+b) 0 * T x 2 - T (a+b) 1 * T x 1 =
      (T a 0 * T x 2 - T a 1 * T x 1) + (T b 0 * T x 2 - T b 1 * T x 1)
    simp only [map_add,Pi.add_apply]
    ring
  map_smul' a b := by
    apply LinearMap.ext
    intro x
    change T (a • b) 0 * T x 2 - T (a • b) 1 * T x 1 =
      a * (T b 0 * T x 2 - T b 1 * T x 1)
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    ring

lemma pulledQuad_diag (T : V →ₗ[ℂ] V) (x : V) : pulledQuad T x x = quad (T x) := by
  rw [quad,pow_two]
  rfl

lemma invariance {ι : Type} [Fintype ι] {t : ι → ℂ}
    (ht : Function.Injective t) (hc : 5 ≤ Fintype.card ι) (T : V →ₗ[ℂ] V)
    (hz : ∀ i, quad (T (chart (t i))) = 0) {x : V} (hx : quad x = 0) :
    quad (T x) = 0 := by
  rw [← pulledQuad_diag]
  exact interpolate ht hc _ (fun i => (pulledQuad_diag T _).trans (hz i)) hx

lemma whole_graph {h : TwoQuditOp 3} {ι : Type} [Fintype ι] {t : ι → ℂ}
    (ht : Function.Injective t) (hc : 5 ≤ Fintype.card ι)
    (E F : V →ₗ[ℂ] V)
    (hz : ∀ i, tensorVecQ (E (chart (t i))) (F (chart (t i))) ∈ opKerQ h)
    {x : V} (hx : quad x = 0) :
    tensorVecQ (E x) (F x) ∈ opKerQ h := by
  apply LinearMap.mem_ker.mpr
  funext j
  apply interpolate ht hc (testForm (h j) E F) _ hx
  intro i
  exact congrFun (LinearMap.mem_ker.mp (hz i)) j

/-- The target returns to the source conic, so edges can be iterated. -/
lemma ff_of_graph {h : TwoQuditOp 3} (E F : V ≃ₗ[ℂ] V)
    (hgraph : ∀ x, quad x = 0 → tensorVecQ (E x) (F x) ∈ opKerQ h)
    (hreturn : ∀ x, quad x = 0 → quad (E.symm (F x)) = 0) :
    ∀ L, IsFF1DOpenQ h L := by
  let S : Set V := {v | v ≠ 0 ∧ quad (E.symm v) = 0}
  apply ff_of_closed_vertices S _ (fun _ hv => hv.1)
  · intro v hv
    let x := E.symm v
    have hn : x ≠ 0 := fun he => hv.1 (E.symm.map_eq_zero_iff.mp he)
    have hq : quad x = 0 := hv.2
    refine ⟨F x,⟨fun he => hn (F.map_eq_zero_iff.mp he),hreturn x hq⟩,?_⟩
    have he : E x = v := E.apply_symm_apply _
    exact he ▸ hgraph x hq
  · refine ⟨E (chart 0),fun he => chart_ne _ (E.map_eq_zero_iff.mp he),?_⟩
    rw [E.symm_apply_apply,quad_chart]

end Conic

namespace Path
open Conic

variable {h : TwoQuditOp 3}

lemma chart_adj (p : Path h 8) {t : Weights} {E F : V ≃ₗ[ℂ] V}
    (hE : Param p.src t E) (hF : Param p.dst t F) (i : Fin 7) :
    tensorVecQ (E (chart (t i))) (F (chart (t i))) ∈ opKerQ h := by
  obtain ⟨a,ha,he⟩ := hE i
  obtain ⟨b,hb,hf⟩ := hF i
  have hp := p.adj i
  rw [he,hf,tensor_scale_mem ha hb] at hp
  exact hp

lemma chart_return (p : Path h 8) {t : Weights} {E F : V ≃ₗ[ℂ] V}
    (hE : Param p.src t E) (hF : Param p.dst t F) (i : Fin 6) :
    quad (E.symm (F (chart (t i.castSucc)))) = 0 := by
  obtain ⟨a,_,he⟩ := hE i.succ
  obtain ⟨b,hb,hf⟩ := hF i.castSucc
  have hp := p.step_eq i
  rw [he,hf] at hp
  have hu := congrArg (fun u => quad (E.symm u)) hp
  simp only [map_smul,E.symm_apply_apply,quad_smul,quad_chart,mul_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hb)

theorem ff_of_charts (p : Path h 8) {t : Weights} {E F : V ≃ₗ[ℂ] V}
    (ht : Function.Injective t) (hE : Param p.src t E) (hF : Param p.dst t F) :
    ∀ L, IsFF1DOpenQ h L := by
  apply ff_of_graph E F
  · intro x hx
    exact whole_graph ht (by simp) E.toLinearMap F.toLinearMap (p.chart_adj hE hF) hx
  · intro x hx
    have hi : Function.Injective (fun i : Fin 6 => t i.castSucc) :=
      ht.comp (Fin.castSucc_injective 6)
    exact invariance hi (by simp) (E.symm.toLinearMap.comp F.toLinearMap)
      (p.chart_return hE hF) hx

/-- Seven consecutive product edges at kernel dimension five suffice
for arbitrary length, whether or not branching occurs elsewhere. -/
theorem ff_eight (p : Path h 8) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  obtain ⟨t,E,F,ht,hE,hF⟩ := p.charts hn hk
  exact hn (p.ff_of_charts ht hE hF)

theorem ff_long {n : ℕ} (p : Path h n) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : 8 ≤ n) : ∀ L, IsFF1DOpenQ h L :=
  (p.take 8 hn).ff_eight hk

end Path

theorem no_path_eight {h : TwoQuditOp 3} (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : ¬ Nonempty (Path h 8) :=
  fun ⟨p⟩ => hn (p.ff_eight hk)

end

end QBranch

/-- A length-eight product witness already supplies witnesses at all lengths
for qutrits with a five-dimensional two-site kernel. -/
theorem qutrit_dimK_five_product_path_eight_ff (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (v : Fin 8 → Qudit 3) (hv : ∀ i, v i ≠ 0)
    (he : ∀ i : Fin 8, ∀ hi : i.val + 1 < 8,
      tensorVecQ (v i) (v ⟨i.val + 1,hi⟩) ∈ opKerQ h) :
    ∀ L, IsFF1DOpenQ h L :=
  QBranch.Path.ff_eight ⟨v,hv,he⟩ hk


namespace QBranch
open QBoundary

/-- With the generic fourth boundary zero, only the exceptional profile
of strictly descending dimensions can remain. -/
theorem profile_eight {h : TwoQuditOp 3} (hp : NoPred h)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 8)
    (hz : dim h 4 = 0) : DescentProfile h ∧ dim h 3 = 1 :=
  profile_of_no_path8 hp hk hn hf hz (no_path_eight hk hn)

/-- An arbitrarily long product chain
conflicts with finite failure. -/
lemma impossible_long {h : TwoQuditOp 3}
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) {n : ℕ} (hlen : 8 ≤ n)
    (hp' : Nonempty (Path h n)) : False := by
  obtain ⟨p⟩ := hp'
  exact hn (p.ff_long hk hlen)

end QBranch
end PU2
