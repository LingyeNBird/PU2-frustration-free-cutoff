module

public import PU2.QutritRank3G10NoPlaneModels

@[expose] public section


/-!
# Eliminating the middle letter on a chord

If two lifts give the same three-site tensor after the second
contraction, each lift imposes a pair of scalar equations on that
tensor. We retain adjugates throughout, including at singular inputs.
Only the injectivity statement needs the two determinants to be units.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

variable {n : ℕ}

def scalar (h : TwoQuditOp 3) : GS h 0 →ₗ[ℂ] ℂ :=
  (LinearMap.proj Fin.elim0).comp (GroundSpace1DOpenQ h 0).subtype

namespace Model

variable (M : Model h z)

def adj {E : Type} [AddCommGroup E] [Module ℂ E] (u : V) :
    (E × E) →ₗ[ℂ] (E × E) :=
  (ev u M.c • LinearMap.fst ℂ E E - ev u M.b • LinearMap.snd ℂ E E).prod
  (ev u M.a • LinearMap.snd ℂ E E - ev u M.b • LinearMap.fst ℂ E E)

lemma adj_apply {E : Type} [AddCommGroup E] [Module ℂ E] (u : V) (x : E × E) :
    M.adj u x = (ev u M.c • x.1 - ev u M.b • x.2,
                 ev u M.a • x.2 - ev u M.b • x.1) := rfl

def xy (n : ℕ) : GS h (n+1) →ₗ[ℂ] (GS h n × GS h n) :=
  (cut h n M.e.x).prod (cut h n M.e.y)

def send (n : ℕ) : (GS h (n+1) × GS h (n+1)) →ₗ[ℂ] (GS h n × GS h n) :=
  (M.act n M.e.b).coprod (M.act n M.e.a)

lemma send_apply (p : GS h (n+1) × GS h (n+1)) :
    M.send n p = M.act n M.e.b p.1 + M.act n M.e.a p.2 := rfl

lemma send_xy (Φ : GS h (n+2)) :
    M.send n (M.xy (n+1) Φ) + M.act n M.e.d (cut h (n+1) z Φ) = 0 :=
  M.bond Φ

lemma adj_act (u : V) (Φ : GS h (n+1)) :
    M.adj u (M.act n u Φ) = M.det u • M.xy n Φ -
      (ev (M.next u) M.e.x • cut h n z Φ,ev (M.next u) M.e.y • cut h n z Φ) := by
  rw [adj_apply,act_fst,act_snd,next_x,next_y,det]
  apply Prod.ext
  · change _ - _ = (ev u M.a * ev u M.c - ev u M.b ^ 2) • cut h n M.e.x Φ -
      (ev u M.b * ev u M.q - ev u M.c * ev u M.p) • cut h n z Φ
    module
  · change _ - _ = (ev u M.a * ev u M.c - ev u M.b ^ 2) • cut h n M.e.y Φ -
      (ev u M.b * ev u M.p - ev u M.a * ev u M.q) • cut h n z Φ
    module

lemma adj_act_binary (u : V) {Φ : GS h (n+1)} (hz : cut h n z Φ = 0) :
    M.adj u (M.act n u Φ) = M.det u • M.xy n Φ := by
  rw [M.adj_act,hz,smul_zero,smul_zero,Prod.mk_zero_zero,sub_zero]

/-- After one elimination only the last column of the lift is unknown. -/
lemma first_step (u : V) (Φ : GS h (n+2)) :
    M.send n (M.adj u (M.act (n+1) u Φ)) =
      - M.act n (M.next u) (cut h (n+1) z Φ) := by
  rw [M.adj_act,map_sub,map_smul,eq_neg_of_add_eq_zero_left (M.send_xy Φ),
    send_apply,map_smul,map_smul,M.act_expand (M.next u),M.next_z]
  module

/-- The two obstructions in (39), with no division. -/
def test (u w : V) : GS h 3 →ₗ[ℂ] Bi :=
  ((scalar h).prodMap (scalar h)).comp
    ((M.send 0).comp ((M.adj (M.next u)).comp
      ((M.send 1).comp ((M.adj u).comp (M.act 2 w)))))

lemma test_apply (u w : V) (Z : GS h 3) :
    M.test u w Z = (scalar h).prodMap (scalar h)
      (M.send 0 (M.adj (M.next u) (M.send 1 (M.adj u (M.act 2 w Z))))) := rfl

lemma test_zero (u w : V) {Z T : GS h 3}
    (he : M.act 2 u T + M.act 2 w Z = 0) : M.test u w Z = 0 := by
  rw [M.test_apply,eq_neg_of_add_eq_zero_right he,map_neg,map_neg,M.first_step,neg_neg,
    M.adj_act_binary _ (M.square_cut T),map_smul,
    show M.send 0 (M.xy 1 (cut h 2 z T)) = 0 from M.bond_binary (M.square_cut T),
    smul_zero,map_zero]

/-- The two successive inverse steps are unique on the open chart. -/
lemma unique (u : V) (hu : M.det u ≠ 0) (hv : M.det (M.next u) ≠ 0) {T : GS h 3}
    (he : M.act 2 u T = 0) : T = 0 := by
  have hh := M.first_step u T
  rw [he,map_zero,map_zero,eq_comm,neg_eq_zero] at hh
  exact M.act_zero u (M.act_zero _ (M.square_cut T) hv hh) hu he

/-- A boundary consisting of the binary ray i and the auxiliary column w. -/
def On (i : Bi) (w : V) (Φ : GS h 4) : Prop :=
  ev w z • (i.1 • cut h 3 M.e.y Φ - i.2 • cut h 3 M.e.x Φ) =
    (i.1 * ev w M.e.y - i.2 * ev w M.e.x) • cut h 3 z Φ

variable {M : Model h z} {i : Bi} {w : V} {Φ : GS h 4}

lemma On.split (hh : M.On i w Φ) (hi : i.1 ≠ 0) :
    ∃ T : GS h 3,
      ev w z • cut h 3 M.e.x Φ = i.1 • T + ev w M.e.x • cut h 3 z Φ ∧
      ev w z • cut h 3 M.e.y Φ = i.2 • T + ev w M.e.y • cut h 3 z Φ ∧
      M.act 2 (M.bin i) T + M.act 2 w (cut h 3 z Φ) = 0 := by
  let T := i.1⁻¹ • (ev w z • cut h 3 M.e.x Φ - ev w M.e.x • cut h 3 z Φ)
  have hx : ev w z • cut h 3 M.e.x Φ = i.1 • T + ev w M.e.x • cut h 3 z Φ := by
    rw [show i.1 • T = _ from smul_inv_smul₀ hi _,sub_add_cancel]
  have hy : ev w z • cut h 3 M.e.y Φ = i.2 • T + ev w M.e.y • cut h 3 z Φ := by
    apply smul_right_injective _ hi
    unfold On at hh
    linear_combination (norm := module) hh + i.2 • hx
  refine ⟨T,hx,hy,?_⟩
  have bx := congrArg (M.act 2 M.e.b) hx
  have by' := congrArg (M.act 2 M.e.a) hy
  simp only [map_smul,map_add] at bx by'
  rw [M.act_bin,M.act_expand w]
  linear_combination (norm := module) ev w z • M.bond Φ - bx - by'

lemma On.test (hh : M.On i w Φ) (hi : i.1 ≠ 0) :
    M.test (M.bin i) w (cut h 3 z Φ) = 0 := by
  obtain ⟨_,_,_,he⟩ := hh.split hi
  exact M.test_zero _ _ he

/-- Nonexceptional parameters for the lift. -/
def Regular (M : Model h z) (i : Bi) : Prop :=
  i.1 ≠ 0 ∧ M.det (M.bin i) ≠ 0 ∧ M.det (M.next (M.bin i)) ≠ 0

lemma On.inj (hh : M.On i w Φ) (hi : M.Regular i) (hw : ev w z ≠ 0)
    (hz : cut h 3 z Φ = 0) : Φ = 0 := by
  obtain ⟨T,hx,hy,he⟩ := hh.split hi.1
  rw [hz,map_zero,add_zero] at he
  have ht := M.unique _ hi.2.1 hi.2.2 he
  simp only [ht,hz,smul_zero,add_zero] at hx hy
  exact cut_frame M.e.forms ((smul_eq_zero.mp hx).resolve_left hw)
    ((smul_eq_zero.mp hy).resolve_left hw) hz

end Model

end
end PU2.QR3.G10NoPlane
