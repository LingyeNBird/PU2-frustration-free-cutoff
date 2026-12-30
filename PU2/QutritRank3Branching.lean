module

public import PU2.QutritRank3BothCertificate
public import PU2.QutritRank3TheoremM

@[expose] public section


/-!
# Three simultaneous predecessor and successor planes

The diagonal product equations use different coordinate systems at
their two ends. A ray branches precisely when its coordinates in the
appropriate system have exactly one nonzero entry. The two lists of
three rays and the planes they produce are both without repetitions.
The five-site death of the example is independent of this calculation.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {ℓ r p q : Fin 3 → V} {i j : Fin 3}

/-- Three product equations and dual axes for both coordinates.
Each axis can be scaled independently. -/
structure CoordinateEdges (h : TwoQuditOp 3) (ℓ r p q : Fin 3 → V) : Prop where
  finite : FinCase h
  eqs : ∀ x y, tensorVecQ x y ∈ opKerQ h ↔ ∀ i, ev (ℓ i) x * ev (r i) y = 0
  left : ∀ i j, ev (ℓ i) (p j) ≠ 0 ↔ i = j
  right : ∀ i j, ev (r i) (q j) ≠ 0 ↔ i = j

namespace CoordinateEdges
variable (C : CoordinateEdges h ℓ r p q)

lemma flip (C : CoordinateEdges h ℓ r p q) : CoordinateEdges (revOp h) r ℓ q p := by
  refine ⟨C.finite.reverse,?_,C.right,C.left⟩
  intro x y
  rw [← mem_succ,succ_rev,mem_pred,C.eqs]
  exact forall_congr' fun i => by rw [mul_comm]

include C

lemma axis_ne (i : Fin 3) : p i ≠ 0 :=
  Pencil.nonzero_ev ((ev_comm _ _).trans_ne ((C.left i i).mpr rfl))

lemma form_ne (i : Fin 3) : r i ≠ 0 := Pencil.nonzero_ev ((C.right i i).mpr rfl)

lemma axes_injective : Function.Injective fun i => ray (p i) := by
  intro i j he
  obtain ⟨c,hc⟩ := scalar_of_ray he.symm
  apply (C.left i j).mp
  intro hh
  have hn := (C.left i i).mpr rfl
  rw [← hc,map_smul,hh,smul_zero] at hn
  exact hn rfl

lemma planes_injective : Function.Injective fun i => LinearMap.ker (ev (r i)) := by
  intro i j he
  by_contra hn
  have hh : q j ∈ LinearMap.ker (ev (r i)) :=
    LinearMap.mem_ker.mpr (Classical.byContradiction fun hh => hn ((C.right i j).mp hh))
  change LinearMap.ker (ev (r i)) = LinearMap.ker (ev (r j)) at he
  rw [he,LinearMap.mem_ker] at hh
  exact (C.right j j).mpr rfl hh

lemma zero (he : ∀ i, ev (ℓ i) x = 0) : x = 0 := by
  by_contra hx
  exact no_loop C.finite.finite hx ((C.eqs x x).mpr fun i => by rw [he,zero_mul])

lemma supported (hx : x ≠ 0) (hi : ∀ j, ev (ℓ j) x ≠ 0 → j = i) :
    ray x = ray (p i) := by
  let c := ev (ℓ i) x / ev (ℓ i) (p i)
  have he : x - c • p i = 0 := by
    apply C.zero
    intro j
    rw [map_sub,map_smul,smul_eq_mul]
    by_cases hj : j = i
    · subst j
      rw [show c * ev (ℓ i) (p i) = ev (ℓ i) x from
        div_mul_cancel₀ _ ((C.left i i).mpr rfl),sub_self]
    · have h₁ : ev (ℓ j) x = 0 := Classical.byContradiction fun ht => hj (hi j ht)
      have h₂ : ev (ℓ j) (p i) = 0 := Classical.byContradiction fun ht => hj ((C.left _ _).mp ht)
      rw [h₁,h₂,mul_zero,sub_zero]
  exact ray_of_mem hx (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp he).symm⟩)

lemma axis_plane (i : Fin 3) : succ h (p i) = LinearMap.ker (ev (r i)) := by
  ext v
  rw [mem_succ,C.eqs,LinearMap.mem_ker]
  refine ⟨fun he => (mul_eq_zero.mp (he i)).resolve_left ((C.left i i).mpr rfl),?_⟩
  intro he j
  by_cases hj : j = i
  · rw [hj,he,mul_zero]
  · have hh : ev (ℓ j) (p i) = 0 := Classical.byContradiction fun ht => hj ((C.left _ _).mp ht)
    rw [hh,zero_mul]

lemma axis_rank (i : Fin 3) : Module.finrank ℂ (succ h (p i)) = 2 := by
  rw [C.axis_plane,plane_dim (C.form_ne i)]

lemma plane_eq (hi : ev (ℓ i) x ≠ 0) (hb : Branches h x) :
    succ h x = LinearMap.ker (ev (r i)) := by
  have hl : succ h x ≤ LinearMap.ker (ev (r i)) := by
    intro y hy
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp ((C.eqs _ _).mp hy i)).resolve_left hi)
  exact Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl)
    ((plane_dim (C.form_ne i)).le.trans hb))

theorem classify (hx : x ≠ 0) : Branches h x ↔ ∃ i, ray x = ray (p i) := by
  constructor
  · intro hb
    obtain ⟨i,hi⟩ : ∃ i, ev (ℓ i) x ≠ 0 := by
      by_contra! he
      exact hx (C.zero he)
    refine ⟨i,C.supported hx ?_⟩
    intro j hj
    exact C.planes_injective ((C.plane_eq hj hb).symm.trans (C.plane_eq hi hb))
  · rintro ⟨i,hi⟩
    have hl : succ h (p i) ≤ succ h x := fun _ he => ray_edge he hi.symm rfl
    exact (C.axis_rank i).ge.trans (Submodule.finrank_mono hl)

end CoordinateEdges


/-- Exact count by an explicit bijective list of rays. The three
resulting subspaces are also pairwise distinct. -/
def ThreePlanes (S : V → Submodule ℂ V) (p : Fin 3 → V) : Prop :=
  Function.Injective (fun i => ray (p i)) ∧ Function.Injective (fun i => S (p i)) ∧
  (∀ i, p i ≠ 0 ∧ Module.finrank ℂ (S (p i)) = 2) ∧
  ∀ x, x ≠ 0 → (2 ≤ Module.finrank ℂ (S x) ↔ ∃ i, ray x = ray (p i))

theorem CoordinateEdges.three (C : CoordinateEdges h ℓ r p q) :
    ThreePlanes (succ h) p := by
  refine ⟨C.axes_injective,?_,fun i => ⟨C.axis_ne i,C.axis_rank i⟩,fun _ hx => C.classify hx⟩
  intro i j he
  exact C.planes_injective ((C.axis_plane i).symm.trans (he.trans (C.axis_plane j)))

theorem CoordinateEdges.three_rev (C : CoordinateEdges h ℓ r p q) :
    ThreePlanes (pred h) q := by
  rw [show pred h = succ (revOp h) from (funext (succ_rev h)).symm]
  exact C.flip.three

end
end QR3

open QBranch QR3 QBoundary

namespace QCert.Both

theorem chart : CoordinateEdges H unitV right unitV target := ⟨finite,edge,left_eval,right_eval⟩

theorem three_successor_planes : ThreePlanes (succ H) unitV := chart.three

theorem three_predecessor_planes : ThreePlanes (pred H) target := chart.three_rev

theorem predecessors (i : Fin 3) : pred H (target i) = LinearMap.ker (ev (unitV i)) := by
  rw [← succ_rev]
  exact chart.flip.axis_plane i

theorem successors (i : Fin 3) : succ H (unitV i) = LinearMap.ker (ev (right i)) :=
  chart.axis_plane i

theorem nine : Nine H := ⟨finite,cubic⟩

theorem last_four : Last H 4 := ⟨survives,dies⟩

theorem both : ¬ NoPred H ∧ ¬ NoSucc H := by
  constructor
  · intro hp
    obtain ⟨h₁,h₂⟩ := three_predecessor_planes.2.2.1 0
    exact (by decide : ¬ 2 ≤ 1) (h₂.ge.trans (hp _ h₁))
  · intro hs
    obtain ⟨h₁,h₂⟩ := three_successor_planes.2.2.1 0
    exact (by decide : ¬ 2 ≤ 1) (h₂.ge.trans (hs _ h₁))

theorem exact_length (n : ℕ) : IsFF1DOpenQ H n ↔ n ≤ 4 :=
  ⟨fun he => le_of_not_gt (fun hn => dies (isFF1DOpenQ_mono hn he)),last_four.before⟩

end QCert.Both

open scoped ComplexOrder

theorem qutrit_rank_three_simultaneous_three_planes :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ (∀ i j, ∃ k : ℤ, h i j = (k : ℂ)) ∧
      Module.finrank ℂ (rowSpaceQ h) = 3 ∧ Module.finrank ℂ (opKerQ h) = 6 ∧
      QCert.Profile h [1,3,6,9,9,0] ∧ IsFF1DOpenQ h 4 ∧ ¬ IsFF1DOpenQ h 5 ∧
      ThreePlanes (succ h) unitV ∧ ThreePlanes (pred h) QCert.Both.target := by
  open QCert.Both in
    exact ⟨H,QCert.psd R,integer,finite.rank,kernel,profile,survives,dies,
      three_successor_planes,three_predecessor_planes⟩

end PU2
