module

public import PU2.OneDUndecidableDense
public import PU2.SignedMatchingLift

@[expose] public section


/-!
# Transport of the halting-time formula to canonical PU2 objects

The first zero is m = last T + 1 for the chain and quadratic algebra,
m+1 for the seam ring, and 2m+2 for both complete signed matchings.
The square-grid lifts give the chain and ring indices respectively.
-/
namespace PU2.Sim
open Register MatchLift
open scoped ComplexOrder
noncomputable section

variable {d m : ℕ}

/-- A single open cut determines the status of every length. -/
lemma below_cut {h : TwoQuditOp d} (hl : IsFF1DOpenQ h (m-1)) (hn : ¬IsFF1DOpenQ h m)
    (n : ℕ) : IsFF1DOpenQ h n ↔ n<m := by
  constructor
  · exact fun hf => lt_of_not_ge fun he => hn (isFF1DOpenQ_mono he hf)
  exact fun he => isFF1DOpenQ_mono (by omega) hl

namespace Family

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
    (A : Family Q R)

def seam (e : ℕ) : TwoQuditOp (3*A.dimension e+2) := seamLiftOp (A.interaction e)

theorem seam_psd (e : ℕ) : (A.seam e).PosSemidef := posSemidef_seamLiftOp (A.psd e)

theorem integer_entries (e : ℕ) : ∀ p q, ∃ z : ℤ, A.interaction e p q = (z : ℂ) :=
  gram_integer _ _

theorem open_forever (e : ℕ) :
    (∀ n, IsFF1DOpenQ (A.interaction e) n) ↔ ¬∃ t, A.cpu.stopped e t :=
  (A.all_iff e).trans (A.forever_iff e)

theorem seam_at (e : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    IsFF1DPeriodicQ (A.seam e) n ↔ IsFF1DOpenQ (A.interaction e) (n-1) :=
  isFF1DPeriodicQ_seamLiftOp_iff (A.dim_pos _) hn (A.psd _)

theorem seam_forever (e : ℕ) :
    (∀ n ≥ 2, IsFF1DPeriodicQ (A.seam e) n) ↔ ¬∃ t, A.cpu.stopped e t := by
  rw [← A.open_forever]
  constructor
  · intro hp n
    have hh := (A.seam_at e (by omega : 2 ≤ n+2)).mp (hp _ (by omega))
    exact isFF1DOpenQ_mono (by omega) hh
  exact fun ho _ hn => (A.seam_at e hn).mpr (ho _)

theorem grid_open_forever (e : ℕ) :
    (∀ n ≥ 1, IsFF2DOpenQ (A.interaction e) 0 n) ↔ ¬∃ t, A.cpu.stopped e t := by
  rw [← A.open_forever]
  constructor
  · intro hp n
    have hh := (isFF2DOpenQ_zeroV_iff (A.interaction e) (by omega : 1 ≤ n+1)).mp
      (hp _ (by omega))
    exact isFF1DOpenQ_mono (by omega) hh
  exact fun ho _ hn => (isFF2DOpenQ_zeroV_iff _ hn).mpr (ho _)

theorem grid_periodic_forever (e : ℕ) :
    (∀ n ≥ 2, IsFF2DPeriodicQ (A.seam e) 0 n) ↔ ¬∃ t, A.cpu.stopped e t := by
  rw [← A.seam_forever]
  exact ⟨fun h n hn => (isFF2DPeriodicQ_zeroV_iff _ hn).mp (h n hn),
    fun h n hn => (isFF2DPeriodicQ_zeroV_iff _ hn).mpr (h n hn)⟩

theorem quad_forever (e : ℕ) :
    (∀ n, 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ (A.interaction e)) n)) ↔
      ¬∃ t, A.cpu.stopped e t :=
  (forall_congr' fun n => (isFF1DOpenQ_iff_finrank_quadAlg_pos _ n).symm).trans
    (A.open_forever e)

namespace First
variable {A} {e T : ℕ} (h : A.First e T)
include h

theorem open_exact (n : ℕ) : IsFF1DOpenQ (A.interaction e) n ↔ n < last T + 1 := by
  obtain ⟨ha,hb⟩ := (A.interaction_cut e T).mpr h
  exact below_cut ha hb _

theorem periodic_exact {n : ℕ} (hn : 2 ≤ n) :
    IsFF1DPeriodicQ (A.seam e) n ↔ n < last T + 2 := by
  rw [A.seam_at e hn,h.open_exact]
  omega

theorem grid_open {n : ℕ} (hn : 1 ≤ n) :
    IsFF2DOpenQ (A.interaction e) 0 n ↔ n < last T + 1 :=
  (isFF2DOpenQ_zeroV_iff _ hn).trans (h.open_exact n)

theorem grid_periodic {n : ℕ} (hn : 2 ≤ n) :
    IsFF2DPeriodicQ (A.seam e) 0 n ↔ n < last T + 2 :=
  (isFF2DPeriodicQ_zeroV_iff _ hn).trans (h.periodic_exact hn)

theorem quad (n : ℕ) :
    0 < Module.finrank ℂ (QuadAlg (rowSpaceQ (A.interaction e)) n) ↔ n < last T + 1 :=
  (isFF1DOpenQ_iff_finrank_quadAlg_pos _ n).symm.trans (h.open_exact n)

theorem quad_nil (n : ℕ) :
    Module.finrank ℂ (QuadAlg (rowSpaceQ (A.interaction e)) n) = 0 ↔ last T + 1 ≤ n := by
  have := h.quad n
  omega

end First

/-- The complete open matching and all its length claims concern the
same operator, chosen independently of a halting witness. -/
theorem complete_open (e : ℕ) :
    ∃ H : TwoQuditOp (32*A.dimension e+16),
      MatchLift.Full H ∧ H.PosSemidef ∧ NoForbiddenBigram H ∧
      (∀ p, Pi.single p (1:ℂ) ∉ rowSpaceQ H) ∧
      ((∀ n, IsFF1DOpenQ H n) ↔ ¬∃ t, A.cpu.stopped e t) ∧
      ∀ T, A.First e T → ∀ n, IsFF1DOpenQ H n ↔ n < 2*(last T+1)+2 := by
  obtain ⟨H,hc,ha,hb⟩ := signed_matching_lift_open (A.dim_pos e) (A.positive e).signed
  obtain ⟨hp,ho,hr,_⟩ := hc.properties
  refine ⟨H,hc,hp,ho,hr,ha.trans (A.open_forever e),?_⟩
  intro T ht n
  obtain ⟨hl,hn⟩ := (A.interaction_cut e T).mpr ht
  obtain ⟨h1,h2⟩ := hb (last T+1) hl hn
  exact below_cut h1 h2 n

/-- All rings of length at least two are covered, including the two
short rings preceding the general decoding formula. -/
theorem complete_periodic (e : ℕ) :
    ∃ H : TwoQuditOp (96*A.dimension e+80),
      MatchLift.Full H ∧ H.PosSemidef ∧ NoForbiddenBigram H ∧
      (∀ p, Pi.single p (1:ℂ) ∉ rowSpaceQ H) ∧
      ((∀ n ≥ 2, IsFF1DPeriodicQ H n) ↔ ¬∃ t, A.cpu.stopped e t) ∧
      ∀ T, A.First e T → ∀ n ≥ 2, IsFF1DPeriodicQ H n ↔ n < 2*(last T+1)+2 := by
  obtain ⟨H,hc,hs,he⟩ := signed_matching_lift_periodic (A.dim_pos e) (A.psd e) (A.positive e)
  obtain ⟨hp,ho,hr,_⟩ := hc.properties
  refine ⟨H,hc,hp,ho,hr,?_,?_⟩
  · rw [← A.open_forever]
    constructor
    · intro h n
      have hh := (he (2*n+4) (by omega)).mp (h _ (by omega))
      exact isFF1DOpenQ_mono (by omega) hh
    intro h n hn
    by_cases hl : n < 4
    · exact hs n hn hl
    exact (he _ (by omega)).mpr (h _)
  intro T ht n hn
  by_cases hl : n < 4
  · exact iff_of_true (hs _ hn hl) (by omega)
  rw [he n (by omega),ht.open_exact]
  omega

end Family

theorem machine_open_iff (p : Stmt) (e : ℕ) :
    (∀ L, IsFF1DOpenQ ((machine p).interaction e) L) ↔ ¬ Halts p e :=
  ((machine p).all_iff e).trans (machine_whole p e)

theorem machine_periodic_iff (p : Stmt) (e : ℕ) :
    (∀ L ≥ 2, IsFF1DPeriodicQ ((machine p).seam e) L) ↔ ¬ Halts p e := by
  rw [(machine p).seam_forever]
  simp only [machine,compile_cpu,cpu_stopped_iff,Halts]

end
end PU2.Sim
