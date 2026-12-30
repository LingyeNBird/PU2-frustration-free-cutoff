module

public import PU2.InvolutiveYangBaxterExampleTrace
public import PU2.InvolutiveYangBaxterCutoff

@[expose] public section


/-!
# The d+1 test and the necessity of the moment inequality

For a braid operator, the trace average gives Newton's equations and the
star-transposition form gives Hankel positivity. The qutrit example below
satisfies all the equations with its actual dimensions and traces, but
already fails the leading order-two Hankel determinant.
-/
namespace PU2

open scoped Matrix ComplexOrder

namespace YB.Example

lemma dim0 : dim h 0 = 1 := finrank_groundSpace1DOpenQ_zero _
lemma dim1 : dim h 1 = 3 := finrank_groundSpace1DOpenQ_one _

theorem newton : Newton (fun i => dim h i) (moment Y) := by
  obtain ⟨h0,h1,h2,h3⟩ := first_three
  intro n
  by_cases hn : n < 4
  · interval_cases n <;>
      norm_num [convAt,Finset.sum_range_succ,dim0,dim1,dim2,dim3,dim4,h0,h1,h2,h3]
  let k := n-4
  have he : n = k+4 := by omega
  have hs : convAt (fun i => dim h i) (moment Y) n =
      ∑ i ∈ Finset.range 5, (dim h i : ℂ) * moment Y (n-i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : 5 ≤ n+1))
    intro i _ hi
    rw [dim_ge5 i (by rw [Finset.mem_range] at hi; omega),Nat.cast_zero,zero_mul]
  rw [hs]
  dsimp only
  rw [dim_ge5 (n+1) (by omega),he]
  norm_num [Finset.sum_range_succ,dim0,dim1,dim2,dim3,dim4,
    show k+4-1 = k+3 by omega,show k+4-2 = k+2 by omega,
    show k+4-3 = k+1 by omega]
  linear_combination -(recurrence k)

lemma not_hankel : ¬ Hankel (moment Y) := by
  intro hh
  obtain ⟨h0,h1,h2,_⟩ := first_three
  have ht := hh 2 ![1,2]
  norm_num [Fin.sum_univ_two,h0,h1,h2] at ht

end YB.Example

open YB

theorem involutive_newton_counterexample :
    ∃ Y : TwoQuditOp 3, Y.IsHermitian ∧ Y * Y = 1 ∧ ¬ Braid Y ∧
      (proj Y).PosSemidef ∧ Module.finrank ℂ (rowSpaceQ (proj Y)) = 5 ∧
      dim (proj Y) 2 = 4 ∧ dim (proj Y) 3 = 3 ∧ dim (proj Y) 4 = 1 ∧
      IsFF1DOpenQ (proj Y) 4 ∧ (∀ n ≥ 5, dim (proj Y) n = 0) ∧
      Newton (fun i => dim (proj Y) i) (moment Y) ∧
      moment Y 0 * moment Y 2 - moment Y 1 ^ 2 = -1 ∧ ¬ Hankel (moment Y) := by
  have hr : Module.finrank ℂ (rowSpaceQ Example.h) = 5 := by
    have he := finrank_groundSpace1DOpenQ_two_add_rank Example.h
    change dim Example.h 2 + _ = 9 at he
    rw [Example.dim2] at he
    omega
  refine ⟨Example.Y,Example.hermitian,Example.square,Example.no_braid,
    proj_psd Example.square Example.hermitian,hr,Example.dim2,Example.dim3,Example.dim4,
    (dim_pos _ _).mpr (by rw [show dim (proj Example.Y) 4 = 1 from Example.dim4];decide),
    Example.dim_ge5,Example.newton,?_,Example.not_hankel⟩
  obtain ⟨h0,h1,h2,_⟩ := Example.first_three
  rw [h0,h1,h2]
  ring

/-- The sharp test stated directly for the interaction (1-Y)/2. -/
theorem involutive_yang_baxter_cutoff {d : ℕ} (hd : 0 < d) (Y : TwoQuditOp d)
    (hs : Y * Y = 1) (hb : Braid Y) (hf : IsFF1DOpenQ (proj Y) (d+1)) :
    ∀ L, IsFF1DOpenQ (proj Y) L :=
  involutive_yang_baxter_cutoff_upper hd Y _ hs hb (proj_ker Y) hf

end PU2
