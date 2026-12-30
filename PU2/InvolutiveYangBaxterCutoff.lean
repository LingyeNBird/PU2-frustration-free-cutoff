module

public import PU2.InvolutiveYangBaxterExampleSpaces
public import PU2.InvolutiveYangBaxterRoots
public import PU2.FermionicAllGeom
public import PU2.QutritRankUpper
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Sharp open test for involutive braid operators

The upper bound uses the kernel alone. For a Hermitian involution the
canonical representative is the orthogonal projector (1-Y)/2.
-/
namespace PU2

open scoped Matrix ComplexOrder

noncomputable section

namespace YB

variable {d : ℕ} {Y h : TwoQuditOp d}

lemma dim_pos (h : TwoQuditOp d) (n : ℕ) : IsFF1DOpenQ h n ↔ 0 < dim h n :=
  isFF1DOpenQ_iff_finrank_pos _ _

theorem Model.last_live (M : Model Y h) (hd : 0 < d)
    (hdead : ∃ L, ¬ IsFF1DOpenQ h L) :
    ∃ m, IsFF1DOpenQ h m ∧ ¬ IsFF1DOpenQ h (m+1) ∧
      m ≤ d ∧ 2 * dim h 2 + d ≤ d^2 := by
  classical
  let N := Nat.find hdead
  have hn : ¬ IsFF1DOpenQ h N := Nat.find_spec hdead
  have h0 : dim h 0 = 1 := finrank_groundSpace1DOpenQ_zero _
  have h1 : dim h 1 = d := finrank_groundSpace1DOpenQ_one _
  have hn0 : N ≠ 0 := fun he => hn ((dim_pos _ _).mpr (by rw [he,h0];decide))
  let m := N-1
  have he : m+1 = N := by unfold m; omega
  have hff : IsFF1DOpenQ h m := by
    by_contra hh
    exact Nat.find_min hdead (show m < N by omega) hh
  have hm := ((dim_pos _ _).mp hff).ne'
  have hz (k : ℕ) (hk : k > m) : dim h k = 0 := by
    by_contra heq
    exact hn (isFF1DOpenQ_mono (by omega) ((dim_pos _ _).mpr (Nat.pos_of_ne_zero heq)))
  have hb := last_live_bound h0 M.newton (hankel hd Y M.square M.braid) hm hz
  rw [h1] at hb
  exact ⟨m,hff,he.symm ▸ hn,hb⟩

def negativeSwap (d : ℕ) : TwoQuditOp d :=
  Matrix.of fun x y => if y = (x.2,x.1) then -1 else 0

lemma negativeSwap_hermitian (d : ℕ) : (negativeSwap d).IsHermitian := by
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨c,e⟩
  simp [negativeSwap,Matrix.conjTranspose_apply,eq_comm,and_comm]

lemma swap_apply (v : TwoQudit d) (p : Fin d × Fin d) :
    (negativeSwap d *ᵥ v) p = -v (p.2,p.1) := by
  simp [negativeSwap,Matrix.mulVec,dotProduct]

lemma negativeSwap_square (d : ℕ) : negativeSwap d * negativeSwap d = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change (negativeSwap d * negativeSwap d) *ᵥ v = (1 : TwoQuditOp d) *ᵥ v
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  funext p
  rw [swap_apply,swap_apply,neg_neg]

lemma swap_slot {n : ℕ} (i : ℕ) (hi : i+1 < n)
    (v : Word d n → ℂ) (t : Word d n) :
    (slots (negativeSwap d) n i *ᵥ v) t =
      -v (patch t i hi (t ⟨i+1,hi⟩,t ⟨i,by omega⟩)) := by
  rw [slot_patch _ i hi]
  simp [negativeSwap]

lemma negativeSwap_braid (d : ℕ) : Braid (negativeSwap d) := by
  let S := slots (negativeSwap d) 3
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change (S 0 * S 1 * S 0) *ᵥ v = (S 1 * S 0 * S 1) *ᵥ v
  funext t
  unfold S
  simp only [← Matrix.mulVec_mulVec,swap_slot 0 (by decide : 0+1 < 3),
    swap_slot 1 (by decide : 1+1 < 3)]
  congr 4
  funext i
  fin_cases i <;> rfl

lemma negativeSwap_ker (d : ℕ) : opKerQ (proj (negativeSwap d)) = opKerQ (fermionOp d) := by
  rw [proj_ker]
  ext v
  rw [mem_opKerQ_fermionOp_iff]
  change (negativeSwap d-1) *ᵥ v = 0 ↔ _
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  constructor
  · intro he a b
    exact (congrFun he.symm (a,b)).trans (swap_apply _ _)
  · intro hv
    funext p
    exact (swap_apply _ _).trans (hv _ _).symm

end YB

/-- No unitarity assumption is needed for this kernel version. -/
theorem involutive_yang_baxter_cutoff_upper {d : ℕ} (hd : 0 < d)
    (Y h : TwoQuditOp d) (hs : Y * Y = 1) (hb : YB.Braid Y)
    (hk : opKerQ h = opKerQ (Y-1)) (hf : IsFF1DOpenQ h (d+1)) :
    ∀ L, IsFF1DOpenQ h L := by
  intro L
  by_contra hn
  have M : YB.Model Y h := ⟨hs,hb,hk⟩
  obtain ⟨m,_,hno,hm,_⟩ := M.last_live hd ⟨L,hn⟩
  exact hno (isFF1DOpenQ_mono (by omega) hf)

theorem involutive_yang_baxter_projection {d : ℕ} (hd : 0 < d)
    (Y : TwoQuditOp d) (hs : Y * Y = 1) (hb : YB.Braid Y) (he : Y.IsHermitian) :
    (YB.proj Y).PosSemidef ∧
    (IsFF1DOpenQ (YB.proj Y) (d+1) → ∀ L, IsFF1DOpenQ (YB.proj Y) L) :=
  ⟨YB.proj_psd hs he, involutive_yang_baxter_cutoff_upper hd Y _ hs hb (YB.proj_ker _)⟩

theorem involutive_yang_baxter_cutoff_sharp (d : ℕ) :
    ∃ Y : TwoQuditOp d, Y * Y = 1 ∧ YB.Braid Y ∧ Y.IsHermitian ∧
      (YB.proj Y).PosSemidef ∧ (∀ L ≤ d, IsFF1DOpenQ (YB.proj Y) L) ∧
      ¬ IsFF1DOpenQ (YB.proj Y) (d+1) := by
  have hs := YB.negativeSwap_square d
  have he := YB.negativeSwap_hermitian d
  have hk := YB.negativeSwap_ker d
  refine ⟨YB.negativeSwap d,hs,YB.negativeSwap_braid d,he,YB.proj_psd hs he,?_,?_⟩
  · intro L hL
    apply isFF1DOpenQ_of_opKerQ_le hk.ge
    refine ⟨slaterStateV (Equiv.refl (Fin L)), slaterStateV_ne_zero _ hL, fun i hi => ?_⟩
    exact slaterStateV_satisfies_fermionOp (Equiv.refl (Fin L)) (by
      intro h
      have := congrArg Fin.val h
      simp at this)
  · exact fun hf => antisym_1d_open_cutoff_upper _ (isAntisymOpQ_fermionOp d)
      (isFF1DOpenQ_of_opKerQ_le hk.le hf)

end

end PU2
