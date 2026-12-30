module

public import PU2.QutritRank4SeparatedBranches

@[expose] public section


/-!
# The four-branch count and the obstruction at length six

At length two the pair contributions rs, sx, xa and aY are independent.
Their prolongations already give six dimensions at length three. The
edge inequality bounds the full space by six, so the four branches
split at every larger length. Their dimensions are the four successive
Y-restriction dimensions. The possible late profile would give three
dimensions at length six and requires four.
-/

namespace PU2
namespace QBranch
open QFront QBoundary
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3}

lemma pencil_eq_first (h : TwoQuditOp 3) (z : V) :
    pencil h z = opKerQ h ⊓ LinearMap.ker (firstEval z) := by
  ext M
  rw [pencil_iff,Submodule.mem_inf,LinearMap.mem_ker]
  apply and_congr_right
  intro _
  exact ⟨fun he => funext fun i => LinearMap.mem_ker.mp (he i),
    fun he i => LinearMap.mem_ker.mpr (congrFun he i)⟩

lemma restrict_rank_zero (h : TwoQuditOp 3) (S : Submodule ℂ V) :
    Module.finrank ℂ (restrictFirst h 0 S) = 1 := by
  rw [show restrictFirst h 0 S = ⊤ from rfl,finrank_top,finrank_groundSpace1DOpenQ_zero]

namespace Fork
variable {P : Fork h}

/-- The starting-in-Y counts, including the empty suffix. -/
def count (P : Fork h) (j : ℕ) : ℕ := Module.finrank ℂ (D h j P.ell)

lemma count_first (P : Fork h) (j : ℕ) :
    P.count j = Module.finrank ℂ (restrictFirst h j P.Y.space) := by
  rw [P.ell_ker,restrict_plane]
  rfl

lemma count_zero (P : Fork h) : P.count 0 = 1 := by
  rw [P.count_first,restrict_rank_zero]

lemma count_one (P : Fork h) : P.count 1 = 2 := by
  rw [P.count_first,restrict_one,P.Y.rank]

lemma count_two (P : Fork h) : P.count 2 = 2 := by
  rw [count,pencil_finrank,pencil_eq_first]
  exact P.first_small

lemma count_vanish (P : Fork h) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hz : P.count m = 0) : P.count n = 0 := by
  have hb := (Submodule.eq_of_le_of_finrank_eq
    (bot_le : (⊥ : Submodule ℂ (GroundSpace1DOpenQ h m)) ≤ D h m P.ell)
    (by rw [finrank_bot]; exact hz.symm)).symm
  rw [count,D_vanish_of_le h hm hmn hb,finrank_bot]

lemma a_rank (P : Fork h) (j : ℕ) :
    Module.finrank ℂ (fiber h (j+1) P.a) = P.count j := by
  cases j with
  | zero => rw [fiber_one h P.na,P.count_zero]
  | succ n =>
    rw [fiber_rank h n P.na,P.count_first]
    rfl

lemma x_rank (P : Fork h) (j : ℕ) :
    Module.finrank ℂ (fiber h (j+2) P.x) = P.count j := by
  rw [fiber_step h j P.nx P.succ_x,P.a_rank]

namespace Chain

def starts (C : P.Chain) : Fin 4 → Submodule ℂ V :=
  ![ray C.r,ray C.s,ray P.x,ray P.a]

lemma sep_local (C : P.Chain) : Separated (localParts h C.starts) := by
  intro A ha he
  obtain ⟨b,hb⟩ := fixed_local_product C.succ_r (ha 0)
  obtain ⟨c,hc⟩ := fixed_local_product C.succ_s (ha 1)
  obtain ⟨d,hd⟩ := fixed_local_product P.succ_x (ha 2)
  obtain ⟨y,_,hy⟩ := split_local_product (u := P.a) (ha 3)
  rw [Fin.sum_univ_four,hb,hc,hd,hy] at he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := C.pair_cancel he
  intro i
  fin_cases i
  · exact hb.trans (by rw [h₁,zero_smul])
  · exact hc.trans (by rw [h₂,zero_smul])
  · exact hd.trans (by rw [h₃,zero_smul])
  · exact hy.trans (by rw [h₄]; ext p; simp [tensorVecQ])

lemma sep (C : P.Chain) : Separated (family h C.starts 2) := local_separates C.sep_local

lemma s_rank (C : P.Chain) (j : ℕ) :
    Module.finrank ℂ (fiber h (j+3) C.s) = P.count j := by
  rw [fiber_step h (j+1) C.ns C.succ_s,P.x_rank]

lemma r_rank (C : P.Chain) (j : ℕ) :
    Module.finrank ℂ (fiber h (j+4) C.r) = P.count j := by
  rw [fiber_step h (j+2) C.nr C.succ_r,C.s_rank]

lemma r_three (C : P.Chain) : Module.finrank ℂ (fiber h 3 C.r) = 1 := by
  rw [fiber_step h 1 C.nr C.succ_r,fiber_step h 0 C.ns C.succ_s,fiber_one h P.nx]

lemma sum_expand (C : P.Chain) (j : ℕ) :
    ∑ i : Fin 4, Module.finrank ℂ (restrictFirst h j (C.starts i)) =
      Module.finrank ℂ (fiber h j C.r) + Module.finrank ℂ (fiber h j C.s) +
        Module.finrank ℂ (fiber h j P.x) + Module.finrank ℂ (fiber h j P.a) := by
  rw [Fin.sum_univ_four]
  rfl

lemma sum_cubic (C : P.Chain) :
    ∑ i : Fin 4, Module.finrank ℂ (restrictFirst h 3 (C.starts i)) = 6 := by
  rw [C.sum_expand,C.r_three,C.s_rank 0,P.x_rank 1,P.a_rank 2,
    P.count_zero,P.count_one,P.count_two]

lemma cubic (C : P.Chain) : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 := by
  have hle := pair_count_le C.sep_local (n := 3) (by decide)
  rw [C.sum_cubic] at hle
  by_contra hne
  exact P.hn (qutrit_dimK_five_g3_ge_seven_ff h P.hk (by omega))

lemma split_all (C : P.Chain) (j : ℕ) (hj : 3 ≤ j) : Spanning (family h C.starts j) :=
  spanning_pairs C.sep_local (C.sum_cubic.trans C.cubic.symm) hj

/-- Exact continuation count for all lengths at least four. -/
theorem four_terms (C : P.Chain) (j : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (j+4)) =
      P.count j + P.count (j+1) + P.count (j+2) + P.count (j+3) := by
  have he := rank_formula (n := j+4) (m := 2) (by decide) (by omega) C.sep
    (C.sum_cubic.trans C.cubic.symm)
  rw [he,C.sum_expand,C.r_rank j,C.s_rank (j+1),P.x_rank (j+2),P.a_rank (j+3)]

lemma four (C : P.Chain) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 5 + P.count 3 := by
  have he := C.four_terms 0
  simp only [Nat.reduceAdd,P.count_zero,P.count_one,P.count_two] at he
  exact he

lemma five (C : P.Chain) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 5) = 4 + P.count 3 + P.count 4 := by
  have he := C.four_terms 1
  simp only [Nat.reduceAdd,P.count_one,P.count_two] at he
  exact he

lemma six (C : P.Chain) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 6) = 2 + P.count 3 + P.count 4 + P.count 5 := by
  have he := C.four_terms 2
  simp only [Nat.reduceAdd,P.count_two] at he
  exact he

/-- The fourth and fifth dimensions determine the sixth here, including
the contribution that could otherwise be hidden in the fifth restriction. -/
theorem six_eq_three (C : P.Chain)
    (h4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 6)
    (h5 : Module.finrank ℂ (GroundSpace1DOpenQ h 5) = 5) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 6) = 3 := by
  have he₄ := C.four
  have he₅ := C.five
  have he₆ := C.six
  have h₀ : P.count 4 = 0 := by omega
  have h₁ := P.count_vanish (n := 5) (by decide) (by decide) h₀
  omega

theorem no_profile (C : P.Chain) : ¬ DescentProfile h := by
  intro hd
  have he := C.six_eq_three hd.1 hd.2.1
  have hh := hd.2.2.1
  omega

end Chain

lemma no_descent (P : Fork h) : ¬ DescentProfile h := by
  intro hd
  obtain ⟨C⟩ := P.chain_exists hd
  exact C.no_profile hd

end Fork

/-- Completion of the late dimension argument. Only the fourth boundary
in the orientation without predecessor planes is required. -/
theorem cutoff_of_fourth_zero (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hz : dim h 4 = 0) (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  obtain ⟨⟨P⟩,hd,_⟩ := late_reduction hp hk hn hf hz
  exact P.no_descent hd

theorem cutoff_of_reverse_zero (hs : NoSucc h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hz : dim (revOp h) 4 = 0) (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  have hkr : Module.finrank ℂ (opKerQ (revOp h)) = 5 := (finrank_opKerQ_revOp_b4 h).trans hk
  have hall := cutoff_of_fourth_zero ((noPred_rev h).mpr hs) hkr hz
    ((isFF1DOpenQ_revOp_iff h 8).mpr hf)
  exact fun L => (isFF1DOpenQ_revOp_iff h L).mp (hall L)

def Starts (h : TwoQuditOp 3) (n : ℕ) (v : V) : Prop :=
  ∃ p : Path h (n+1), p.v 0 = v

lemma starts_source {n : ℕ} {v : V} (h₀ : Starts h (n+1) v) : HasSucc h v := by
  obtain ⟨p,rfl⟩ := h₀
  exact ⟨_,p.nz _,p.edge 0 (by simp)⟩

lemma starts_next {n : ℕ} {v : V} (h₀ : Starts h (n+1) v) :
    ∃ w, w ≠ 0 ∧ Starts h n w ∧ tensorVecQ v w ∈ opKerQ h := by
  obtain ⟨p,rfl⟩ := h₀
  let q := p.window 1 (n+1) (by omega)
  exact ⟨q.v 0,q.nz _,⟨q,rfl⟩,p.edge 0 (by simp)⟩

lemma starts_mono {m n : ℕ} (hle : m ≤ n) {v : V} (hs : Starts h n v) :
    Starts h m v := by
  obtain ⟨p,rfl⟩ := hs
  exact ⟨p.take (m+1) (by omega),rfl⟩

lemma few_starts_step (hp : NoPred h) {n : ℕ} (hf : Few (Starts h n)) : Few (Starts h (n+1)) :=
  (Few.from_targets hp hf).mono (fun _ _ hs => starts_next hs)

lemma few_starts_source (hf : Few (HasSucc h)) (n : ℕ) : Few (Starts h (n+1)) :=
  hf.mono (fun _ _ hs => starts_source hs)

lemma Fork.few_starts (P : Fork h) : Few (Starts h 2) := by
  apply (Few.from_targets P.hp P.few_middle).mono
  intro x hx hs
  obtain ⟨v,hv,hv',he⟩ := starts_next hs
  exact ⟨v,hv,⟨⟨x,hx,he⟩,starts_source hv'⟩,he⟩

lemma dim_zero_of_few (hp : NoPred h) {n : ℕ}
    (hd : dim h (n+1) ≤ 1) (hf : Few (Starts h (n+1))) :
    dim h (n+2) = 0 := by
  obtain ⟨z,ha,hz⟩ := QPoly.universal_dim_bound _ _ _ hd (QPoly.good_avoid hf)
  exact dim_zero_of_no_path hp hz (fun p => ha _ (p.nz 0) ⟨p,rfl⟩)

lemma fourth_zero_of_few (hp : NoPred h) (hd : dim h 3 ≤ 1)
    (hf : Few (Starts h 3)) : dim h 4 = 0 :=
  dim_zero_of_few (n := 2) hp hd hf

lemma Fork.fourth_zero (P : Fork h) (hd : dim h 3 ≤ 1) : dim h 4 = 0 :=
  fourth_zero_of_few P.hp hd (few_starts_step P.hp P.few_starts)

theorem cutoff_of_few (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hd : dim h 3 ≤ 1) (hs : Few (Starts h 3)) (hf : IsFF1DOpenQ h 8) :
    ∀ L, IsFF1DOpenQ h L :=
  cutoff_of_fourth_zero hp hk (fourth_zero_of_few hp hd hs) hf

theorem no_eight_fork (P : Fork h) (hd : dim h 3 ≤ 1) :
    ¬ IsFF1DOpenQ h 8 :=
  fun hf => P.hn (cutoff_of_fourth_zero P.hp P.hk (P.fourth_zero hd) hf)

/-- The only way the fourth restriction can persist after a one-dimensional
third restriction is via an infinite set of initial directions. -/
lemma many_starts_of_positive (hp : NoPred h) (hd : dim h 3 ≤ 1)
    (hz : dim h 4 ≠ 0) : ¬ Few (Starts h 3) :=
  fun hf => hz (fourth_zero_of_few hp hd hf)

lemma incoming_fork (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {u : V} (hu : u ≠ 0) (hb : 2 ≤ Module.finrank ℂ (succ h u))
    (hi : HasPred h u) : Nonempty (Fork h) := by
  obtain ⟨x,hx,he⟩ := hi
  exact ⟨⟨hk,hn,hp,x,u,hx,hu,he,le_antisymm (succ_lt_top hn hu) hb⟩⟩

lemma no_branch_inside (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 8) (hd : dim h 3 ≤ 1)
    {u : V} (hu : u ≠ 0) (hi : HasPred h u) : Module.finrank ℂ (succ h u) ≤ 1 := by
  by_contra! hb
  obtain ⟨P⟩ := incoming_fork hp hk hn hu hb hi
  exact no_eight_fork P hd hf


lemma few_predecessor_chain {m n : ℕ} (hmn : m ≤ n)
    (hf : Few (Starts h m)) : Few (Starts h n) :=
  hf.mono (fun _ _ he => starts_mono hmn he)

lemma no_seven_starts (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (v : V) : ¬ Starts h 7 v :=
  fun ⟨p,_⟩ => hn (p.ff_eight hk)

lemma few_seven_starts (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : Few (Starts h 7) :=
  ⟨∅,Set.finite_empty,fun v _ hv => (no_seven_starts hk hn v hv).elim⟩

lemma starts_zero {v : V} (hv : v ≠ 0) : Starts h 0 v := by
  let p : Path h 1 := ⟨fun _ => v,fun _ => hv,fun i hi => by omega⟩
  exact ⟨p,rfl⟩

lemma not_few_sources_of_starts {n : ℕ} (hs : ¬ Few (Starts h (n+1))) :
    ¬ Few (HasSucc h) := fun hf => hs (few_starts_source hf n)

end
end QBranch

theorem qutrit_dimK_five_one_sided_boundary_cutoff_eight (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hb : (QBranch.NoPred h ∧ QBoundary.dim h 4 = 0) ∨
      (QBranch.NoSucc h ∧ QBoundary.dim (revOp h) 4 = 0))
    (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  rcases hb with ⟨hp,hz⟩ | ⟨hs,hz⟩
  · exact QBranch.cutoff_of_fourth_zero hp hk hz hf
  · exact QBranch.cutoff_of_reverse_zero hs hk hz hf

end PU2
