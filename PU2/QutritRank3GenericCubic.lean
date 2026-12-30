module

public import PU2.QutritRank3Transfer

@[expose] public section


/-!
# Exact generic dimensions in degrees two and three

The dimension of a restricted pair is three plus the dimension of the
dual successor space of the restriction. A last source transfers the
cubic upper bound to this pair test. If the incident relation is a
product and there is no square, its last factor has no dual successor.
For a non-product relation the attainable equations form a plane, in
which only finitely many rays have a dual successor. This avoids a
classification of the source cubic.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open QPoly

variable {J : Pair}

lemma FinCase.dual_pair (F : FinCase h) (y : V) :
    Module.finrank ℂ (D h 2 y) = 3 + Module.finrank ℂ (succ (koszulDualOp h) y) := by
  have e := pencil_rank_add h y
  rw [F.dimK] at e
  rw [succ_perp,outgoing,qutrit_dual_rowSpace]
  have h₁ := perp_rank (LinearMap.range (left (opKerQ h) y))
  exact Nat.add_left_cancel (e.trans (show 6 =
    Module.finrank ℂ (LinearMap.range (left (opKerQ h) y)) +
      (3 + Module.finrank ℂ (perp (LinearMap.range (left (opKerQ h) y)))) by
    rw [Nat.add_left_comm,h₁]))

lemma FinCase.dual_restriction (F : FinCase h) (y : V) :
    Module.finrank ℂ (pencil (koszulDualOp h) y) = Module.finrank ℂ (succ h y) := by
  have e := pencil_rank_add (koszulDualOp h) y
  rw [opKerQ_koszulDualOp,F.rank,pencil_finrank] at e
  have h₁ := LinearMap.finrank_range_add_finrank_ker (outgoing h y)
  rw [F.out_rank,F.rank] at h₁
  exact Nat.add_left_cancel (e.trans h₁.symm)

lemma FinCase.pair_upper (F : FinCase h) (hy : y ≠ 0) : Module.finrank ℂ (D h 2 y) ≤ 4 := by
  rw [F.dual_pair]
  exact Nat.add_le_add_left (F.dual_no_succ _ hy) _

lemma FinCase.pair_exact (F : FinCase h) (hy : ¬ HasSucc (koszulDualOp h) y) :
    Module.finrank ℂ (D h 2 y) = 3 := by
  rw [F.dual_pair,(terminal_iff _ _).mp hy,finrank_bot,add_zero]

lemma FinCase.few_dual (F : FinCase h) (P : Plane) :
    Few fun y => y ∈ P.space ∧ HasSucc (koszulDualOp h) y := by
  obtain ⟨p,hp,he⟩ := P.equation
  have hr := (F.dual_restriction p).le.trans (succ_lt_top F.finite hp)
  apply (few_on_pairs F.dual_no_pred hr).mono
  rintro y _ ⟨hy,b,hb,ht⟩
  rw [he,LinearMap.mem_ker] at hy
  exact ⟨b,hb,ht,(mem_pencil_product _ _ _ _ hb).mpr ⟨ht,hy⟩⟩

/-- Linear family of rows obtained by contracting J on the left. -/
def rows (J : Pair) : V →ₗ[ℂ] V where
  toFun x := firstEval x J
  map_add' x x' := funext fun j => ev_shift x x' (colAt j J)
  map_smul' c x := first_eval_smul x c J

lemma rows_apply (J : Pair) (v : V) : rows J v = firstEval v J := rfl

lemma rows_at (J : Pair) (i : Fin 3) : rowAt i J ∈ LinearMap.range (rows J) :=
  ⟨unitV i,row_coordinate _ _⟩

lemma rows_pos (hn : J ≠ 0) : ∃ w, firstEval w J ≠ 0 := by
  obtain ⟨i,hi⟩ := nonzero_row hn
  exact ⟨unitV i,by rwa [row_coordinate]⟩

/-- Rank at least two. Under incidence at a nonzero vector this
amounts to rank exactly two. -/
def Nonproduct (J : Pair) : Prop := ¬ ∃ a b : V, J = tensorVecQ a b

lemma Incident.rank_two (H : Incident h u J) (hu : u ≠ 0) (hp : Nonproduct J) :
    Module.finrank ℂ (LinearMap.range (rows J)) = 2 := by
  obtain ⟨i,j,hi⟩ := two_rows H.nz hp
  have h₁ := rank_of_pair hi (rows_at J i) (rows_at J j)
  have h₂ : LinearMap.ker (rows J) ≠ ⊥ := by
    intro e
    have hm : u ∈ LinearMap.ker (rows J) := LinearMap.mem_ker.mpr H.kill
    rw [e,Submodule.mem_bot] at hm
    exact hu hm
  have h₃ := Submodule.one_le_finrank_iff.mpr h₂
  have h₄ := LinearMap.finrank_range_add_finrank_ker (rows J)
  rw [Module.finrank_fin_fun] at h₄
  exact le_antisymm (show Module.finrank ℂ (LinearMap.range (rows J)) ≤ 2 by
    have := Nat.add_le_add_left h₃ (Module.finrank ℂ (LinearMap.range (rows J)))
    exact Nat.le_of_succ_le_succ (this.trans_eq h₄)) h₁

lemma Incident.left_ker (H : Incident h u J) (hu : u ≠ 0) (hp : Nonproduct J) :
    LinearMap.ker (rows J) = ray u := by
  have e := LinearMap.finrank_range_add_finrank_ker (rows J)
  rw [H.rank_two hu hp,Module.finrank_fin_fun] at e
  exact line_rank (by omega) hu (LinearMap.mem_ker.mpr H.kill)

lemma rows_perp (J : Pair) (v : V) :
    v ∈ perp (LinearMap.range (rows J)) ↔ lastEval v J = 0 := by
  rw [mem_perp]
  constructor
  · intro he
    funext i
    exact he _ (rows_at J i)
  · rintro he _ ⟨a,rfl⟩
    rw [rows_apply,← ev_swap_pair,he,map_zero]


lemma Incident.right_exists (H : Incident h u J) (hu : u ≠ 0) (hp : Nonproduct J) :
    ∃ v, v ≠ 0 ∧ lastEval v J = 0 := by
  have hr := perp_rank (LinearMap.range (rows J))
  rw [H.rank_two hu hp] at hr
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (show
      1 ≤ Module.finrank ℂ (perp (LinearMap.range (rows J))) by omega))
  exact ⟨v,hne,(rows_perp _ _).mp hv⟩

lemma Incident.range_eq (H : Incident h u J) (hu : u ≠ 0) (hp : Nonproduct J)
    (hv : v ≠ 0) (he : lastEval v J = 0) :
    LinearMap.range (rows J) = LinearMap.ker (ev v) :=
  Submodule.eq_of_le_of_finrank_eq
    (fun _ hm => LinearMap.mem_ker.mpr (mem_perp.mp ((rows_perp _ _).mpr he) _ hm))
    ((H.rank_two hu hp).trans (plane_dim hv).symm)

lemma Incident.terminal_row (H : Incident h u J) (F : FinCase h) (hu : u ≠ 0)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9) :
    ∃ w, firstEval w J ≠ 0 ∧ ¬ HasSucc (koszulDualOp h) (firstEval w J) := by
  by_cases hp : Nonproduct J
  · let P : Plane := ⟨LinearMap.range (rows J),H.rank_two hu hp⟩
    obtain ⟨y,hy,hne,ht⟩ := (F.few_dual P).avoid P.rank.ge
    obtain ⟨w,hw⟩ := (show y ∈ LinearMap.range (rows J) from hy)
    rw [rows_apply] at hw
    exact ⟨w,by rwa [hw],by rw [hw]; exact fun hs => ht ⟨hy,hs⟩⟩
  unfold Nonproduct at hp
  obtain ⟨a,b,rfl⟩ := not_not.mp hp
  have ha : a ≠ 0 := by intro he; exact H.nz (by rw [he,tensor_zero_l])
  have hb : b ≠ 0 := by intro he; exact H.nz (by rw [he,tensor_zero_r])
  obtain ⟨w,hw⟩ := ev_surjective ha 1
  refine ⟨w,?_⟩
  rw [firstEval_tensor,ev_comm,hw,one_smul]
  refine ⟨hb,?_⟩
  rintro ⟨c,hc,he⟩
  rw [opKerQ_koszulDualOp] at he
  exact F.no_square hg hb (F.consecutive_square ha hb hc H.mem he)

lemma FinCase.cubic_upper (F : FinCase h) : dim h 3 ≤ 4 := by
  obtain ⟨u,L⟩ := F.last_source
  obtain ⟨J,H⟩ := F.incident L.source
  obtain ⟨w,hw⟩ := rows_pos H.nz
  obtain ⟨t,T⟩ := H.move F L hw
  exact (dim_le _ _ _).trans ((T.bound (by decide : 2 ≤ 2)).trans (F.pair_upper hw))

lemma FinCase.cubic_nine (F : FinCase h) (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9) :
    dim h 3 ≤ 3 := by
  obtain ⟨u,L⟩ := F.last_source
  obtain ⟨J,H⟩ := F.incident L.source
  obtain ⟨w,hw,ht⟩ := H.terminal_row F L.nz hg
  obtain ⟨t,T⟩ := H.move F L hw
  exact (dim_le _ _ _).trans ((T.bound (by decide : 2 ≤ 2)).trans (F.pair_exact ht).le)

/-- The lower bound from cutting once is always an equality in degree three. -/
theorem FinCase.cubic_dim (F : FinCase h) :
    dim h 3 = Module.finrank ℂ (GroundSpace1DOpenQ h 3) - 6 := by
  have e := growth_bound_generic h 2
  rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ,F.dimK] at e
  simp only [Nat.reduceAdd] at e
  rcases F.window with hg | hg
  · have he := F.cubic_nine hg
    omega
  · have he := F.cubic_upper
    omega

lemma FinCase.cubic_onto (F : FinCase h) (hy : Module.finrank ℂ (D h 3 y) = dim h 3) :
    Function.Surjective (cut h 2 y) := by
  have he := cut_rank_nullity h 2 y
  rw [hy,F.cubic_dim] at he
  simp only [Nat.reduceAdd] at he
  have hg : 6 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3) := by
    rcases F.window with h9 | h10 <;> omega
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [finrank_top,finrank_groundSpace1DOpenQ_two_eq_opKerQ,F.dimK]
  omega

lemma FinCase.good_onto (F : FinCase h) : Good fun y => Function.Surjective (cut h 2 y) := by
  obtain ⟨y,hy⟩ := exists_dim_eq h 3
  exact ⟨Stable.surj (L := cut h 2) (curve_cut h 2),y,F.cubic_onto hy⟩

lemma FinCase.both_onto (F : FinCase h) :
    ∃ y, y ≠ 0 ∧ Function.Surjective (cut h 2 y) ∧ Function.Surjective (cut (revOp h) 2 y) :=
  Good.nonzero.meet (F.good_onto.both F.reverse.good_onto)

lemma FinCase.cubic_both (F : FinCase h) :
    dim h 2 = 3 ∧ dim (revOp h) 2 = 3 ∧
    dim h 3 = Module.finrank ℂ (GroundSpace1DOpenQ h 3) - 6 ∧
    dim (revOp h) 3 = Module.finrank ℂ (GroundSpace1DOpenQ h 3) - 6 :=
  ⟨F.pair_dim,F.reverse.pair_dim,F.cubic_dim,
    by rw [F.reverse.cubic_dim,finrank_gs_revOp_b4]⟩

theorem FinCase.common_plane (F : FinCase h) :
    ∃ y : V, y ≠ 0 ∧
      Module.finrank ℂ (D h 2 y) = 3 ∧ Module.finrank ℂ (D (revOp h) 2 y) = 3 ∧
      Module.finrank ℂ (D h 3 y) = Module.finrank ℂ (GroundSpace1DOpenQ h 3) - 6 ∧
      Module.finrank ℂ (D (revOp h) 3 y) = Module.finrank ℂ (GroundSpace1DOpenQ h 3) - 6 := by
  obtain ⟨y,hy,h₂,h₂',h₃,h₃'⟩ := Good.nonzero.meet ((good_cut h 2).both
    ((good_cut (revOp h) 2).both ((good_cut h 3).both (good_cut (revOp h) 3))))
  obtain ⟨e,f,g,k⟩ := F.cubic_both
  exact ⟨y,hy,h₂.trans e,h₂'.trans f,h₃.trans g,h₃'.trans k⟩

end
end QR3

open QBoundary

/-- Both generic boundary dimensions, in both chain orientations. -/
theorem qutrit_dimK_six_generic_d2_d3 (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    dim h 2 = 3 ∧ dim (revOp h) 2 = 3 ∧
      ((Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9 ∧ dim h 3 = 3 ∧ dim (revOp h) 3 = 3) ∨
       (Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10 ∧ dim h 3 = 4 ∧ dim (revOp h) 3 = 4)) := by
  let F : QR3.FinCase h := ⟨hk,hn⟩
  obtain ⟨e,f,g,k⟩ := F.cubic_both
  refine ⟨e,f,?_⟩
  rcases F.window with he | he
  · exact Or.inl ⟨he,by omega,by omega⟩
  · exact Or.inr ⟨he,by omega,by omega⟩

end PU2
