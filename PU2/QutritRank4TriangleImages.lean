module

public import PU2.QutritRank4RestrictedDrop

@[expose] public section


/-!
# The incident triangle and its two coordinate images

In the basis a,t,b the allowed pairs include at, ab and tb. A and B
are the images of the first column and the last row of K in this
basis. They have dimension at most two. If all length-four words start
in a common plane, the first pair of every length-five word is already
in its binary square and the length-seven test suffices.
-/

namespace PU2
namespace QBranch
open QBoundary QFront QEnd
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3}

lemma binary_prefix (h : TwoQuditOp 3) (S : Submodule ℂ V)
    (ha : ∀ Φ : GroundSpace1DOpenQ h 4, Φ ∈ restrictFirst h 4 S) :
    subKernelPQ h 0 3 ≤ opKerQ h ⊓ tensorSubspace S S := by
  apply le_inf (subKernelPQ_le_opKerQ h 0 3)
  rw [subKernelPQ,Submodule.span_le]
  rintro _ ⟨ψ,hψ,a,b,rfl⟩
  let Φ : GroundSpace1DOpenQ h 5 := ⟨ψ,hψ⟩
  let M : Pair := fun p => ψ (patch2 0 3 a b p)
  apply (mem_tensorSubspace_iff_slices S S M).mpr
  constructor
  · intro j
    let Ψ := dropLast h 4 (b 2) Φ
    have he : (fun i => M (i,j)) = letter Ψ.val ![j,b 0,b 1] := by
      funext i
      change ψ (patch2 0 3 a b (i,j)) =
        ψ (Fin.snoc (Fin.cons i ![j,b 0,b 1]) (b 2))
      apply congrArg ψ
      ext k
      fin_cases k <;> rfl
    rw [he]
    exact mem_first.mp (ha Ψ) _
  · intro i
    let Ψ : GroundSpace1DOpenQ h 4 :=
      ⟨front ψ i,cons_mem_groundSpace1DOpenQ hψ i⟩
    have he : (fun j => M (i,j)) = letter Ψ.val b := by
      funext j
      change ψ (patch2 0 3 a b (i,j)) = ψ (Fin.cons i (Fin.cons j b))
      apply congrArg ψ
      ext k
      fin_cases k <;> rfl
    rw [he]
    exact mem_first.mp (ha Ψ) _

theorem prefix_plane_seven {S : Submodule ℂ V} (hr : Module.finrank ℂ S = 2)
    (ha : ∀ Φ : GroundSpace1DOpenQ h 4, Φ ∈ restrictFirst h 4 S)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  have he := (Submodule.finrank_mono (binary_prefix h S ha)).trans
    (binary_kernel_bound hn S hr)
  exact hn (subKernelPQ_dim_le_two_ff h 0 3 he hf)

lemma cut_nonzero_of_seven (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 7)
    {w : V} (hw : w ≠ 0) : ∃ Φ : GroundSpace1DOpenQ h 4, cut h 3 w Φ ≠ 0 := by
  by_contra! hh
  apply hn
  apply prefix_plane_seven (plane_dim hw) _ hf
  intro Φ
  rw [restrict_plane,D_succ, LinearMap.mem_ker]
  exact hh Φ

lemma fiber_four_step {u v : V} (hu : u ≠ 0) (hs : succ h u ≤ ray v)
    (hf : fiber h 3 v = ⊥) : fiber h 4 u = ⊥ := by
  have hh : restrictFirst h 3 (succ h u) = ⊥ :=
    le_bot_iff.mp ((restrict_mono (h := h) hs 3).trans hf.le)
  have hr := fiber_rank h 2 hu
  rw [hh,finrank_bot] at hr
  exact (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; exact hr.symm)).symm

lemma fiber_three_step {u v : V} (hu : u ≠ 0) (hs : succ h u ≤ ray v)
    (hf : fiber h 2 v = ⊥) : fiber h 3 u = ⊥ := by
  have hh : restrictFirst h 2 (succ h u) = ⊥ :=
    le_bot_iff.mp ((restrict_mono (h := h) hs 2).trans hf.le)
  have hr := fiber_rank h 1 hu
  rw [hh,finrank_bot] at hr
  exact (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; exact hr.symm)).symm

namespace Triangle

structure Sides (T : Triangle h) where
  hk : Module.finrank ℂ (opKerQ h) = 5
  hn : ¬ ∀ L, IsFF1DOpenQ h L
  α : V
  β : V
  kerY : T.P.Y = LinearMap.ker (ev α)
  kerX : T.P.X = LinearMap.ker (ev β)
  normA : ev α T.P.a = 1
  normB : ev β T.P.b = 1

lemma sides (T : Triangle h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : Nonempty T.Sides := by
  obtain ⟨α,hy,ha⟩ := equation_at T.P.Y T.P.out_dim (T.P.a_outside hn)
  obtain ⟨β,hx,hb⟩ := equation_at T.P.X T.P.in_dim (T.P.b_outside hn)
  exact ⟨⟨hk,hn,α,β,hy,hx,ha,hb⟩⟩

namespace Sides
variable {T : Triangle h}

def reverse (S : T.Sides) : T.reverse.Sides where
  hk := rev_rank h S.hk
  hn := not_all_rev S.hn
  α := S.β
  β := S.α
  kerY := T.reverse_Y.trans S.kerX
  kerX := T.reverse_X.trans S.kerY
  normA := S.normB
  normB := S.normA

def A (S : T.Sides) : Submodule ℂ V := (opKerQ h).map (lastEval S.α)
def B (S : T.Sides) : Submodule ℂ V := (opKerQ h).map (firstEval S.β)

lemma reverse_A (S : T.Sides) : S.reverse.A = S.B := flip_image' h S.β
lemma reverse_B (S : T.Sides) : S.reverse.B = S.A := flip_image h S.α

lemma zeroA (S : T.Sides) (x : V) : ev S.α x = 0 ↔ x ∈ T.P.Y := by
  rw [S.kerY,LinearMap.mem_ker]

lemma zeroB (S : T.Sides) (x : V) : ev S.β x = 0 ↔ x ∈ T.P.X := by
  rw [S.kerX,LinearMap.mem_ker]

lemma α_ne (S : T.Sides) : S.α ≠ 0 := Pencil.nonzero_ev
  (show ev S.α T.P.a ≠ 0 by rw [S.normA]; exact one_ne_zero)

lemma β_ne (S : T.Sides) : S.β ≠ 0 := Pencil.nonzero_ev
  (show ev S.β T.P.b ≠ 0 by rw [S.normB]; exact one_ne_zero)

lemma αt (S : T.Sides) : ev S.α T.t = 0 := (S.zeroA _).mpr T.t_Y
lemma αb (S : T.Sides) : ev S.α T.P.b = 0 := (S.zeroA _).mpr T.b_Y
lemma βt (S : T.Sides) : ev S.β T.t = 0 := (S.zeroB _).mpr T.t_X
lemma βa (S : T.Sides) : ev S.β T.P.a = 0 := (S.zeroB _).mpr T.incident

lemma A_mem (S : T.Sides) {M : Pair} (hm : M ∈ opKerQ h) : lastEval S.α M ∈ S.A :=
  ⟨_,hm,rfl⟩

lemma B_mem (S : T.Sides) {M : Pair} (hm : M ∈ opKerQ h) : firstEval S.β M ∈ S.B :=
  ⟨_,hm,rfl⟩

lemma cross (S : T.Sides) (M : Pair) :
    ev S.β (lastEval S.α M) = ev S.α (firstEval S.β M) := ev_swap_pair _ _ _

lemma B_three (S : T.Sides) : 3 ≤ Module.finrank ℂ (inLeft h S.β) :=
  fork_rank_bound (Y := ⟨T.P.Y,T.P.out_dim⟩) (T.frame S.hn).ab T.P.hb
    (fun _ hy => ⟨hy,first_eval_zero S.βa⟩) ⟨T.tbE,first_eval_zero S.βt⟩

lemma B_bound (S : T.Sides) : Module.finrank ℂ S.B ≤ 2 := by
  have hr := left_plus_image h S.β
  rw [S.hk] at hr
  exact (show ∀ a b : ℕ, 3 ≤ b → a+b = 5 → a ≤ 2 by omega) _ _ S.B_three hr

lemma A_bound (S : T.Sides) : Module.finrank ℂ S.A ≤ 2 := by
  rw [← S.reverse_B]
  exact S.reverse.B_bound

lemma B_two (S : T.Sides) (hr : Module.finrank ℂ S.B = 2) :
    Module.finrank ℂ (inLeft h S.β) = 3 :=
  double_rank_three S.hk hr

lemma A_two (S : T.Sides) (hr : Module.finrank ℂ S.A = 2) :
    Module.finrank ℂ (inRight h S.α) = 3 := by
  have he := right_plus_image h S.α
  unfold A at hr
  rw [S.hk,hr] at he
  omega

lemma B_target (S : T.Sides) {x y : V} (hx : x ∉ T.P.X)
    (he : tensorVecQ x y ∈ opKerQ h) : y ∈ S.B :=
  first_eval_image he (mt (S.zeroB _).mp hx)

lemma A_source (S : T.Sides) {x y : V} (hy : y ∉ T.P.Y)
    (he : tensorVecQ x y ∈ opKerQ h) : x ∈ S.A :=
  last_eval_image he (mt (S.zeroA _).mp hy)

lemma succ_b_B (S : T.Sides) : succ h T.P.b ≤ S.B :=
  fun _ he => S.B_target (T.P.b_outside S.hn) he

lemma pred_a_A (S : T.Sides) : pred h T.P.a ≤ S.A :=
  fun _ he => S.A_source (T.P.a_outside S.hn) he

lemma b_terminal_of_B_X (S : T.Sides) (hs : S.B ≤ T.P.X) : ¬ HasSucc h T.P.b := by
  rintro ⟨y,hy,he⟩
  exact T.P.no_b_X S.hn hy he (hs (S.succ_b_B he))

lemma a_initial_of_A_Y (S : T.Sides) (hs : S.A ≤ T.P.Y) : ¬ HasPred h T.P.a := by
  rintro ⟨x,hx,he⟩
  exact T.P.no_Y_a S.hn hx he (hs (S.pred_a_A he))

lemma B_plane_iff (S : T.Sides) : S.B ≤ T.P.Y ↔ S.A ≤ T.P.X := by
  constructor
  · intro hb
    rintro _ ⟨M,hm,rfl⟩
    rw [← S.zeroB,S.cross]
    exact (S.zeroA _).mpr (hb (S.B_mem hm))
  · intro ha
    rintro _ ⟨M,hm,rfl⟩
    rw [← S.zeroA,← S.cross]
    exact (S.zeroB _).mpr (ha (S.A_mem hm))

lemma any_B_line (S : T.Sides) (hf : IsFF1DOpenQ h 7) :
    ∃ y ∈ S.B, y ≠ 0 := by
  obtain ⟨Φ,hΦ⟩ := cut_nonzero_of_seven S.hn hf S.β_ne
  have he : cut h 3 S.β Φ ∈ restrictFirst h 3 S.B := cut_image_mem _ _
  by_contra! hzero
  have hbot : S.B = ⊥ := by
    apply le_antisymm _ bot_le
    exact fun y hy => hzero y hy
  rw [hbot,restrict_bot,Submodule.mem_bot] at he
  exact hΦ he

lemma B_lower (S : T.Sides) (hf : IsFF1DOpenQ h 7) : 1 ≤ Module.finrank ℂ S.B := by
  obtain ⟨v,hm,hv⟩ := S.any_B_line hf
  apply Submodule.one_le_finrank_iff.mpr
  intro he
  rw [he,Submodule.mem_bot] at hm
  exact hv hm

lemma A_lower (S : T.Sides) (hf : IsFF1DOpenQ h 7) : 1 ≤ Module.finrank ℂ S.A := by
  rw [← S.reverse_B]
  exact S.reverse.B_lower ((isFF1DOpenQ_revOp_iff _ _).mpr hf)

lemma B_nonzero_fiber (S : T.Sides) (hf : IsFF1DOpenQ h 7)
    {v : V} (he : S.B = ray v) : fiber h 3 v ≠ ⊥ := by
  obtain ⟨Φ,hΦ⟩ := cut_nonzero_of_seven S.hn hf S.β_ne
  have hh : cut h 3 S.β Φ ∈ restrictFirst h 3 S.B := cut_image_mem _ _
  rw [he] at hh
  intro hb
  change cut h 3 S.β Φ ∈ fiber h 3 v at hh
  rw [hb,Submodule.mem_bot] at hh
  exact hΦ hh

lemma B_point_in_X (S : T.Sides) (hf : IsFF1DOpenQ h 7) {v : V} (hv : v ≠ 0)
    (he : S.B = ray v) : v ∈ T.P.X := by
  by_contra ho
  have hno : ¬ HasSucc h v := by
    rintro ⟨u,hu,hed⟩
    have hr := S.B_target ho hed
    rw [he] at hr
    exact no_loop S.hn hv (ray_edge hed rfl (ray_of_mem hu hr))
  exact S.B_nonzero_fiber hf he (fiber_terminal h hv hno 1)

lemma B_point_branches (S : T.Sides) (hf : IsFF1DOpenQ h 7) {v : V} (hv : v ≠ 0)
    (he : S.B = ray v) : Module.finrank ℂ (succ h v) = 2 := by
  have hm := S.B_point_in_X hf hv he
  have ht := S.b_terminal_of_B_X (he ▸ (ray_le_iff v T.P.X).mpr hm)
  apply le_antisymm (succ_lt_top S.hn hv)
  by_contra! hl
  have hs := eq_line_of_rank_le_one (by omega : Module.finrank ℂ (succ h v) ≤ 1)
    T.P.hb ((mem_succ _ _ _).mpr hm)
  exact S.B_nonzero_fiber hf he (fiber_one_step h hv hs.le T.P.hb ht 0)


/-- Reset the source of the triangle to the exceptional row direction.
The normal of X is unchanged since the target b is unchanged. -/
lemma center_B (S : T.Sides) (hf : IsFF1DOpenQ h 7)
    (hr : Module.finrank ℂ S.B = 1) :
    ∃ (U : Triangle h) (R : U.Sides), R.B = ray U.P.a := by
  obtain ⟨v,hm,hv⟩ := S.any_B_line hf
  have he : S.B = ray v := eq_line_of_rank_le_one hr.le hv hm
  let Q : BranchPair h :=
    ⟨v,T.P.b,hv,T.P.hb,S.B_point_branches hf hv he,T.P.in_dim⟩
  have hi : Q.a ∈ Q.X := S.B_point_in_X hf hv he
  obtain ⟨u,hu,hat,htb⟩ := Q.middle
  let U : Triangle h := ⟨Q,hi,u,hu,hat,htb⟩
  obtain ⟨α,hy,hα⟩ := equation_at Q.Y Q.out_dim (Q.a_outside S.hn)
  let R : U.Sides := ⟨S.hk,S.hn,α,S.β,hy,S.kerX,hα,S.normB⟩
  exact ⟨U,R,he⟩

lemma centered_B_rev (S : T.Sides) (he : S.B = ray T.P.a) :
    S.reverse.A = ray T.reverse.P.b := S.reverse_A.trans he

lemma centered_A_rev (S : T.Sides) (he : S.A = ray T.P.b) :
    S.reverse.B = ray T.reverse.P.a := S.reverse_B.trans he

lemma image_options (S : T.Sides) (hf : IsFF1DOpenQ h 7) :
    (Module.finrank ℂ S.A = 2 ∧ Module.finrank ℂ S.B = 2) ∨
      Module.finrank ℂ S.A = 1 ∨ Module.finrank ℂ S.B = 1 := by
  have ha := S.A_lower hf
  have hb := S.B_lower hf
  have ha' := S.A_bound
  have hb' := S.B_bound
  omega

end Sides
end Triangle
end
end QBranch
end PU2
