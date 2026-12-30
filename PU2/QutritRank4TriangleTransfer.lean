module

public import PU2.QutritRank4TriangleLine

@[expose] public section


/-!
# The common kernel of the two boundary images

When both images have dimension two, the first column and the last row
have the same three-dimensional kernel inside K. It is precisely the
strict upper triangle. In particular every first column determines the
last row and conversely. We also record that the middle entry vanishes
on this common kernel.
-/

namespace PU2
namespace QBranch
namespace Balanced
open QBoundary QFront
open scoped BigOperators Matrix
noncomputable section
variable {h : TwoQuditOp 3}

def middle (D : Balanced h) : Pair →ₗ[ℂ] ℂ := (ev D.τ).comp (firstEval D.τ)

lemma middle_apply (D : Balanced h) (M : Pair) : D.middle M = ev D.τ (firstEval D.τ M) :=
  rfl

lemma middle_tensor (D : Balanced h) (x y : V) :
    D.middle (tensorVecQ x y) = ev D.τ x * ev D.τ y := by
  rw [middle_apply,firstEval_tensor,map_smul,smul_eq_mul]

def strictPart (D : Balanced h) :=
  (inLeft h D.β ⊓ inRight h D.α) ⊓ LinearMap.ker D.middle

lemma strict_product (D : Balanced h) {x y : V} (he : tensorVecQ x y ∈ opKerQ h)
    (hx : x ∈ D.X) (hy : y ∈ D.Y) (ht : ev D.τ x = 0 ∨ ev D.τ y = 0) :
    tensorVecQ x y ∈ D.strictPart :=
  ⟨⟨⟨he,first_eval_zero ((D.zeroB _).mpr hx)⟩,⟨he,last_eval_zero ((D.zeroA _).mpr hy)⟩⟩,
    LinearMap.mem_ker.mpr ((D.middle_tensor x y).trans (mul_eq_zero.mpr ht))⟩

lemma strict_at (D : Balanced h) : tensorVecQ D.a D.t ∈ D.strictPart :=
  D.strict_product D.e_at D.a_X D.t_Y (Or.inl D.τa)

lemma strict_ab (D : Balanced h) : tensorVecQ D.a D.b ∈ D.strictPart :=
  D.strict_product D.e_ab D.a_X D.b_Y (Or.inl D.τa)

lemma strict_tb (D : Balanced h) : tensorVecQ D.t D.b ∈ D.strictPart :=
  D.strict_product D.e_tb D.t_X D.b_Y (Or.inr D.τb)

lemma strict_ge (D : Balanced h) : 3 ≤ Module.finrank ℂ D.strictPart :=
  rank_of_triple (triple_products D.basis3.ab D.basis3.ab D.basis3.bc D.hb)
    D.strict_at D.strict_ab D.strict_tb

lemma first_kernel (D : Balanced h) : D.strictPart = inLeft h D.β := by
  have hle : D.strictPart ≤ inLeft h D.β := fun _ hm => hm.1.1
  have hr : Module.finrank ℂ (inLeft h D.β) = 3 := D.S.B_two D.rb
  exact Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (hr.le.trans D.strict_ge))

lemma last_kernel (D : Balanced h) : D.strictPart = inRight h D.α := by
  have hle : D.strictPart ≤ inRight h D.α := fun _ hm => hm.1.2
  have hr : Module.finrank ℂ (inRight h D.α) = 3 := D.S.A_two D.ra
  exact Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (hr.le.trans D.strict_ge))

lemma strict_rank (D : Balanced h) : Module.finrank ℂ D.strictPart = 3 := by
  rw [D.first_kernel]
  exact D.S.B_two D.rb

lemma strict_left (D : Balanced h) {M : Pair} (hm : M ∈ opKerQ h)
    (he : firstEval D.β M = 0) : M ∈ D.strictPart := by
  rw [D.first_kernel]
  exact ⟨hm,LinearMap.mem_ker.mpr he⟩

lemma strict_right (D : Balanced h) {M : Pair} (hm : M ∈ opKerQ h)
    (he : lastEval D.α M = 0) : M ∈ D.strictPart := by
  rw [D.last_kernel]
  exact ⟨hm,LinearMap.mem_ker.mpr he⟩

lemma zero_left (D : Balanced h) {M : Pair} (hm : M ∈ D.strictPart) :
    firstEval D.β M = 0 := LinearMap.mem_ker.mp hm.1.1.2

lemma zero_right (D : Balanced h) {M : Pair} (hm : M ∈ D.strictPart) :
    lastEval D.α M = 0 := LinearMap.mem_ker.mp hm.1.2.2

lemma zero_mid (D : Balanced h) {M : Pair} (hm : M ∈ D.strictPart) : D.middle M = 0 :=
  LinearMap.mem_ker.mp hm.2

lemma transfer (D : Balanced h) {M N : Pair} (hm : M ∈ opKerQ h) (hn : N ∈ opKerQ h)
    (c : ℂ) (he : lastEval D.α M = c • lastEval D.α N) :
    firstEval D.β M = c • firstEval D.β N := by
  have hh := D.zero_left (D.strict_right ((opKerQ h).sub_mem hm
    ((opKerQ h).smul_mem c hn)) (by rw [map_sub,map_smul,he,sub_self]))
  rwa [map_sub,map_smul,sub_eq_zero] at hh

lemma transfer' (D : Balanced h) {M N : Pair} (hm : M ∈ opKerQ h) (hn : N ∈ opKerQ h)
    (c : ℂ) (he : firstEval D.β M = c • firstEval D.β N) :
    lastEval D.α M = c • lastEval D.α N := by
  have hh := D.zero_right (D.strict_left ((opKerQ h).sub_mem hm
    ((opKerQ h).smul_mem c hn)) (by rw [map_sub,map_smul,he,sub_self]))
  rwa [map_sub,map_smul,sub_eq_zero] at hh

lemma transfer_eq (D : Balanced h) {M N : Pair} (hm : M ∈ opKerQ h) (hn : N ∈ opKerQ h)
    (he : lastEval D.α M = lastEval D.α N) : firstEval D.β M = firstEval D.β N := by
  simpa using D.transfer hm hn 1 (by rwa [one_smul])

lemma transfer'_eq (D : Balanced h) {M N : Pair} (hm : M ∈ opKerQ h) (hn : N ∈ opKerQ h)
    (he : firstEval D.β M = firstEval D.β N) : lastEval D.α M = lastEval D.α N := by
  simpa using D.transfer' hm hn 1 (by rwa [one_smul])

lemma transfer_mid (D : Balanced h) {M N : Pair} (hm : M ∈ opKerQ h) (hn : N ∈ opKerQ h)
    (he : lastEval D.α M = lastEval D.α N) : D.middle M = D.middle N := by
  have hh := D.zero_mid (D.strict_right ((opKerQ h).sub_mem hm hn)
    (by rw [map_sub,he,sub_self]))
  rwa [map_sub,sub_eq_zero] at hh

lemma first_iff_last (D : Balanced h) {M : Pair} (hm : M ∈ opKerQ h) :
    firstEval D.β M = 0 ↔ lastEval D.α M = 0 :=
  ⟨fun he => D.zero_right (D.strict_left hm he),fun he => D.zero_left (D.strict_right hm he)⟩

lemma column_in (D : Balanced h) {M : Pair} (hm : M ∈ opKerQ h) :
    lastEval D.α M ∈ D.A := D.S.A_mem hm

lemma row_in (D : Balanced h) {M : Pair} (hm : M ∈ opKerQ h) :
    firstEval D.β M ∈ D.B := D.S.B_mem hm

lemma column_cross (D : Balanced h) (M : Pair) :
    ev D.β (lastEval D.α M) = ev D.α (firstEval D.β M) := D.S.cross _

lemma X_target_Y (D : Balanced h) {x y : V} (hx : x ≠ 0) (hm : x ∈ D.X)
    (he : tensorVecQ x y ∈ opKerQ h) : y ∈ D.Y := by
  have hz := (D.first_iff_last he).mp (LinearMap.mem_ker.mp
    (first_eval_zero ((D.zeroB _).mpr hm)))
  rw [lastEval_tensor] at hz
  exact (D.zeroA _).mp ((smul_eq_zero.mp hz).resolve_right hx)

lemma Y_source_X (D : Balanced h) {x y : V} (hy : y ≠ 0) (hm : y ∈ D.Y)
    (he : tensorVecQ x y ∈ opKerQ h) : x ∈ D.X := by
  have hz := (D.first_iff_last he).mpr (LinearMap.mem_ker.mp
    (last_eval_zero ((D.zeroA _).mpr hm)))
  rw [firstEval_tensor] at hz
  exact (D.zeroB _).mp ((smul_eq_zero.mp hz).resolve_right hy)

lemma X_succ_le (D : Balanced h) {x : V} (hm : x ∈ D.X) (ha : x ∉ ray D.a) :
    succ h x ≤ ray D.b := by
  have hx : x ≠ 0 := fun he => ha (he.symm ▸ Submodule.zero_mem _)
  intro y he
  have he' : tensorVecQ x y ∈ opKerQ h := he
  have ht := D.zero_mid (D.strict_left he' (LinearMap.mem_ker.mp
    (first_eval_zero ((D.zeroB _).mpr hm))))
  rw [middle_tensor] at ht
  have hn : ev D.τ x ≠ 0 := fun hh => ha (D.axis_a hh ((D.zeroB _).mpr hm))
  exact D.axis_b ((D.zeroA _).mpr (D.X_target_Y hx hm he'))
    ((mul_eq_zero.mp ht).resolve_left hn)

lemma X_succ (D : Balanced h) {x : V} (hm : x ∈ D.X) (ha : x ∉ ray D.a) :
    succ h x = ray D.b :=
  le_antisymm (D.X_succ_le hm ha) ((ray_le_iff _ _).mpr ((D.e_X _).mpr hm))

lemma Y_pred (D : Balanced h) {y : V} (hm : y ∈ D.Y) (hb : y ∉ ray D.b) :
    pred h y = ray D.a := by
  have h' : y ∈ D.reverse.X := D.reverse_X.symm ▸ hm
  have hh := D.reverse.X_succ h' hb
  rwa [succ_rev] at hh

lemma t_succ (D : Balanced h) : succ h D.t = ray D.b :=
  D.X_succ D.t_X (fun he => ne_ray_of_li D.basis3.ab (ray_of_mem D.ht he).symm)

lemma t_pred (D : Balanced h) : pred h D.t = ray D.a :=
  D.Y_pred D.t_Y (fun he => ne_ray_of_li D.basis3.bc (ray_of_mem D.ht he))

lemma b_small (D : Balanced h) : Module.finrank ℂ (succ h D.b) ≤ 1 :=
  D.T.P.succ_b_small D.hn

lemma a_small (D : Balanced h) : Module.finrank ℂ (pred h D.a) ≤ 1 :=
  D.T.P.pred_a_small D.hn

lemma succ_b_B (D : Balanced h) : succ h D.b ≤ D.B := D.S.succ_b_B
lemma pred_a_A (D : Balanced h) : pred h D.a ≤ D.A := D.S.pred_a_A

lemma b_terminal (D : Balanced h) (he : D.B = D.X) : ¬ HasSucc h D.b :=
  D.S.b_terminal_of_B_X he.le

lemma a_initial (D : Balanced h) (he : D.A = D.Y) : ¬ HasPred h D.a :=
  D.S.a_initial_of_A_Y he.le

lemma after_b (D : Balanced h) {v : V} (hv : v ≠ 0) (he : tensorVecQ D.b v ∈ opKerQ h) :
    v ∈ D.B ∧ v ∉ D.X ∧ v ∉ D.Y :=
  ⟨D.succ_b_B he,D.T.P.no_b_X D.hn hv he,
    fun hy => D.b_out (D.Y_source_X hv hy he)⟩

lemma before_a (D : Balanced h) {v : V} (hv : v ≠ 0) (he : tensorVecQ v D.a ∈ opKerQ h) :
    v ∈ D.A ∧ v ∉ D.Y ∧ v ∉ D.X :=
  ⟨D.pred_a_A he,D.T.P.no_Y_a D.hn hv he,
    fun hx => D.a_out (D.X_target_Y hv hx he)⟩

lemma a_in_B (D : Balanced h) (hp : HasPred h D.a) : D.a ∈ D.B := by
  obtain ⟨v,hv,he⟩ := hp
  exact D.S.B_target (D.before_a hv he).2.2 he

lemma b_in_A (D : Balanced h) (hp : HasSucc h D.b) : D.b ∈ D.A := by
  obtain ⟨v,hv,he⟩ := hp
  exact D.S.A_source (D.after_b hv he).2.2 he

lemma before_ne (D : Balanced h) {v : V} (_hv : v ≠ 0) (he : tensorVecQ v D.a ∈ opKerQ h) :
    ray v ≠ ray D.b := by
  intro hh
  exact D.T.P.no_return D.hn (ray_edge he hh rfl)

lemma after_ne (D : Balanced h) {v : V} (_hv : v ≠ 0) (he : tensorVecQ D.b v ∈ opKerQ h) :
    ray v ≠ ray D.a := by
  intro hh
  exact D.T.P.no_return D.hn (ray_edge he rfl hh)

lemma before_li (D : Balanced h) {v : V} (hv : v ≠ 0) (he : tensorVecQ v D.a ∈ opKerQ h) :
    LinearIndependent ℂ ![v,D.b] := li_of_ne_ray hv D.hb (D.before_ne hv he)

lemma after_li (D : Balanced h) {v : V} (hv : v ≠ 0) (he : tensorVecQ D.b v ∈ opKerQ h) :
    LinearIndependent ℂ ![v,D.a] := li_of_ne_ray hv D.ha (D.after_ne hv he)

lemma end_li (D : Balanced h) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h) :
    LinearIndependent ℂ ![u,v] := by
  apply li_of_ne_ray hu hv
  intro hr
  exact no_three_cycle D.hn hu D.ha D.hb he D.e_ab (ray_edge hf rfl hr.symm)


lemma ends_A (D : Balanced h) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h)
    {s : V} (hs : s ∈ D.A) : ∃ a b : ℂ, s = a • u + b • D.b :=
  mix_of_mem (D.before_li hu he) D.a_rank (D.before_a hu he).1 (D.b_in_A ⟨v,hv,hf⟩) hs

lemma ends_B (D : Balanced h) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h)
    {s : V} (hs : s ∈ D.B) : ∃ a b : ℂ, s = a • v + b • D.a :=
  mix_of_mem (D.after_li hv hf) D.b_rank (D.after_b hv hf).1 (D.a_in_B ⟨u,hu,he⟩) hs

lemma ends_mid_zero (D : Balanced h) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h)
    {M : Pair} (hm : M ∈ opKerQ h) : D.middle M = 0 := by
  have hn := mt (D.zeroA v).mp (D.after_b hv hf).2.2
  obtain ⟨a,b,hc⟩ := D.ends_A hu hv he hf (D.column_in hm)
  let N := a • tensorVecQ u D.a + (b / ev D.α v) • tensorVecQ D.b v
  have hN : N ∈ opKerQ h := Submodule.add_mem _ (Submodule.smul_mem _ _ he)
    (Submodule.smul_mem _ _ hf)
  have hh : lastEval D.α M = lastEval D.α N := by
    rw [hc]
    unfold N
    rw [map_add,map_smul,map_smul,lastEval_tensor,lastEval_tensor,D.αa,one_smul,
      smul_smul,div_mul_cancel₀ _ hn]
  rw [D.transfer_mid hm hN hh]
  simp [N,middle_tensor,D.τa,D.τb]

lemma long_end_zero (D : Balanced h) {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h)
    (hg : tensorVecQ v w ∈ opKerQ h) : ev D.τ v = 0 := by
  have hz := D.ends_mid_zero hu hv he hf hg
  rw [D.middle_tensor] at hz
  have hwX : w ∉ D.X := D.T.no_b_return D.hn hv hw hf hg
  have hwB : w ∈ D.B := D.S.B_target (D.after_b hv hf).2.1 hg
  obtain ⟨a,b,hw'⟩ := D.ends_B hu hv he hf hwB
  have ha : a ≠ 0 := by
    intro h0
    rw [h0,zero_smul,zero_add] at hw'
    exact hwX (hw'.symm ▸ D.X.smul_mem b D.a_X)
  rw [hw',map_add,map_smul,map_smul,D.τa,smul_zero,add_zero,smul_eq_mul] at hz
  rcases mul_eq_zero.mp hz with hh|hh
  · exact hh
  exact (mul_eq_zero.mp hh).resolve_left ha

lemma in_ab_of_tau_zero (D : Balanced h) {v : V} (hv : ev D.τ v = 0) :
    v ∈ (Plane.through D.basis3.ac).space := by
  let P := Plane.through D.basis3.ac
  have he := D.expand v
  rw [hv,zero_smul,add_zero] at he
  rw [he]
  exact P.space.add_mem (P.space.smul_mem _ (Plane.through_left D.basis3.ac))
    (P.space.smul_mem _ (Plane.through_right D.basis3.ac))

lemma tau_ne (D : Balanced h) : D.τ ≠ 0 :=
  Pencil.nonzero_ev (show ev D.τ D.t ≠ 0 by rw [D.τt]; exact one_ne_zero)

end
end Balanced
end QBranch
end PU2
