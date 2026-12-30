module

public import PU2.QutritRank3ProductPencil

@[expose] public section


/-!
# Existence of moving planes on the nine stratum

Every plane contains a source. With unique predecessors, finitely
many last sources would propagate backwards to give only finitely many
sources, since every path is shorter than a fixed death length.

For a product relation a ⊗ b, nonzero targets in ker b have distinct
predecessors. Only finitely many of these predecessors lie in ker a.
Moreover, outside ker a, a source in ker b has an edge inside ker b.
There are only finitely many such internal edges. Removing these
exceptions and the possible branching source gives the required
infinite family.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open QPoly

variable {a b : V}

theorem FinCase.many_sources (F : FinCase h) : ¬ Few (HasSucc h) := by
  intro hh
  obtain ⟨z,hz,ha⟩ := Good.nonzero.meet (good_avoid hh)
  obtain ⟨x,hx,hn,hs⟩ := F.plane_source (plane_dim hz).ge
  exact ha x hn hs (LinearMap.mem_ker.mp hx)

lemma last_of_stop (hu : u ≠ 0) (hs : Stops h 1 u) : LastSource h u := by
  refine ⟨hu,starts_source hs.1,?_⟩
  intro v hv he hv'
  exact hs.2 (starts_prepend hu he ((starts_one hv).mpr hv'))

lemma stop_of_last (H : LastSource h u) : Stops h 1 u := by
  refine ⟨(starts_one H.nz).mpr H.source,?_⟩
  intro hs
  obtain ⟨v,hv,ht,he⟩ := starts_next hs
  exact H.terminal v hv he (starts_source ht)

lemma few_starts_at_death (hf : ¬ IsFF1DOpenQ h m) (hle : m ≤ n+1) : Few (Starts h n) := by
  apply Few.no_points
  rintro _ _ ⟨p,_⟩
  exact hf (isFF1DOpenQ_mono hle (QRecord.path_ff p))

lemma few_backwards (hp : NoPred h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hs : Few (Stops h n)) : Few (Starts h n) := by
  obtain ⟨m,hm⟩ := not_forall.mp hn
  exact starts_few_backwards hp (Nat.le_add_right n m) hs
    (few_starts_at_death hm (by omega))

theorem FinCase.many_last (F : FinCase h) (hp : NoPred h) : ¬ Few (LastSource h) := by
  intro hf
  have hh : Few (Stops h 1) := hf.mono fun _ hu hs => last_of_stop hu hs
  exact F.many_sources ((few_backwards hp F.finite hh).mono fun _ hu hs => (starts_one hu).mpr hs)

lemma last_of_edge (hu : u ≠ 0) (hv : v ≠ 0) (he : tensorVecQ u v ∈ opKerQ h)
    (ht : ¬ HasSucc h v) (hb : ¬ Branches h u) : LastSource h u := by
  refine ⟨hu,⟨v,hv,he⟩,?_⟩
  intro w hw he' hs
  have hl : succ h u = ray v := line_rank (by unfold Branches at hb; omega) hv he
  exact ht (hasSucc_of_ray (ray_of_mem hw (hl ▸ (show w ∈ succ h u from he'))) hs)

lemma FinCase.movers_of_no_factor (F : FinCase h) (hp : NoPred h)
    (hn : ¬ ∃ a b, Factor h a b) : ¬ Few (Movers h) := by
  intro hf
  apply F.many_last hp
  apply hf.mono
  intro u _ L
  obtain ⟨J,H⟩ := F.incident L.source
  refine ⟨L,J,H,?_⟩
  rintro ⟨a,b,rfl⟩
  exact hn ⟨a,b,F,fun he => H.nz (by rw [he,tensor_zero_l]),
    fun he => H.nz (by rw [he,tensor_zero_r]),H.mem⟩

namespace Factor

/-- Only finitely many binary target directions have a predecessor in a
given plane. In fact there cannot be three such directions. -/
theorem predecessors_span (H : Factor h a b) (hp : SimpleIn h b) (ht : t ≠ 0) :
    Few fun v => ev b v = 0 ∧ ∃ x, x ≠ 0 ∧ ev t x = 0 ∧ tensorVecQ x v ∈ opKerQ h := by
  by_contra hn
  obtain ⟨u,v,w,_,⟨hu,x,hx,tx,ex⟩,_,⟨hv,y,hy,ty,ey⟩,_,⟨hw,z,hz,tz,ez⟩,i,j,k⟩ :=
    Few.exists_three hn
  exact H.three_pred hp hu hv hw i j k hx hy hz ex ey ez ht tx ty tz

lemma few_targets (H : Factor h a b) (hp : SimpleIn h b) {A : V → Prop} (ha : Few A) :
    Few fun v => ev b v = 0 ∧ ∃ x, x ≠ 0 ∧ A x ∧ tensorVecQ x v ∈ opKerQ h := by
  apply ha.transfer (fun x v => ev b v = 0 ∧ tensorVecQ x v ∈ opKerQ h)
  · rintro _ _ ⟨hv,x,hx,hs,he⟩
    exact ⟨x,hx,hs,hv,he⟩
  · rintro x x' v w hx _ hv hw _ _ ⟨hv',he⟩ ⟨hw',he'⟩ hr
    by_contra hn
    exact H.no_common_pred hp hv' hw' (li_of_ne_ray hv hw hn) hx he (ray_edge he' hr.symm rfl)

lemma source_off (H : Factor h a b) (hp : SimpleIn h b)
    (hx : ev a x ≠ 0) (L : LastSource h x) : Movers h x := by
  obtain ⟨J,A⟩ := H.finite.incident L.source
  refine ⟨L,J,A,?_⟩
  rintro ⟨c,d,rfl⟩
  have hc : c ≠ 0 := fun he => A.nz (by rw [he,tensor_zero_l])
  have hd : d ≠ 0 := fun he => A.nz (by rw [he,tensor_zero_r])
  obtain ⟨hr,_⟩ := H.unique_product hp (show Factor h c d from ⟨H.finite,hc,hd,A.mem⟩)
  have hh := A.kill
  rw [firstEval_tensor,ev_comm] at hh
  exact hx ((ev_comm a x).trans (LinearMap.mem_ker.mp
    (ray_transfer (S := LinearMap.ker (ev x)) hr.symm
      (LinearMap.mem_ker.mpr ((ev_comm _ _).trans ((smul_eq_zero.mp hh).resolve_right hd))))))

lemma distinct (H : Factor h a b) (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9) :
    ray a ≠ ray b := by
  intro hr
  exact H.finite.no_square hg H.left (row_ray H.row rfl hr.symm)

lemma few_sources (H : Factor h a b) (hp : NoPred h)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9) :
    Few fun v => ev b v = 0 ∧ HasSucc h v := by
  let B : Plane := ⟨_,plane_dim H.right⟩
  have hd : LinearMap.ker (ev a) ≠ LinearMap.ker (ev b) :=
    fun he => H.distinct hg (planes_same_normal H.left H.right he)
  apply ((Few.two_equations H.left H.right hd).union (few_in_plane hp H.finite.finite B)).mono
  rintro u _ ⟨hu,v,hv,he⟩
  rcases H.edge he with ha | hb
  · exact Or.inl ⟨ha,hu⟩
  · exact Or.inr ⟨LinearMap.mem_ker.mpr hu,v,hv,LinearMap.mem_ker.mpr hb,he⟩

theorem many_movers (H : Factor h a b) (hp : NoPred h)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9) : ¬ Few (Movers h) := by
  intro hf
  have hs := simple_of_no_pred hp b
  have bad := (H.few_sources hp hg).union ((H.predecessors_span hs H.left).union
    (H.few_targets hs ((few_branches hp).union hf)))
  obtain ⟨v,hv,hne,ht⟩ := bad.avoid (plane_dim H.right).ge
  have hv' := LinearMap.mem_ker.mp hv
  obtain ⟨u,hu,he⟩ := H.pred hv'
  have hn : ¬ HasSucc h v := fun h => ht (Or.inl ⟨hv',h⟩)
  have ho : ev a u ≠ 0 := fun h => ht (Or.inr (Or.inl ⟨hv',u,hu,h,he⟩))
  have hb : ¬ (Branches h u ∨ Movers h u) := fun h =>
    ht (Or.inr (Or.inr ⟨hv',u,hu,h,he⟩))
  exact hb (Or.inr (H.source_off hs ho (last_of_edge hu hne he hn (not_or.mp hb).1)))

end Factor

theorem FinCase.nine_movers (F : FinCase h) (hp : NoPred h)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9) : ¬ Few (Movers h) := by
  by_cases he : ∃ a b, Factor h a b
  · obtain ⟨_,_,H⟩ := he
    exact H.many_movers hp hg
  exact F.movers_of_no_factor hp he

theorem FinCase.nine_move (F : FinCase h) (hp : NoPred h)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9) : CanMove h :=
  F.move_of_no_pred hp (F.nine_movers hp hg)

end
end QR3

theorem qutrit_rank_three_nine_move (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hp : QBranch.NoPred h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {m : ℕ} (hm : 3 ≤ m) (hd : 0 < QBoundary.dim h m) :
    QBoundary.dim h (m+1) < QBoundary.dim h m :=
  ((QR3.FinCase.mk hk hn).nine_move hp hg).drop hn hm hd

end PU2
