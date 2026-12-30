module

public import PU2.QutritRank4TriangleTransfer

@[expose] public section


/-!
# A constrained row in the incident triangle

Choose a kernel matrix whose first column is off the a line and whose
last row w is terminal, or has only the terminal successor b. A normal
z killing that column can be chosen to avoid a and to act nontrivially
on A. All last rows of the first pencil at z then lie on the line w.
-/

namespace PU2
namespace QBranch
open QBoundary QFront QPoly Filter
open scoped BigOperators Matrix
noncomputable section
variable {h : TwoQuditOp 3}

def NoInside (h : TwoQuditOp 3) (U : Submodule ℂ V) (x : V) : Prop :=
  ∀ y ∈ U, tensorVecQ x y ∈ opKerQ h → y = 0

lemma noInside_exists (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {U : Submodule ℂ V} (hr : Module.finrank ℂ U = 2) :
    ∃ x ∈ U, x ≠ 0 ∧ NoInside h U x := by
  obtain ⟨x,hx,hxn⟩ := (Plane.mk U hr).exists_point
  by_contra hbad
  apply hn
  let S := {v : V | v ∈ U ∧ v ≠ 0}
  apply ff_of_closed_vertices S ⟨x,hx,hxn⟩ (fun _ hv => hv.2)
  rintro v ⟨hm,hn⟩
  have he : ¬ NoInside h U v := fun he => hbad ⟨v,hm,hn,he⟩
  unfold NoInside at he
  push Not at he
  obtain ⟨y,hy,he,hne⟩ := he
  exact ⟨y,⟨hy,hne⟩,he⟩

lemma stable_noInside (h : TwoQuditOp 3) (U : Submodule ℂ V) : Stable (NoInside h U) := by
  let F := fun x : V => h.mulVecLin.comp ((makeRight x).comp U.subtype)
  have he : NoInside h U = fun x => Function.Injective (F x) := by
    funext x
    apply propext
    rw [injective_iff_map_eq_zero]
    exact ⟨fun hx y hy => Subtype.ext (hx y.val y.property hy),
      fun hx y hy hv => congrArg Subtype.val (hx ⟨y,hy⟩ hv)⟩
  rw [he]
  apply Stable.inj (L := F)
  intro f hf y
  exact (hf.map (makeLeft y.val)).map h.mulVecLin

lemma stable_off_line {a : V} (ha : a ≠ 0) : Stable fun x => x ∉ ray a := by
  intro x hx t ht
  have hi := pair_of_outside ha ht
  obtain ⟨z,hn,hz⟩ := sep_eval (pairLI_flip hi)
  filter_upwards [(hx (ev z)).generic_ne (u := t) hn] with u hu
  intro hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  exact hu (by rw [← hc,map_smul,hz,smul_zero])

lemma off_plane {a b : V} {S : Submodule ℂ V}
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : Module.finrank ℂ S = 2)
    (hm : b ∈ S) (hne : b ∉ ray a) :
    ∃ z : V, ev z a ≠ 0 ∧ ev z b = 0 ∧ S ⊓ LinearMap.ker (ev z) = ray b := by
  obtain ⟨u,hu,hli⟩ := second_of_two hr.ge hb
  obtain ⟨v,hva,hvb⟩ := sep_eval (pair_of_outside ha hne)
  obtain ⟨w,hwu,hwb⟩ := sep_eval (pairLI_flip hli)
  let f := fun t : ℂ => v + t • w
  have hc : Curve f := (Curve.const v).add (Curve.smul Scalar.param (Curve.const w))
  have ha' : ev (f 0) a ≠ 0 := by simpa [f] using hva
  have hu' : ∃ t, ev (f t) u ≠ 0 := by
    by_cases h₀ : ev v u = 0
    · exact ⟨1,by simp [f,ev_shift,h₀,hwu]⟩
    · exact ⟨0,by simpa [f] using h₀⟩
  obtain ⟨t,ht⟩ := hu'
  obtain ⟨s,hs,hs'⟩ := (((curve_ev hc a).generic_ne ha').and
    ((curve_ev hc u).generic_ne ht)).exists
  have he : ev (f s) b = 0 := by rw [show f s = v + s • w from rfl,Pencil.eval_line,
    hvb,hwb,mul_zero,zero_add]
  refine ⟨f s,hs,he,?_⟩
  have hd : S ≠ LinearMap.ker (ev (f s)) := fun h => hs' (LinearMap.mem_ker.mp (h ▸ hu))
  exact plane_intersection_line (A := ⟨S,hr⟩) (B := ⟨_,plane_dim (Pencil.nonzero_ev hs)⟩)
    hd hb hm (LinearMap.mem_ker.mpr he)

namespace Balanced

def col (D : Balanced h) : opKerQ h →ₗ[ℂ] V := (lastEval D.α).comp (opKerQ h).subtype
def row (D : Balanced h) : opKerQ h →ₗ[ℂ] V := (firstEval D.β).comp (opKerQ h).subtype

lemma col_in (D : Balanced h) (M : opKerQ h) : D.col M ∈ D.A := D.column_in M.property
lemma row_mem (D : Balanced h) (M : opKerQ h) : D.row M ∈ D.B := D.row_in M.property

lemma col_avoid (D : Balanced h) : Good fun M : opKerQ h => D.col M ∉ ray D.a := by
  obtain ⟨v,⟨M,hm,he⟩,hli⟩ := second_of_two D.a_rank.ge D.ha
  refine ⟨Stable.pull (stable_off_line D.ha) (fun hx => hx.map D.col),⟨M,hm⟩,?_⟩
  intro hh
  have hv : v ∈ ray D.a := he ▸ (show lastEval D.α M ∈ ray D.a from hh)
  exact ne_ray_of_li hli (ray_of_mem (pairLI_right_ne hli) hv).symm

lemma row_avoid (D : Balanced h) : Good fun M : opKerQ h => D.row M ∉ ray D.a := by
  obtain ⟨v,⟨M,hm,he⟩,hli⟩ := second_of_two D.b_rank.ge D.ha
  refine ⟨Stable.pull (stable_off_line D.ha) (fun hx => hx.map D.row),⟨M,hm⟩,?_⟩
  intro hh
  have hv : v ∈ ray D.a := he ▸ (show firstEval D.β M ∈ ray D.a from hh)
  exact ne_ray_of_li hli (ray_of_mem (pairLI_right_ne hli) hv).symm

lemma row_out (D : Balanced h) (he : D.B ≠ D.X) :
    Good fun M : opKerQ h => D.row M ∉ D.X := by
  have hle : ¬ D.B ≤ D.X := fun hh => he
    (Submodule.eq_of_le_of_finrank_eq hh (D.b_rank.trans D.x_rank.symm))
  obtain ⟨_,⟨M,hm,rfl⟩,hh⟩ := Set.not_subset.mp (show ¬ (D.B : Set V) ⊆ D.X from hle)
  refine ⟨?_,⟨M,hm⟩,hh⟩
  intro x hx t ht
  have hn := mt (D.zeroB _).mp ht
  exact ((hx ((ev D.β).comp D.row)).generic_ne (u := t) hn).mono
    fun i hi => mt (D.zeroB _).mpr hi

lemma row_inside_test (D : Balanced h) : Good fun M => NoInside h D.B (D.row M) := by
  obtain ⟨v,⟨M,hm,hv⟩,_,he⟩ := noInside_exists D.hn D.b_rank
  refine ⟨Stable.pull (stable_noInside h D.B) (fun hx => hx.map D.row),⟨M,hm⟩,?_⟩
  exact hv.symm ▸ he

lemma sterile_row (D : Balanced h) (he : D.B ≠ D.X) :
    ∃ M : opKerQ h, D.col M ∉ ray D.a ∧ D.row M ≠ 0 ∧ ¬ HasSucc h (D.row M) := by
  obtain ⟨M,hc,hr,hi⟩ := D.col_avoid.meet ((D.row_out he).both D.row_inside_test)
  refine ⟨M,hc,fun h0 => hr (h0.symm ▸ Submodule.zero_mem _),?_⟩
  rintro ⟨u,hu,h₀⟩
  exact hu (hi u (D.S.B_target hr h₀) h₀)

lemma passing_row (D : Balanced h) (he : D.B = D.X) :
    ∃ M : opKerQ h, D.col M ∉ ray D.a ∧ D.row M ≠ 0 ∧ succ h (D.row M) = ray D.b := by
  obtain ⟨M,hc,hr⟩ := D.col_avoid.meet D.row_avoid
  have hm : D.row M ∈ D.X := he ▸ D.row_mem M
  exact ⟨M,hc,fun h0 => hr (h0.symm ▸ Submodule.zero_mem _),D.X_succ hm hr⟩


structure Probe (D : Balanced h) where
  M : opKerQ h
  z : V
  nz : ev z D.a ≠ 0
  nr : D.row M ≠ 0
  meet : D.A ⊓ LinearMap.ker (ev z) = ray (D.col M)

lemma probe_for (D : Balanced h) {M : opKerQ h} (hc : D.col M ∉ ray D.a)
    (hr : D.row M ≠ 0) : ∃ P : D.Probe, P.M = M := by
  have hn : D.col M ≠ 0 := fun he => hc (he.symm ▸ Submodule.zero_mem _)
  obtain ⟨z,hz,_,he⟩ := off_plane D.ha hn D.a_rank (D.col_in M) hc
  exact ⟨⟨M,z,hz,hr,he⟩,rfl⟩

lemma sterile_probe (D : Balanced h) (he : D.B ≠ D.X) :
    ∃ P : D.Probe, ¬ HasSucc h (D.row P.M) := by
  obtain ⟨M,hc,hr,hs⟩ := D.sterile_row he
  obtain ⟨P,hM⟩ := D.probe_for hc hr
  exact ⟨P,hM.symm ▸ hs⟩

lemma passing_probe (D : Balanced h) (he : D.B = D.X) :
    ∃ P : D.Probe, succ h (D.row P.M) = ray D.b := by
  obtain ⟨M,hc,hr,hs⟩ := D.passing_row he
  obtain ⟨P,hM⟩ := D.probe_for hc hr
  exact ⟨P,hM.symm ▸ hs⟩

namespace Probe
variable {D : Balanced h}

lemma column_line (P : D.Probe) {N : Pair} (hn : N ∈ pencil h P.z) :
    lastEval D.α N ∈ ray (D.col P.M) := by
  rw [← P.meet]
  rw [pencil_eq_first] at hn
  refine ⟨D.column_in hn.1,LinearMap.mem_ker.mpr ?_⟩
  rw [ev_swap_pair,LinearMap.mem_ker.mp hn.2,map_zero]

lemma row_line (P : D.Probe) {N : Pair} (hn : N ∈ pencil h P.z) :
    firstEval D.β N ∈ ray (D.row P.M) := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (P.column_line hn)
  exact Submodule.mem_span_singleton.mpr ⟨c,
    (D.transfer ((pencil_iff _ _ _).mp hn).1 P.M.property c hc.symm).symm⟩

lemma cut_fiber (P : D.Probe) {n : ℕ} {Φ : GroundSpace1DOpenQ h (n+2)}
    (hf : Φ ∈ QBoundary.D h (n+2) P.z) :
    cut h (n+1) D.β Φ ∈ fiber h (n+1) (D.row P.M) := by
  apply mem_first.mpr
  intro t
  rw [cut_letter]
  exact P.row_line (D_first_pair hf _)

lemma common_point (P : D.Probe) :
    ∃ x ∈ D.X, x ≠ 0 ∧ x ∉ ray D.a ∧ ev P.z x = 0 := by
  obtain ⟨x,hx,hu,he⟩ := plane_intersection D.x_rank.ge (plane_dim (Pencil.nonzero_ev P.nz)).ge
  have h₀ := LinearMap.mem_ker.mp he
  refine ⟨x,hu,hx,?_,h₀⟩
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [map_smul,smul_eq_mul] at h₀
  have hc := (mul_eq_zero.mp h₀).resolve_right P.nz
  exact hx (by rw [hc,zero_smul])

lemma independent (P : D.Probe) : LinearIndependent ℂ ![P.z,D.β] := by
  apply pairLI_flip
  apply li_of_not_smul D.S.β_ne
  intro c he
  apply P.nz
  change c • D.β = P.z at he
  rw [← he,ev_comm,map_smul,ev_comm D.a D.β,D.βa,smul_zero]

lemma joint_zero (P : D.Probe) (n : ℕ) (hb : fiber h (n+1) D.b = ⊥) :
    joint h (n+2) P.z D.β = ⊥ := by
  obtain ⟨x,hx,hxn,ha,hz⟩ := P.common_point
  have he := fiber_step h n hxn (D.X_succ hx ha)
  rw [hb,finrank_bot] at he
  have hh := (Submodule.eq_of_le_of_finrank_eq
    (bot_le : (⊥ : Submodule ℂ (GroundSpace1DOpenQ h (n+2))) ≤ fiber h (n+2) x)
    (by rw [finrank_bot]; exact he.symm)).symm
  exact joint_of_fiber hxn hz ((D.zeroB x).mpr hx) P.independent hh

lemma vanishing (P : D.Probe) (n : ℕ) (hb : fiber h (n+1) D.b = ⊥)
    (hr : fiber h (n+1) (D.row P.M) = ⊥) : dim h (n+2) = 0 := by
  apply (dim_zero_iff _ _).mpr
  refine ⟨P.z,le_antisymm ?_ bot_le⟩
  intro Φ hΦ
  have hh := P.cut_fiber hΦ
  rw [hr,Submodule.mem_bot] at hh
  have he : Φ ∈ joint h (n+2) P.z D.β := ⟨hΦ,LinearMap.mem_ker.mpr hh⟩
  rwa [P.joint_zero n hb] at he

end Probe

theorem third_zero_of_terminal (D : Balanced h) (he : D.B ≠ D.X)
    (ht : ¬ HasSucc h D.b) : dim h 3 = 0 := by
  obtain ⟨P,hp⟩ := D.sterile_probe he
  exact P.vanishing 1 (fiber_terminal h D.hb ht 0) (fiber_terminal h P.nr hp 0)

theorem fourth_zero_of_equal (D : Balanced h) (he : D.B = D.X) : dim h 4 = 0 := by
  obtain ⟨P,hp⟩ := D.passing_probe he
  have ht := D.b_terminal he
  exact P.vanishing 2 (fiber_terminal h D.hb ht 1)
    (fiber_one_step h P.nr hp.le D.hb ht 0)

theorem fourth_zero_of_no_path (D : Balanced h) (he : ¬ Starts h 2 D.b) :
    dim h 4 = 0 := by
  by_cases hh : D.B = D.X
  · exact D.fourth_zero_of_equal hh
  obtain ⟨P,hp⟩ := D.sterile_probe hh
  apply P.vanishing 2 _ (fiber_terminal h P.nr hp 1)
  apply no_path_fiber_three D.hb D.b_small
  intro v hv h₁ h₂
  exact he (starts_prepend D.hb h₁ ((starts_one hv).mpr h₂))

theorem path_of_nonzero (D : Balanced h) (hd : dim h 4 ≠ 0) :
    ∃ v w : V, v ≠ 0 ∧ w ≠ 0 ∧ tensorVecQ D.b v ∈ opKerQ h ∧
      tensorVecQ v w ∈ opKerQ h := by
  have he : Starts h 2 D.b :=
    Classical.byContradiction (fun hn => hd (D.fourth_zero_of_no_path hn))
  obtain ⟨v,hv,hs,h₁⟩ := starts_next (n := 1) he
  obtain ⟨w,hw,h₂⟩ := starts_source hs
  exact ⟨v,w,hv,hw,h₁,h₂⟩

lemma fresh_or_edge (D : Balanced h)
    (hg : 6 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    D.B = D.X ∨ HasSucc h D.b := by
  by_contra! hh
  have h₁ := D.third_zero_of_terminal hh.1 hh.2
  have h₂ := growth_bound_generic h 2
  rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ,D.hk,h₁] at h₂
  exact (by decide : ¬ 6 ≤ 5+0) (hg.trans h₂)

lemma fresh_or_edge_rev (D : Balanced h)
    (hg : 6 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    D.A = D.Y ∨ HasPred h D.a := by
  have hr := D.reverse.fresh_or_edge (hg.trans_eq (finrank_gs_revOp_b4 h 3).symm)
  rw [D.reverse_B,D.reverse_X,hasSucc_rev] at hr
  exact hr

lemma zero_if_fresh (D : Balanced h) (he : D.A = D.Y) : dim (revOp h) 4 = 0 :=
  D.reverse.fourth_zero_of_equal (D.reverse_B.trans (he.trans D.reverse_X.symm))


lemma reverse_path (D : Balanced h) (hd : dim (revOp h) 4 ≠ 0) :
    ∃ u t : V, u ≠ 0 ∧ t ≠ 0 ∧ tensorVecQ u D.a ∈ opKerQ h ∧
      tensorVecQ t u ∈ opKerQ h := by
  obtain ⟨u,t,hu,ht,he,hf⟩ := D.reverse.path_of_nonzero hd
  exact ⟨u,t,hu,ht,(edge_rev h _ _).mp he,(edge_rev h _ _).mp hf⟩

lemma rev_a (D : Balanced h) : D.reverse.a = D.b := rfl
lemma rev_b (D : Balanced h) : D.reverse.b = D.a := rfl
lemma rev_t (D : Balanced h) : D.reverse.t = D.t := rfl

lemma rev_tau_eval (D : Balanced h) (u : V) : ev D.reverse.τ u = ev D.τ u := by
  have h₁ : ev D.reverse.τ D.a = 0 := D.reverse.τb
  have h₂ : ev D.reverse.τ D.t = 1 := D.reverse.τt
  have h₃ : ev D.reverse.τ D.b = 0 := D.reverse.τa
  conv_lhs => rw [D.expand u]
  simp only [map_add,map_smul,h₁,h₂,h₃,mul_zero,smul_eq_mul,mul_one,zero_add,add_zero]

lemma long_start_zero (D : Balanced h) {u v r : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : r ≠ 0) (he : tensorVecQ u D.a ∈ opKerQ h) (hf : tensorVecQ D.b v ∈ opKerQ h)
    (hg : tensorVecQ r u ∈ opKerQ h) : ev D.τ u = 0 := by
  rw [← D.rev_tau_eval]
  exact D.reverse.long_end_zero hv hu hr ((edge_rev _ _ _).mpr hf) ((edge_rev _ _ _).mpr he)
    ((edge_rev _ _ _).mpr hg)

end Balanced
end
end QBranch
end PU2
