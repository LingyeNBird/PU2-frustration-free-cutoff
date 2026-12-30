module

public import PU2.QutritRank4PencilProlongation

@[expose] public section


/-!
# Two terminal pencils force a one-dimensional projection

The second directions in any two terminal pencils must branch if the
third restriction has dimension at least two. Hence they coincide
projectively. The two different boundary planes now give an admissible
pair xc + ua for every u, with c depending on u. Projection off the
plane spanned by x and a has image exactly the line a.
-/

namespace PU2
namespace QBranch
open QBoundary QFront
open scoped BigOperators Matrix

noncomputable section
variable {h : TwoQuditOp 3}

lemma two_cuts_line {u z w : V} (hu : u ≠ 0) (hz : ev z u = 0) (hw : ev w u = 0)
    (hli : LinearIndependent ℂ ![z,w]) {x : V}
    (h₁ : ev z x = 0) (h₂ : ev w x = 0) : x ∈ ray u := by
  by_cases hx : x = 0
  · rw [hx]; exact Submodule.zero_mem _
  have hn := normal_unique hli hu ((ev_comm _ _).trans hz) ((ev_comm _ _).trans hw)
  have hn' := normal_unique hli hx ((ev_comm _ _).trans h₁) ((ev_comm _ _).trans h₂)
  exact (hn'.trans hn.symm) ▸ ray_mem x

lemma rank_four_sources {z : V} (hz : z ≠ 0)
    (hr : 4 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ LinearMap.ker (firstEval z)))
    {u : V} (hu : u ≠ 0) (he : ev z u = 0) : HasSucc h u := by
  obtain ⟨w,hw,hli⟩ := Pencil.second_normal hu hz he
  let S := opKerQ h ⊓ LinearMap.ker (firstEval z)
  have h₁ := Path.projection_rank S (firstEval w)
  have h₂ := Submodule.finrank_le (S.map (firstEval w))
  rw [Module.finrank_fin_fun] at h₂
  have hs : S ⊓ LinearMap.ker (firstEval w) ≠ ⊥ := by
    intro h0
    rw [h0,finrank_bot,add_zero] at h₁
    exact (by decide : ¬ 4 ≤ 3) (hr.trans (h₁.ge.trans h₂))
  obtain ⟨M,⟨⟨hm,hz'⟩,hw'⟩,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  have he' : M ∈ opKerQ h ⊓ tensorSubspace (ray u) ⊤ := by
    refine ⟨hm,(mem_tensorSubspace_iff_slices (ray u) ⊤ _).mpr ⟨?_,fun _ => trivial⟩⟩
    intro b
    exact two_cuts_line hu he hw hli (congrFun (LinearMap.mem_ker.mp hz') b)
      (congrFun (LinearMap.mem_ker.mp hw') b)
  obtain ⟨v,hv,h₃⟩ := split_local_product he'
  exact ⟨v,fun h₀ => hn (by rw [h₃,h₀,tensor_zero_r]),hv⟩

/-- The u for which a correction on x gives an allowed pair. -/
def correctable (h : TwoQuditOp 3) (x a : V) : Submodule ℂ V where
  carrier := {u | ∃ c : V, tensorVecQ x c + tensorVecQ u a ∈ opKerQ h}
  zero_mem' := by
    refine ⟨0,?_⟩
    rw [tensor_zero_r,tensor_zero_l,add_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro u v ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c+d,?_⟩
    rw [tensor_add_right,tensor_add_left,add_add_add_comm]
    exact Submodule.add_mem _ hc hd
  smul_mem' := by
    rintro k u ⟨c,hc⟩
    refine ⟨k • c,?_⟩
    rw [tensor_scale_right,tensor_scale_left,← smul_add]
    exact Submodule.smul_mem _ _ hc

lemma correctable_iff (h : TwoQuditOp 3) (x a u : V) :
    u ∈ correctable h x a ↔ ∃ c : V, tensorVecQ x c + tensorVecQ u a ∈ opKerQ h :=
  Iff.rfl

lemma correctable_self (h : TwoQuditOp 3) (x a : V) : x ∈ correctable h x a := by
  refine ⟨-a,?_⟩
  rw [← tensor_add_right,neg_add_cancel,tensor_zero_r]
  exact Submodule.zero_mem _

lemma correctable_scale {x a b : V} (ha : ray a = ray b) :
    correctable h x a ≤ correctable h x b := by
  obtain ⟨c,rfl⟩ := scalar_of_ray ha
  rintro u ⟨v,hv⟩
  refine ⟨c • v,?_⟩
  rw [tensor_scale_right,tensor_scale_right,← smul_add]
  exact Submodule.smul_mem _ _ hv

lemma two_planes_full {z w : V} (hli : LinearIndependent ℂ ![z,w])
    {S : Submodule ℂ V} (hz : LinearMap.ker (ev z) ≤ S)
    (hw : LinearMap.ker (ev w) ≤ S) : S = ⊤ := by
  by_contra he
  have hs := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
  rw [finrank_top,Module.finrank_fin_fun] at hs
  have h₁ := pairLI_left_ne hli
  have h₂ := pairLI_right_ne hli
  have h₃ := Submodule.eq_of_le_of_finrank_eq hz
    (le_antisymm (Submodule.finrank_mono hz) (by rw [plane_dim h₁]; exact Nat.le_of_lt_succ hs))
  have h₄ := Submodule.eq_of_le_of_finrank_eq hw
    (le_antisymm (Submodule.finrank_mono hw) (by rw [plane_dim h₂]; exact Nat.le_of_lt_succ hs))
  exact ne_ray_of_li hli (planes_same_normal h₁ h₂ (h₃.trans h₄.symm))

namespace Terminal.Data

variable {T : Terminal h} {z w : V}

lemma allowed (D : T.Data z) : tensorVecQ T.x D.c + tensorVecQ D.y D.a ∈ opKerQ h :=
  ((pencil_iff _ _ _).mp D.second).1

lemma eligible (D : T.Data z) (hz : z ≠ 0) :
    LinearMap.ker (ev z) ≤ correctable h T.x D.a := by
  let S := LinearMap.ker (ev z)
  have hx := LinearMap.mem_ker.mpr D.fits.2
  have hy := LinearMap.mem_ker.mpr D.yzero
  intro u hu
  obtain ⟨c,d,rfl⟩ := mix_of_mem D.xy (plane_dim hz) hx hy hu
  exact Submodule.add_mem _ (Submodule.smul_mem _ c (correctable_self _ _ _))
    (Submodule.smul_mem _ d ((correctable_iff _ _ _ _).mpr ⟨D.c,D.allowed⟩))

lemma compatible (D : T.Data z) (E : T.Data w) (hp : NoPred h) :
    ray E.a = ray D.a :=
  ray_of_mem E.na (Submodule.mem_span_singleton.mpr
    (only_one_successor_branch hp D.na D.branch E.branch))

lemma every_correction (D : T.Data z) (E : T.Data w) (hp : NoPred h)
    (hli : LinearIndependent ℂ ![z,w]) :
    ∀ u : V, ∃ c : V, tensorVecQ T.x c + tensorVecQ u D.a ∈ opKerQ h := by
  have hh : correctable h T.x D.a = ⊤ := two_planes_full hli
    (D.eligible (pairLI_left_ne hli))
    ((E.eligible (pairLI_right_ne hli)).trans (correctable_scale (D.compatible E hp)))
  exact fun u => (correctable_iff _ _ _ _).mp (hh.symm ▸ Submodule.mem_top)

def ell (D : T.Data z) : V := normal T.x D.a

lemma ell_x (D : T.Data z) : ev D.ell T.x = 0 := normal_left _ _
lemma ell_a (D : T.Data z) : ev D.ell D.a = 0 := normal_right _ _
lemma ell_ne (D : T.Data z) : D.ell ≠ 0 := normal_ne D.xa

def Xpart (D : T.Data z) : Submodule ℂ Pair := opKerQ h ⊓ LinearMap.ker (firstEval D.ell)

lemma xpart_b (D : T.Data z) : tensorVecQ T.x T.b ∈ D.Xpart :=
  ⟨T.edge,first_eval_zero D.ell_x⟩

lemma xpart_y (D : T.Data z) {y : V} (hy : y ∈ succ h D.a) :
    tensorVecQ D.a y ∈ D.Xpart := ⟨hy,first_eval_zero D.ell_a⟩

lemma xpart_a (D : T.Data z) (E : T.Data w) (hp : NoPred h)
    (hli : LinearIndependent ℂ ![z,w]) :
    ∃ c : V, tensorVecQ T.x c + tensorVecQ D.a D.a ∈ D.Xpart := by
  obtain ⟨c,hc⟩ := D.every_correction E hp hli D.a
  exact ⟨c,hc,Submodule.add_mem _ (first_eval_zero D.ell_x) (first_eval_zero D.ell_a)⟩

lemma xpart_image (D : T.Data z) (E : T.Data w) (hp : NoPred h)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hli : LinearIndependent ℂ ![z,w])
    {v : V} (hx : ev v T.x = 0) (ha : ev v D.a ≠ 0) :
    D.Xpart.map (firstEval v) = ⊤ := by
  let U := D.Xpart.map (firstEval v)
  have hsub : succ h D.a ≤ U := fun _ hy => first_eval_image (D.xpart_y hy) ha
  have hm : D.a ∈ U := by
    obtain ⟨c,hc⟩ := D.xpart_a E hp hli
    apply (U.smul_mem_iff ha).mp
    refine ⟨_,hc,?_⟩
    rw [map_add,firstEval_tensor,firstEval_tensor,hx,zero_smul,zero_add]
  by_contra he
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
  rw [finrank_top,Module.finrank_fin_fun] at hl
  have hu : Module.finrank ℂ U ≤ 2 := Nat.le_of_lt_succ hl
  have hh := Submodule.eq_of_le_of_finrank_eq hsub
    (le_antisymm (Submodule.finrank_mono hsub) (hu.trans D.branch))
  exact no_loop hn D.na ((mem_succ _ _ _).mp (hh.symm ▸ hm))

lemma xpart_rank (D : T.Data z) (E : T.Data w) (hp : NoPred h)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hli : LinearIndependent ℂ ![z,w]) :
    4 ≤ Module.finrank ℂ D.Xpart := by
  obtain ⟨v,hv,hx⟩ := sep_eval (pairLI_flip D.xa)
  have he := Path.projection_rank D.Xpart (firstEval v)
  rw [D.xpart_image E hp hn hli hx hv,finrank_top,Module.finrank_fin_fun] at he
  have hs : D.Xpart ⊓ LinearMap.ker (firstEval v) ≠ ⊥ := by
    intro ht
    have hm : tensorVecQ T.x T.b ∈ D.Xpart ⊓ LinearMap.ker (firstEval v) :=
      ⟨D.xpart_b,first_eval_zero hx⟩
    rw [ht,Submodule.mem_bot] at hm
    exact tensor_ne_zero T.nx T.nb hm
  have h1 := Submodule.one_le_finrank_iff.mpr hs
  exact le_trans (Nat.add_le_add_left h1 3) he.le

lemma b_out (D : T.Data z) (E : T.Data w) (hp : NoPred h)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hli : LinearIndependent ℂ ![z,w]) :
    ev D.ell T.b ≠ 0 :=
  fun he => T.stop (rank_four_sources D.ell_ne (D.xpart_rank E hp hn hli) T.nb he)

lemma projected_line (D : T.Data z) (E : T.Data w) (hp : NoPred h)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hli : LinearIndependent ℂ ![z,w]) :
    (opKerQ h).map (firstEval D.ell) = ray D.a := by
  have hr := D.xpart_rank E hp hn hli
  have hh := Path.projection_rank (opKerQ h) (firstEval D.ell)
  rw [hk] at hh
  have hle := (show ∀ a b : ℕ, a+b = 5 → 4 ≤ b → a ≤ 1 by omega) _ _ hh hr
  apply eq_line_of_rank_le_one hle D.na
  obtain ⟨v,hv⟩ := D.every_correction E hp hli T.b
  apply (Submodule.smul_mem_iff _ (D.b_out E hp hn hli)).mp
  refine ⟨_,hv,?_⟩
  rw [map_add,firstEval_tensor,firstEval_tensor,D.ell_x,zero_smul,zero_add]


lemma no_dependent (D : T.Data z) (hp : NoPred h)
    {p : V × V} (hm : p ∈ sol h T.b 0 D.c D.a)
    (hne : p ≠ 0) : ¬ ∃ t : ℂ, t • p.2 = p.1 := by
  rintro ⟨t,ht⟩
  have hh := (mem_sol.mp hm).1
  rw [← ht,tensor_scale_right,← tensor_scale_left,← tensor_add_left] at hh
  obtain ⟨k,hk⟩ := pred_unique hp D.na (T.sol_q_ne hm hne) (T.sol_q hm) hh
  have hx : tensorVecQ (k • T.x + D.y) D.a ∈ opKerQ h := by
    rw [tensor_add_left,tensor_scale_left,← tensor_scale_right,hk,tensor_add_right,
      tensor_scale_right,add_assoc]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ T.edge) D.allowed
  have hn : k • T.x + D.y ≠ 0 := by
    intro he
    have he' : k • T.x + (1 : ℂ) • D.y = 0 := by rwa [one_smul]
    exact one_ne_zero (LinearIndependent.pair_iff.mp D.xy _ _ he').2
  exact D.fits.1.no_edge hn (by rw [map_add,map_smul,D.fits.2,D.yzero,smul_zero,add_zero])
    D.na D.branch hx

lemma projected_zero (D : T.Data z) (E : T.Data w) (hp : NoPred h)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hli : LinearIndependent ℂ ![z,w]) :
    ∃ p ∈ sol h T.b 0 D.c D.a, p ≠ 0 ∧ firstEval D.ell (pairCombo T.b D.c p) = 0 := by
  let S := sol h T.b 0 D.c D.a
  let L := (firstEval D.ell).comp (pairCombo T.b D.c)
  have hs : S.map L ≤ ray D.a := by
    rw [← D.projected_line E hp hn hk hli]
    rintro _ ⟨p,hm,rfl⟩
    exact ⟨_,(mem_sol.mp hm).1,rfl⟩
  have hl := Submodule.finrank_mono hs
  rw [ray,finrank_span_singleton D.na] at hl
  have hr := rank_map_ker S L
  have hne : S ⊓ LinearMap.ker L ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,add_zero] at hr
    exact (by decide : ¬ 2 ≤ 1) (D.hs.trans (hr.ge.trans hl))
  obtain ⟨p,⟨hm,he⟩,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨p,hm,hne,LinearMap.mem_ker.mp he⟩

theorem impossible (D : T.Data z) (E : T.Data w) (hp : NoPred h)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hli : LinearIndependent ℂ ![z,w]) : False := by
  obtain ⟨p,hm,hne,he⟩ := D.projected_zero E hp hn hk hli
  have hb := D.b_out E hp hn hli
  change firstEval D.ell (tensorVecQ T.b p.1 + tensorVecQ D.c p.2) = 0 at he
  rw [map_add,firstEval_tensor,firstEval_tensor] at he
  apply D.no_dependent hp hm hne
  refine ⟨(ev D.ell T.b)⁻¹ * (-ev D.ell D.c),?_⟩
  rw [← smul_smul,neg_smul,← eq_neg_of_add_eq_zero_left he,inv_smul_smul₀ hb]

end Terminal.Data

theorem third_le_one_of_terminal {T : Terminal h} {z w : V}
    (hz : T.Fits z) (hw : T.Fits w) (hli : LinearIndependent ℂ ![z,w])
    (hp : NoPred h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) : dim h 3 ≤ 1 := by
  by_contra! hd
  obtain ⟨D⟩ := Terminal.data_exists hz (pairLI_left_ne hli) hk hd
  obtain ⟨E⟩ := Terminal.data_exists hw (pairLI_right_ne hli) hk hd
  exact D.impossible E hp hn hk hli

/-- No geometric parametrization of the moving sources is required. -/
theorem third_le_one_of_many (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hm : ¬ Few (HasSucc h)) : dim h 3 ≤ 1 := by
  obtain ⟨_,_,_,hz,hw,hli⟩ := Terminal.exists_pair hp hk hn hm
  exact third_le_one_of_terminal hz hw hli hp hn hk

theorem fourth_zero_of_many (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hm : ¬ Few (HasSucc h)) : dim h 4 = 0 :=
  fourth_zero_of_third_le_one hp hk hn (third_le_one_of_many hp hk hn hm)

theorem cutoff_of_many (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hm : ¬ Few (HasSucc h)) (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact hn (cutoff_of_fourth_zero hp hk (fourth_zero_of_many hp hk hn hm) hf)

theorem bad_third_finite (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hd : 2 ≤ dim h 3) : Few (HasSucc h) := by
  by_contra hm
  exact (by decide : ¬ 2 ≤ 1) (hd.trans (third_le_one_of_many hp hk hn hm))

theorem bad_third_pencil (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hd : 2 ≤ dim h 3)
    {A : V → Prop} (ha : QPoly.Good A) :
    ∃ z, A z ∧ z ≠ 0 ∧ Module.finrank ℂ (pencil h z) = 2 ∧ EmptyPencil h z :=
  empty_with hp hk hn (bad_third_finite hp hk hn hd) ha

end
end QBranch
end PU2
