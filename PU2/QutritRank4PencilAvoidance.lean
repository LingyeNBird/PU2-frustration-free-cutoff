module

public import PU2.QutritRank4FourBranches

@[expose] public section


/-!
# Elementary avoidance in a pencil of boundary equations

A polynomial test on boundary equations that works somewhere fails on
the entire pencil through only finitely many projective points. When
every successful plane contains at most one point of a given set, that
set lies on a single plane up to finitely many exceptions. The proof
uses two finite covers by planes and their pairwise intersections.
-/

namespace PU2
namespace QBranch
open QPoly QBoundary Filter
open scoped BigOperators Matrix
noncomputable section

namespace Few

lemma finite_union {ι : Type} {S : Set ι} (hs : S.Finite) {A : ι → V → Prop}
    (ha : ∀ i ∈ S, Few (A i)) : Few fun x => ∃ i ∈ S, A i x := by
  classical
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨∅,Set.finite_empty,?_⟩
    simp
  | @insert a s _ hs ih =>
    have hh : Few fun x => ∃ i ∈ s, A i x :=
      ih (fun _ hi => ha _ (Set.mem_insert_of_mem _ hi))
    apply ((ha a (Set.mem_insert _ _)).union hh).mono
    rintro _ _ ⟨i,hi,hv⟩
    rcases Set.mem_insert_iff.mp hi with h|h
    · exact Or.inl (h ▸ hv)
    · exact Or.inr ⟨_,h,hv⟩

lemma pair_cover {s t : Set V} (hs : s.Finite) (ht : t.Finite)
    {A : V → Prop} (hcov : ∀ x, x ≠ 0 → A x →
      (∃ z ∈ s, ev z x = 0) ∧ (∃ w ∈ t, ev w x = 0))
    (hsep : ∀ z ∈ s, ∀ w ∈ t, Few fun x => A x ∧ ev z x = 0 ∧ ev w x = 0) :
    Few A := by
  have hf := finite_union (A := fun z x => ∃ w ∈ t, A x ∧ ev z x = 0 ∧ ev w x = 0)
    hs (fun z hz => finite_union (A := fun w x => A x ∧ ev z x = 0 ∧ ev w x = 0)
      ht (hsep z hz))
  apply hf.mono
  intro x hx ha
  obtain ⟨⟨z,hz,he⟩,⟨w,hw,hf⟩⟩ := hcov x hx ha
  exact ⟨z,hz,w,hw,ha,he,hf⟩

lemma two_equations {z w : V} (hz : z ≠ 0) (hw : w ≠ 0)
    (hne : LinearMap.ker (ev z) ≠ LinearMap.ker (ev w)) :
    Few fun x => ev z x = 0 ∧ ev w x = 0 :=
  (Plane.mk _ (plane_dim hz)).few_inter (Plane.mk _ (plane_dim hw)) hne

lemma no_points {A : V → Prop} (he : ∀ x, x ≠ 0 → ¬ A x) : Few A :=
  ⟨∅,Set.finite_empty,fun x hx h => (he x hx h).elim⟩

end Few

namespace Pencil

variable {B A : V → Prop}

lemma eval_line (z w x : V) (t : ℂ) : ev (z + t • w) x = ev z x + t * ev w x := by
  change (z + t • w) ⬝ᵥ x = _
  rw [add_dotProduct,smul_dotProduct]
  rfl

/-- Cover the points avoided by every good member of a one-parameter
pencil, keeping a freely chosen property of the exceptional normals. -/
lemma cover (hb : Stable B) {z : V} (hz : B z) (w : V) {R : V → Prop}
    (hw : R w) (hr : ∀ t : ℂ, t ≠ 0 → R (z + t • w)) :
    ∃ s : Set V, s.Finite ∧ (∀ v ∈ s, R v) ∧
      ∀ x : V, (∀ t : ℂ, B (z + t • w) → ev (z + t • w) x ≠ 0) →
        ∃ v ∈ s, ev v x = 0 := by
  classical
  let f : ℂ → V := fun t => z + t • w
  have hf : Curve f := (Curve.const z).add (Curve.smul Scalar.param (Curve.const w))
  have h0 : B (f 0) := by simpa [f] using hz
  let bad := {t : ℂ | ¬ B (f t)}
  have hbad : bad.Finite := hb hf 0 h0
  refine ⟨insert w (f '' bad),(hbad.image _).insert _,?_,?_⟩
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|⟨t,ht,rfl⟩
    · exact hw
    · exact hr t (fun he => ht (he.symm ▸ h0))
  · intro x hx
    by_cases he : ev w x = 0
    · exact ⟨w,Set.mem_insert _ _,he⟩
    let t := -ev z x / ev w x
    have h₁ : ev (f t) x = 0 := by
      unfold f
      rw [eval_line]
      unfold t
      rw [div_mul_cancel₀ _ he,add_neg_cancel]
    have ht : t ∈ bad := fun h => hx t h h₁
    exact ⟨f t,Set.mem_insert_of_mem _ (Set.mem_image_of_mem f ht),h₁⟩

def Blocked (B : V → Prop) (x : V) : Prop :=
  ∀ z, B z → ev z x ≠ 0

lemma nonzero_ev {z x : V} (hx : ev z x ≠ 0) : z ≠ 0 := by
  intro he
  simp [he,ev_apply] at hx

/-- On a plane of points killed by z, pick two independent probes
and use each to form a finite cover. -/
lemma probe (hb : Stable B) {z : V} (hz : B z) {x y : V}
    (hx : ev z x = 0) (hy : ev z y = 0) (hli : LinearIndependent ℂ ![x,y]) :
    ∃ s : Set V, s.Finite ∧ (∀ v ∈ s, ev v x ≠ 0 ∧ ev v y = 0) ∧
      ∀ a, Blocked B a → ∃ v ∈ s, ev v a = 0 := by
  obtain ⟨w,hw,hw'⟩ := sep_eval hli
  obtain ⟨s,hs,he,hcov⟩ := cover hb hz w (R := fun v => ev v x ≠ 0 ∧ ev v y = 0)
    ⟨hw,hw'⟩ (by
      intro t ht
      rw [eval_line,eval_line,hx,hy,hw',zero_add,zero_add,mul_zero]
      exact ⟨mul_ne_zero ht hw,rfl⟩)
  exact ⟨s,hs,he,fun a ha => hcov a (fun _ h => ha _ h)⟩

theorem few_blocked (hb : Good B) : Few (Blocked B) := by
  obtain ⟨z,hz,hn⟩ := hb.meet Good.nonzero
  let P : Plane := ⟨_,plane_dim hn⟩
  obtain ⟨x,y,_,hx,_,hy,hli⟩ := Few.exists_two P.not_few
  have hx' : ev z x = 0 := LinearMap.mem_ker.mp hx
  have hy' : ev z y = 0 := LinearMap.mem_ker.mp hy
  obtain ⟨s,hs,h₁,hc⟩ := probe hb.stable hz hx' hy' hli
  obtain ⟨t,ht,h₂,hd⟩ := probe hb.stable hz hy' hx' (pairLI_flip hli)
  apply Few.pair_cover hs ht (fun a _ ha => ⟨hc a ha,hd a ha⟩)
  intro u hu v hv
  obtain ⟨hux,_⟩ := h₁ u hu
  obtain ⟨hvy,hvx⟩ := h₂ v hv
  have hne : LinearMap.ker (ev u) ≠ LinearMap.ker (ev v) :=
    fun he => hux (LinearMap.mem_ker.mp (he.symm ▸ LinearMap.mem_ker.mpr hvx))
  exact (Few.two_equations (nonzero_ev hux) (nonzero_ev hvy) hne).mono
    (fun _ _ he => he.2)

lemma through_many (hb : Good B) (ha : ¬ Few A) :
    ∃ x : V, x ≠ 0 ∧ A x ∧ ∃ z : V, B z ∧ ev z x = 0 := by
  obtain ⟨x,hx,hA,h⟩ := Few.outside ha (few_blocked hb)
  unfold Blocked at h
  push Not at h
  exact ⟨x,hx,hA,h⟩

def AtMostOne (A B : V → Prop) : Prop :=
  ∀ z, B z → ∀ x y, x ≠ 0 → y ≠ 0 → A x → A y →
    ev z x = 0 → ev z y = 0 → ray x = ray y

lemma second_normal {x z : V} (hx : x ≠ 0) (hz : z ≠ 0) (_h : ev z x = 0) :
    ∃ w : V, ev w x = 0 ∧ LinearIndependent ℂ ![z,w] := by
  obtain ⟨w,hw,hwn,hne⟩ := (Few.point z).avoid (plane_dim hx).ge
  exact ⟨w,(ev_comm _ _).trans (LinearMap.mem_ker.mp hw),
    li_of_ne_ray hz hwn (Ne.symm hne)⟩

lemma through_cover (hb : Stable B) (hu : AtMostOne A B)
    {x z : V} (hx : x ≠ 0) (ha : A x) (hz : B z) (hn : z ≠ 0) (h : ev z x = 0) :
    ∃ s : Set V, s.Finite ∧ (∀ v ∈ s, v ≠ 0 ∧ ev v x = 0) ∧
      ∀ y : V, y ≠ 0 → A y → ∃ v ∈ s, ev v y = 0 := by
  obtain ⟨w,hw,hli⟩ := second_normal hx hn h
  obtain ⟨s,hs,he,hcov⟩ := cover hb hz w (R := fun v => v ≠ 0 ∧ ev v x = 0)
    ⟨pairLI_right_ne hli,hw⟩ (fun t _ => ⟨Few.affine_ne hli t,by rw [eval_line,h,hw,mul_zero,zero_add]⟩)
  refine ⟨insert w s,hs.insert _,?_,?_⟩
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|h'
    · exact ⟨pairLI_right_ne hli,hw⟩
    · exact he _ h'
  · intro y hy hy'
    by_cases hr : ray x = ray y
    · refine ⟨w,Set.mem_insert _ _,?_⟩
      exact LinearMap.mem_ker.mp (ray_transfer hr (LinearMap.mem_ker.mpr hw))
    obtain ⟨v,hv,hv'⟩ := hcov y (fun t h₁ h₂ => hr (hu _ h₁ _ _ hx hy ha hy'
      (by rw [eval_line,h,hw,mul_zero,zero_add]) h₂))
    exact ⟨v,Set.mem_insert_of_mem _ hv,hv'⟩

lemma few_off_plane (hb : Stable B) (hu : AtMostOne A B) {x y z w : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : A x) (ha' : A y)
    (hz : B z) (hn : z ≠ 0) (h : ev z x = 0)
    (hw : B w) (hn' : w ≠ 0) (h' : ev w y = 0)
    (hli : LinearIndependent ℂ ![x,y]) :
    Few fun v => A v ∧ v ∉ (Plane.through hli).space := by
  obtain ⟨s,hs,he,hcov⟩ := through_cover hb hu hx ha hz hn h
  obtain ⟨t,ht,hf,hcov'⟩ := through_cover hb hu hy ha' hw hn' h'
  apply Few.pair_cover hs ht (fun v hv hh => ⟨hcov v hv hh.1,hcov' v hv hh.1⟩)
  intro u hu' v hv'
  obtain ⟨hun,hux⟩ := he u hu'
  obtain ⟨hvn,hvy⟩ := hf v hv'
  by_cases heq : LinearMap.ker (ev u) = LinearMap.ker (ev v)
  · let P : Plane := ⟨_,plane_dim hun⟩
    have hm : y ∈ P.space := (show y ∈ LinearMap.ker (ev u) by rw [heq]; exact LinearMap.mem_ker.mpr hvy)
    have hP := P.eq_of_points (Plane.through hli) hli (LinearMap.mem_ker.mpr hux)
      hm (Plane.through_left hli) (Plane.through_right hli)
    apply Few.no_points
    rintro a _ ⟨⟨_,h₀⟩,h₁,_⟩
    exact h₀ (hP ▸ (show a ∈ P.space from LinearMap.mem_ker.mpr h₁))
  exact (Few.two_equations hun hvn heq).mono (fun _ _ hh => hh.2)

/-- A finite-exception version of the one-moving-product reduction,
proved without identifying an algebraic curve. -/
theorem plane_of_atMostOne (hb : Good B) (hu : AtMostOne A B) :
    ∃ X : Plane, Few fun v => A v ∧ v ∉ X.space := by
  by_cases ha : Few A
  · obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact ⟨⟨_,plane_dim hv⟩,ha.mono (fun _ _ h => h.1)⟩
  have hg := hb.both Good.nonzero
  let D := fun v => A v ∧ ¬ Blocked (fun z => B z ∧ z ≠ 0) v
  have hd : ¬ Few D := by
    intro hh
    apply ha
    apply (hh.union (few_blocked hg)).mono
    intro x _ h
    exact (Classical.em (Blocked (fun z => B z ∧ z ≠ 0) x)).symm.imp
      (fun he => ⟨h,he⟩) id
  obtain ⟨x,y,hx,⟨h₁,h₂⟩,hy,⟨h₃,h₄⟩,hli⟩ := Few.exists_two hd
  unfold Blocked at h₂ h₄
  push Not at h₂ h₄
  obtain ⟨z,⟨hz,hn⟩,he⟩ := h₂
  obtain ⟨w,⟨hw,hn'⟩,he'⟩ := h₄
  exact ⟨_,few_off_plane hb.stable hu hx hy h₁ h₃ hz hn he hw hn' he' hli⟩


lemma good_twice {x z : V} (hb : Stable B) (hx : x ≠ 0)
    (hz : B z) (hn : z ≠ 0) (he : ev z x = 0) :
    ∃ w, B w ∧ ev w x = 0 ∧ LinearIndependent ℂ ![z,w] := by
  obtain ⟨u,hu,hi⟩ := second_normal hx hn he
  let f : ℂ → V := fun t => z + t • u
  have hc : Curve f := (Curve.const z).add (Curve.smul Scalar.param (Curve.const u))
  have hf : B (f 0) := by simpa [f] using hz
  have hne : ∀ᶠ t : ℂ in cofinite, t ≠ 0 :=
    Scalar.param.generic_ne (u := 1) one_ne_zero
  obtain ⟨t,ht,ht'⟩ := ((hb hc 0 hf).and hne).exists
  refine ⟨f t,ht,?_,li_of_ne_ray hn (Few.affine_ne hi t) ?_⟩
  · unfold f
    rw [eval_line,he,hu,mul_zero,zero_add]
  · intro h
    exact ht' (Few.affine_inj hi (a₁ := t) (a₂ := 0) (by simpa using h.symm))

theorem two_through_many (hb : Good B) (ha : ¬ Few A) :
    ∃ x z w : V, x ≠ 0 ∧ A x ∧ B z ∧ B w ∧ ev z x = 0 ∧ ev w x = 0 ∧
      LinearIndependent ℂ ![z,w] := by
  obtain ⟨x,hx,hh,z,⟨hz,hn⟩,he⟩ := through_many (hb.both Good.nonzero) ha
  obtain ⟨w,hw,he',hi⟩ := good_twice hb.stable hx hz hn he
  exact ⟨x,z,w,hx,hh,hz,hw,he,he',hi⟩

lemma bad_normal_finite (hb : Good B) :
    Few fun x => ¬ ∃ z : V, B z ∧ ev z x = 0 := by
  apply (few_blocked hb).mono
  exact fun _ _ hx z hz he => hx ⟨z,hz,he⟩

end Pencil

variable {h : TwoQuditOp 3}

def Branches (h : TwoQuditOp 3) (x : V) : Prop := 2 ≤ Module.finrank ℂ (succ h x)

lemma few_branches (hp : NoPred h) : Few (Branches h) := by
  by_contra he
  obtain ⟨x,y,hx,hs,_,ht,hli⟩ := Few.exists_two he
  obtain ⟨_,hc⟩ := only_one_successor_branch hp hx hs ht
  exact pairLI_smul hli hc

lemma few_from_branches (hp : NoPred h) :
    Few fun x => ∃ v, v ≠ 0 ∧ Branches h v ∧ tensorVecQ x v ∈ opKerQ h :=
  Few.from_targets hp (few_branches hp)

lemma good_avoid_branches (hp : NoPred h) :
    Good (Avoid (fun x => Branches h x ∨ ∃ v, v ≠ 0 ∧ Branches h v ∧
      tensorVecQ x v ∈ opKerQ h)) :=
  good_avoid ((few_branches hp).union (few_from_branches hp))

lemma ready_pair (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Good fun z => Function.Surjective (EdgeRank.left (opKerQ h) z) ∧
      Avoid (fun x => Branches h x ∨ ∃ v, v ≠ 0 ∧ Branches h v ∧
        tensorVecQ x v ∈ opKerQ h) z :=
  (good_pair h hk.ge hn).both (good_avoid_branches hp)

lemma two_for_sources (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) {A : V → Prop} (ha : ¬ Few A) :
    ∃ x z w : V, x ≠ 0 ∧ A x ∧
      Function.Surjective (EdgeRank.left (opKerQ h) z) ∧
      Function.Surjective (EdgeRank.left (opKerQ h) w) ∧
      ev z x = 0 ∧ ev w x = 0 ∧ LinearIndependent ℂ ![z,w] ∧ ¬ Branches h x := by
  obtain ⟨x,z,w,hx,hu,⟨hz,hz'⟩,⟨hw,_⟩,he,he',hi⟩ :=
    Pencil.two_through_many (ready_pair hp hk hn) ha
  exact ⟨x,z,w,hx,hu,hz,hw,he,he',hi,fun hb => hz' x hx (Or.inl hb) he⟩


def Ready (h : TwoQuditOp 3) (z : V) : Prop :=
  Function.Surjective (EdgeRank.left (opKerQ h) z) ∧
    Avoid (fun x => Branches h x ∨ ∃ v, v ≠ 0 ∧ Branches h v ∧
      tensorVecQ x v ∈ opKerQ h) z

lemma Ready.small {z x : V} (hr : Ready h z) (hx : x ≠ 0) (he : ev z x = 0) :
    Module.finrank ℂ (succ h x) ≤ 1 :=
  Nat.le_of_not_gt (fun h₀ => hr.2 x hx (Or.inl h₀) he)

lemma Ready.no_edge {z x v : V} (hr : Ready h z) (hx : x ≠ 0) (he : ev z x = 0)
    (hv : v ≠ 0) (hb : Branches h v) : tensorVecQ x v ∉ opKerQ h :=
  fun h₀ => hr.2 x hx (Or.inr ⟨v,hv,hb,h₀⟩) he

lemma Ready.rank {z : V} (hr : Ready h z) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    Module.finrank ℂ (pencil h z) = 2 := by
  have hh := pencil_rank_add h z
  rw [hk,LinearMap.range_eq_top.mpr hr.1,finrank_top,Module.finrank_fin_fun,
    pencil_finrank] at hh
  exact (show ∀ n : ℕ, 3+n = 5 → n = 2 by omega) _ hh

end
end QBranch
end PU2
