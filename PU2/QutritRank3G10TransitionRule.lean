module

public import PU2.QutritRank3G10TransitionColumns

@[expose] public section


/-!
# The transition rule without root multiplicities

At a two-dimensional interface three independent columns give a
product column. The preceding interface then also has a product
column, by predecessor uniqueness. Complement its two state vectors
and project away from the earlier one. The projected columns land in
a successor space, and the kernel of the projection has dimension
at most one. If that successor space is a plane, impose its equation
on the other coordinate as well. The two-coordinate plane lemma gives
a second product whose predecessor is a forbidden branching letter.
This works with a single branching side whenever pure columns avoid
that branch.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
open Module
namespace Band
variable {P : Band E F} {Q : Band F G} {a : E} {b : F} {c : G}

/-- There is no common one-dimensional output state. -/
def Wide (P : Band E F) : Prop :=
  ∀ a : E, a ≠ 0 → ∃ f : Dual ℂ E, f a = 0 ∧ ∃ b, P.col f b ≠ 0

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Active.wide (H : P.Active) (he : 2 ≤ finrank ℂ E) : P.Wide := by
  intro a ha
  obtain ⟨b,_,hi⟩ := second_of_two (S := ⊤) (by rw [finrank_top]; exact he) ha
  obtain ⟨_,g,_,_,h₁,h₂⟩ := two_duals hi
  refine ⟨g,h₁,?_⟩
  by_contra! hn
  have hg := H g (fun i b => congrFun (hn b) i)
  exact zero_ne_one ((congrArg (fun f : Dual ℂ E => f b) hg).symm.trans h₂)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma wide_pair (H : P.Wide) (D : Duo F) (hp : P.Pure D.a v a) :
    ∃ f : Dual ℂ E, f a = 0 ∧ P.col f D.b ≠ 0 := by
  obtain ⟨f,hf,b,hb⟩ := H a hp.1
  refine ⟨f,hf,?_⟩
  intro he
  apply hb
  have he' := congrArg (P.col f) (D.expand b)
  rw [map_add,map_smul,map_smul,hp.col_eq,hf,zero_smul,he,smul_zero,smul_zero,add_zero] at he'
  exact he'.symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma collinear {f : Dual ℂ E} (ha : a ≠ 0) (he : ∀ f : Dual ℂ E, f a = 0 → P.col f b = 0)
    (hf : f a = 1) (i : Fin 3) : P.s i b = P.col f b i • a := by
  have hm : P.s i b ∈ Submodule.span ℂ {a} := by
    by_contra hn
    obtain ⟨g,hg,hh⟩ := dual_sep ha hn
    exact one_ne_zero (hh.symm.trans (congrFun (he g hg) i))
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
  change P.s i b = f (P.s i b) • a
  rw [← hk,map_smul,hf,smul_eq_mul,mul_one]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Detect.line_inj (H : P.Detect) {f : Dual ℂ E} {T : Submodule ℂ F}
    (hl : ∀ b ∈ T, ∀ i, P.s i b = P.col f b i • a) :
    Function.Injective ((P.col f).comp T.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  apply Subtype.ext
  apply H
  intro i
  rw [hl _ b.property,show P.col f b.val = 0 from hb,Pi.zero_apply,zero_smul]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma Join.into (H : Join h P Q) {f : Dual ℂ F}
    (he : ∀ i, Q.s i c = Q.col f c i • b) (g : Dual ℂ E) :
    tensorVecQ (P.col g b) (Q.col f c) ∈ opKerQ h := by
  have hh : tensorVecQ (P.col g b) (Q.col f c) = fun p => g (P.s p.1 (Q.s p.2 c)) := by
    funext p
    rw [he,map_smul,map_smul,smul_eq_mul,mul_comm]
    rfl
  exact hh ▸ H g c

omit [FiniteDimensional ℂ F] in
lemma Join.single (H : Join h P Q) (hp : NoPred h)
    (hd : P.Detect) (hr : P.RegularAt h) (hq : Q.Detect)
    (hb : b ≠ 0) (f : Dual ℂ F) {T : Submodule ℂ G}
    (hl : ∀ c ∈ T, ∀ i, Q.s i c = Q.col f c i • b) :
    finrank ℂ T ≤ 1 := by
  by_contra! hbig
  obtain ⟨c,hc,hc'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank ℂ T))
  have hv : Q.col f c ≠ 0 := fun he => hc' (hq _ (fun i => by rw [hl c hc i,he,Pi.zero_apply,zero_smul]))
  obtain ⟨u,a,hu,_⟩ := propagate H hp hd (show Q.Pure c (Q.col f c) b from ⟨hb,hv,hl c hc⟩)
  obtain ⟨g,hg⟩ := unit_dual hu.1
  have hi := hq.line_inj hl
  have hs : LinearMap.range ((Q.col f).comp T.subtype) ≤ succ h u := by
    rintro _ ⟨k,rfl⟩
    have he := H.into (hl k.val k.property) g
    rw [hu.col_eq,hg,one_smul] at he
    exact he
  exact hbig.not_ge ((LinearMap.finrank_range_of_inj hi).ge.trans
    ((Submodule.finrank_mono hs).trans (hr _ _ _ hu)))

theorem Join.narrow (H : Join h P Q) (hp : NoPred h)
    (hd : P.Detect) (hr : P.RegularAt h) (hq : Q.Detect)
    (hn : ¬ Q.Wide) : finrank ℂ G ≤ 1 := by
  unfold Wide at hn
  push Not at hn
  obtain ⟨b,hb,he⟩ := hn
  obtain ⟨f,hf⟩ := unit_dual hb
  have hh := H.single hp hd hr hq hb f (T := ⊤) (fun c _ => collinear hb (fun g hg => he g hg c) hf)
  rwa [finrank_top] at hh

omit [FiniteDimensional ℂ F] in
lemma Join.drop (H : Join h P Q) (hp : NoPred h) (hd : P.Detect)
    (hr : P.RegularAt h) (hq : Q.Detect) (D : Duo F) :
    finrank ℂ (LinearMap.ker (Q.col D.g)) ≤ 1 := by
  apply H.single hp hd hr hq D.na D.f
  intro c hc i
  rw [Q.in_basis D,LinearMap.mem_ker.mp hc,Pi.zero_apply,zero_smul,add_zero]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma Join.project (H : Join h P Q) (D : Duo F) (ha : P.Pure D.a v a)
    {f : Dual ℂ E} (hf : f a = 0) (c : G) :
    Q.col D.g c ∈ succ h (P.col f D.b) := by
  have hh := H.pair D f c
  rw [ha.col_eq,hf,zero_smul,tensor_zero_l,zero_add] at hh
  exact hh

lemma Join.branch_col (H : Join h P Q) (hp : NoPred h) (hd : P.Detect)
    (hr : P.RegularAt h) (hq : Q.Detect) (D : Duo F) (hs : finrank ℂ (succ h u) = 2)
    (hg : ∀ c, Q.col D.g c ∈ succ h u) (hu : u ≠ 0) :
    finrank ℂ G ≤ 2 := by
  obtain ⟨z,_,he⟩ := (Plane.mk _ hs).equation
  change succ h u = LinearMap.ker (ev z) at he
  by_contra! hbig
  let L := (ev z).comp (Q.col D.f)
  have ht : 2 ≤ finrank ℂ (LinearMap.ker L) := by
    have ht := LinearMap.finrank_range_add_finrank_ker L
    have hl := Submodule.finrank_le (LinearMap.range L)
    rw [finrank_self] at hl
    omega
  obtain ⟨c,hc,w,b,hb⟩ := hq.pure_in_plane D hs ht
    (fun k hk => by rw [he]; exact hk) (fun k _ => hg k)
  have hw : w ∈ succ h u := by
    obtain ⟨f,hf⟩ := unit_dual hb.1
    have hx := Q.row_eq D f c
    rw [hb.col_eq,hf,one_smul] at hx
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (by rw [he]; exact hc))
      (Submodule.smul_mem _ _ (hg c))
  obtain ⟨v,d,hv,hvw⟩ := propagate H hp hd hb
  have hy := hr _ _ _ hv
  rw [succ_ray_eq h (ray_pred hp hv.2.1 hb.2.1 hu hvw hw),hs] at hy
  omega


theorem Join.two_states (H : Join h P Q) (hp : NoPred h) (Fh : FinCase h)
    (hd : P.Detect) (hr : P.RegularAt h) (hw : P.Wide) (hq : Q.Detect)
    (hm : finrank ℂ F = 2) : finrank ℂ G ≤ 2 := by
  by_contra! hbig
  obtain ⟨c,v,b,hc⟩ := hq.pure_of_three hm hbig
  obtain ⟨u,a,ha,_⟩ := propagate H hp hd hc
  obtain ⟨D,rfl⟩ := Duo.of_first hm hc.1
  obtain ⟨f,hf,he⟩ := wide_pair hw D ha
  have hh := H.project D ha hf
  have hk := H.drop hp hd hr hq D
  have ht := LinearMap.finrank_range_add_finrank_ker (Q.col D.g)
  have hle : LinearMap.range (Q.col D.g) ≤ succ h (P.col f D.b) := by
    rintro _ ⟨k,rfl⟩
    exact hh k
  have hs := Submodule.finrank_mono hle
  have hx := succ_lt_top Fh.finite he
  exact hbig.not_ge (H.branch_col hp hd hr hq D (le_antisymm hx ((show 2 ≤ finrank ℂ ↥(LinearMap.range (Q.col D.g)) by omega).trans hs)) hh he)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma regular_of_unique (hs : NoSucc h) (P : Band E F) : P.RegularAt h :=
  fun _ _ _ he => hs _ he.2.1

theorem Join.previous (H : Join h P Q) (hp : NoPred h) (hs : NoSucc h) (Fh : FinCase h)
    (ha : P.Active) (hb : Q.Active) (hc : Q.Detect)
    (hm : finrank ℂ F = 2) (hl : 2 ≤ finrank ℂ G) : finrank ℂ E ≤ 2 := by
  have hh := H.flip_join.two_states ((noPred_rev h).mpr hs) Fh.reverse hb.flip_detect
    (regular_of_unique ((noSucc_rev h).mpr hp) _)
    (hc.flip_active.wide (by rwa [Subspace.dual_finrank_eq])) ha.flip_detect
    (by rwa [Subspace.dual_finrank_eq])
  rwa [Subspace.dual_finrank_eq] at hh

/- A single previous state forces a one-dimensional output, if
one has a preceding transition whose pure columns cannot branch. -/
theorem Join.same_line (H : Join h P Q) (hp : NoPred h) (hd : P.Detect)
    (hr : P.RegularAt h) (hq : Q.Detect) (hm : finrank ℂ F = 1) :
    finrank ℂ G ≤ 1 := by
  apply H.narrow hp hd hr hq
  obtain ⟨g⟩ := exists_coordinate _ hm
  intro hw
  obtain ⟨f,hf,c,he⟩ := hw (g.symm 1) (g.symm.map_ne_zero_iff.mpr one_ne_zero)
  apply he
  funext i
  have hh : Q.s i c = g (Q.s i c) • g.symm 1 := by
    apply g.injective
    rw [map_smul,g.apply_symm_apply,smul_eq_mul,mul_one]
  change f (Q.s i c) = 0
  rw [hh,map_smul,hf,smul_zero]

end Band

end
end G10
end QR3
end PU2
