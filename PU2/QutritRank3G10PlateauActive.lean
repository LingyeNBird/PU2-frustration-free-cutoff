module

public import PU2.QutritRank3G10PlateauCount

@[expose] public section


/-!
# The last active states and generic first cuts

When the top space has dimension one, a generic first contraction
produces a line outside the two-dimensional last slice span. Thus
both last states survive projection. A one-dimensional interior
state would persist to the last step. In the absence of successor
branching the reverse two-state rule also bounds all earlier states.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

/-- A condition holding on a nonempty polynomial open set. -/
def Often (A : V → Prop) : Prop := ∃ B, Good B ∧ ∀ x, B x → A x

namespace Often
variable {A B : V → Prop}

lemma of_good (H : Good A) : Often A := ⟨_,H,fun _ h => h⟩

lemma all (H : ∀ x, A x) : Often A := ⟨_,Good.nonzero,fun x _ => H x⟩

lemma «exists» (H : Often A) : ∃ x, A x := by
  obtain ⟨_,⟨_,x,hx⟩,he⟩ := H
  exact ⟨x,he x hx⟩

lemma mono (H : Often A) (he : ∀ x, A x → B x) : Often B := by
  obtain ⟨C,hC,hf⟩ := H
  exact ⟨C,hC,fun x hx => he x (hf x hx)⟩

lemma and (H : Often A) (K : Often B) : Often fun x => A x ∧ B x := by
  obtain ⟨C,hC,hf⟩ := H
  obtain ⟨D,hD,hg⟩ := K
  exact ⟨_,hC.both hD,fun x h => ⟨hf x h.1,hg x h.2⟩⟩

lemma meet (H : Often A) (K : Often B) : ∃ x, A x ∧ B x := (H.and K).exists

lemma finite {ι : Type} {S : Set ι} (hs : S.Finite) {P : ι → V → Prop}
    (hp : ∀ i ∈ S, Often (P i)) : Often fun x => ∀ i ∈ S, P i x := by
  classical
  induction S, hs using Set.Finite.induction_on with
  | empty => exact all (by simp)
  | @insert i S _ _ ih =>
    apply ((hp i (Set.mem_insert _ _)).and
      (ih (fun j hj => hp j (Set.mem_insert_of_mem _ hj)))).mono
    rintro x ⟨hi,hS⟩ j hj
    rcases Set.mem_insert_iff.mp hj with rfl | h
    · exact hi
    exact hS j h

end Often

lemma AvoidSubspace {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {T : V →ₗ[ℂ] E} {S : Submodule ℂ E} (hn : ¬ LinearMap.range T ≤ S) :
    Often fun z => T z ∉ S := by
  let L := S.mkQ.comp T
  have hg : Good fun z => L z ≠ 0 := by
    refine ⟨Stable.pull Stable.nonzero (fun hc => hc.map L),?_⟩
    by_contra! he
    apply hn
    rintro _ ⟨z,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).mp (he z)
  exact (Often.of_good hg).mono fun _ hz he => hz ((Submodule.Quotient.mk_eq_zero S).mpr he)

lemma often_zero (hd : dim h m = 0) : Often fun z => D h m z = ⊥ :=
  (Often.of_good (good_cut h m)).mono fun _ he => Submodule.finrank_eq_zero.mp (he.trans hd)

lemma project_inj {Φ : GS h (n+1)} (hr : hilb h (n+1) = 1)
    (hn : Φ ≠ 0) {S : Submodule ℂ (GS h n)} (ho : headCut Φ z ∉ S) :
    Function.Injective ((project h n z).comp S.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨Ψ,hΨ⟩ := (project_zero _ _ _ _).mp (show project h n z x.val = 0 from hx)
  obtain ⟨e⟩ := exists_coordinate (GS h (n+1)) hr
  have hv : ∃ c : ℂ, c • Φ = Ψ := by
    have he := e.map_ne_zero_iff.mpr hn
    exact ⟨e Ψ / e Φ,e.injective (by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ he])⟩
  obtain ⟨c,rfl⟩ := hv
  rw [map_smul] at hΨ
  by_cases hc : c = 0
  · exact Subtype.ext (hΨ.symm.trans (by rw [hc,zero_smul]; rfl))
  exact (ho ((S.smul_mem_iff hc).mp (hΨ.symm ▸ x.property))).elim

lemma back_le_state (Φ : GS h (n+1)) (z : V) :
    (backs Φ).map (project h n z) ≤ state h z (n+1) n := by
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  rw [tail_val,rightCut,LinearMap.sum_apply,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [LinearMap.smul_apply,map_smul]
  apply Submodule.smul_mem
  have ht : project h (n+1) z Φ ∈ state h z (n+1) (n+1) := by rw [state_last le_rfl]; trivial
  exact Band.below_le.mp (state_closed h z (n+1) n) i _ ht

lemma active_back {Φ : GS h (n+1)} (hr : hilb h (n+1) = 1)
    (hn : Φ ≠ 0) (ho : headCut Φ z ∉ backs Φ) :
    finrank ℂ (backs Φ) ≤ size h z (n+1) n := by
  have he := LinearMap.finrank_range_of_inj (project_inj hr hn ho)
  rw [← he]
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact back_le_state Φ z (show project _ _ _ x.val ∈ (backs Φ).map (project h n z)
    from ⟨_,x.property,rfl⟩)

variable {N k : ℕ}

/-- A first cut attaining zero at m and leaving two last active states. -/
structure Ready (h : TwoQuditOp 3) (m k N : ℕ) (z : V) : Prop extends Run h m k N where
  cut_zero : D h m z = ⊥
  width : 2 ≤ size h z N (N-1)

lemma Run.ready (R : Run h m k N) : Often (Ready h m k N) := by
  have ho := R.order
  have hl := R.space
  rcases R.small_end with he | he
  · obtain ⟨i,rfl⟩ : ∃ i, N = i+2 := ⟨N-2,by omega⟩
    obtain ⟨ψ,hψ,hm⟩ := R.last.alive
    let Φ : GS h (i+2) := ⟨ψ,hm⟩
    have hn : Φ ≠ 0 := fun hh => hψ (congrArg Subtype.val hh)
    obtain ⟨h₁,h₂⟩ := R.last_sizes
    obtain ⟨hb,hf,_⟩ := terminal_planes R.base R.hp R.big hn
      (h₁.trans (by rw [he])) (h₂.le.trans (by rw [he]))
    exact ((often_zero R.zero).and (AvoidSubspace hf)).mono
      fun _ hz => ⟨R,hz.1,hb.ge.trans (active_back he hn hz.2)⟩
  apply (often_zero R.zero).mono
  intro z hz
  refine ⟨R,hz,?_⟩
  by_contra! hu
  have ht := size_pos R.last R.start hz (by omega : m ≤ N-1) (by omega)
  obtain ⟨i,rfl⟩ : ∃ i, N = i+2 := ⟨N-2,by omega⟩
  have hh := size_one R.hp R.start hz (by omega : m ≤ i) (R.regular z hz _ (by omega))
    (by change 0 < size h z (i+2) (i+1) at ht; change size h z (i+2) (i+1) < 2 at hu; omega : size h z (i+2) (i+1) = 1)
  rw [last_size R.last R.start hz (by omega),he] at hh
  omega


namespace Ready
variable (R : Ready h m k N z)
include R

lemma det {i : ℕ} (hi : m ≤ i) : (red h z N i).Detect := red_detect R.start R.cut_zero hi

lemma red_regularAt {i : ℕ} (hi : k ≤ i) : (red h z N i).RegularAt h :=
  red_regular (R.toRun.regular _ R.cut_zero _ hi)

lemma lower {i : ℕ} (hi : k < i) (hl : i < N) : 2 ≤ size h z N i := by
  have ho := R.order
  by_contra! hu
  have hle (r : ℕ) (hr : i ≤ r) (hr' : r < N) : size h z N r ≤ 1 := by
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      have hh := size_pos R.last R.start R.cut_zero (by omega : m ≤ r) (by omega)
      specialize ih (by omega)
      obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
      exact size_one R.hp R.start R.cut_zero (by omega) (R.toRun.regular _ R.cut_zero _ (by omega))
        (le_antisymm ih hh)
  exact (by decide : ¬ 2 ≤ 1) (R.width.trans (hle _ (by omega) (by omega)))

lemma exact_size {i : ℕ} (hi : k < i) (hl : i < N) (he : diff h i = 2) :
    size h z N i = 2 ∧ state h z N i = ⊤ := by
  have hn := R.order.trans hi.le
  exact ⟨le_antisymm ((states_le R.start R.cut_zero hn).trans he.le) (R.lower hi hl),
    states_top R.start R.cut_zero hn (he.le.trans (R.lower hi hl))⟩

lemma end_one : size h z N (N-1) = 2 ∧ state h z N (N-1) = ⊤ :=
  R.exact_size (by have := R.space; omega) (by have := R.space; omega) R.toRun.one_back

lemma end_two : size h z N (N-2) = 2 ∧ state h z N (N-2) = ⊤ :=
  R.exact_size (by have := R.space; omega) (by have := R.space; omega) R.toRun.two_back

lemma end_three (he : hilb h N = 2) : size h z N (N-3) = 2 ∧ state h z N (N-3) = ⊤ :=
  R.exact_size (by have := R.space; omega) (by have := R.space; omega) (R.toRun.three_back he)

lemma top : size h z N N = hilb h N :=
  last_size R.last R.start R.cut_zero (R.order.trans (by have := R.space; omega))

lemma plain (hs : NoSucc h) {i : ℕ} (hi : k < i) (hl : i < N) : size h z N i = 2 := by
  have ho := R.order
  have ht (r : ℕ) (hr : k < r) (hr' : r < N) (d : ℕ) (he : r+d = N-1) :
      size h z N r = 2 := by
    induction d generalizing r with
    | zero =>
      rw [Nat.add_zero] at he
      exact he.symm ▸ R.end_one.1
    | succ d ih =>
      by_cases hh : r = N-2
      · exact hh.symm ▸ R.end_two.1
      have hu : r+2 < N := by omega
      have hs' := ih (r+1) (by omega) (by omega) (by omega)
      exact le_antisymm ((red_join h z N r).previous R.hp hs R.base (red_active hr')
        (red_active (by omega)) (R.det (by omega)) hs' (R.lower (by omega) hu)) (R.lower hr hr')
  exact ht i hi hl (N-1-i) (by omega)

end Ready

end
end G10
end QR3
end PU2
