module

public import PU2.QutritRank3G10HeightOneTailBound

@[expose] public section


/-!
# Three tests give a common projected prefix

Two independent tests supply independent fixed-end words in the
same initial fiber. Its intersection with the last-slice plane
identifies that plane. The third test forces both evaluated planes
into the same one-dimensional subspace at the preceding length.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {a b p q r s : V} {k : ℕ}

lemma independent_tests (hp : NoPred h) (hl : NoPath h (n+1))
    (hi : LinearIndependent ℂ ![r,s]) {Φ Ψ : GS h (n+1)}
    (hm : Φ ≠ 0) (hn : Ψ ≠ 0) (hr : rightCut h n r Φ = 0)
    (hs : rightCut h n s Ψ = 0) :
    LinearIndependent ℂ ![Φ,Ψ] := by
  apply pair_of_outside hm
  intro hh
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hh
  have ht := tail_line hi (Φ := c • Φ) (by rw [map_smul,hr,smul_zero]) hs
  exact (by decide : ¬ 2 ≤ 1) ((tail_two hp hl hn).trans ht)

lemma at_least_two {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {S : Submodule ℂ E} {a b : E} (hi : LinearIndependent ℂ ![a,b]) (ha : a ∈ S)
    (hb : b ∈ S) : 2 ≤ finrank ℂ S := by
  have hl : Submodule.span ℂ (Set.range ![a,b]) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ha
    exact hb
  have hh := Submodule.finrank_mono hl
  rwa [finrank_span_eq_card hi,Fintype.card_fin] at hh

lemma forced_fiber (A : FinCase h) (hp : NoPred h) (hl : NoPath h (n+1))
    {Φ : GS h (n+2)} (hn : Φ ≠ 0) (hr : finrank ℂ (backs Φ) = 2)
    (hg : hilb h (n+1) = 3) (hv : v ≠ 0) (hf : 2 ≤ finrank ℂ (fiber h (n+1) v)) :
    backs Φ = fiber h (n+1) v := by
  have hm := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (fiber_proper A hv hn))
  change finrank ℂ (GS h (n+1)) = 3 at hg
  rw [finrank_top,hg] at hm
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (backs Φ) (fiber h (n+1) v)
  have ht := Submodule.finrank_le (backs Φ ⊔ fiber h (n+1) v)
  rw [hg] at ht
  have he : finrank ℂ (fiber h (n+1) v) = 2 := le_antisymm (Nat.le_of_lt_succ hm) hf
  rw [hr,he] at hh
  have hx : 1 ≤ finrank ℂ ↥(backs Φ ⊓ fiber h (n+1) v) := by
    have hl' : 4 ≤ 3 + finrank ℂ ↥(backs Φ ⊓ fiber h (n+1) v) :=
      hh.ge.trans (Nat.add_le_add ht le_rfl)
    omega
  obtain ⟨Ψ,⟨h₁,h₂⟩,hΨ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hx)
  exact Submodule.eq_of_le_of_finrank_eq (back_fiber hp hl hr hΨ h₁ h₂) (hr.trans he.symm)

def ImageLine {h : TwoQuditOp 3} {n : ℕ} (S : Submodule ℂ (GS h (n+1))) (p : V) : Prop :=
  ∃ (r s : V) (U : Submodule ℂ (GS h n)), LinearIndependent ℂ ![r,s] ∧
    ev r p = 0 ∧ ev s p = 0 ∧ finrank ℂ U ≤ 1 ∧
    ∀ Ψ ∈ S, rightCut h n r Ψ ∈ U ∧ rightCut h n s Ψ ∈ U

lemma common_projection (hp : NoPred h) (hl : NoPath h (n+1))
    {S : Submodule ℂ (GS h (n+1))} (hd : finrank ℂ S = 2) (hn : p ≠ 0)
    (hr : ev r p = 0) (hs : ev s p = 0) (ht : ev t p = 0)
    (hi : LinearIndependent ℂ ![r,s]) (hj : LinearIndependent ℂ ![r,t])
    (hk : LinearIndependent ℂ ![s,t])
    {A B C : GS h (n+1)} (ha : A ∈ S) (hb : B ∈ S) (hc : C ∈ S)
    (na : A ≠ 0) (nb : B ≠ 0) (nc : C ≠ 0)
    (ea : rightCut h n r A = 0) (eb : rightCut h n s B = 0) (ec : rightCut h n t C = 0) :
    ImageLine S p := by
  let U := Submodule.span ℂ {tailCut C r}
  have h₁ : tailCut C r ≠ 0 := fun he =>
    (by decide : ¬ 2 ≤ 1) ((tail_two hp hl nc).trans (tail_line hj he ec))
  have h₂ : tailCut C r ∈ U := Submodule.mem_span_singleton_self _
  have h₃ : tailCut C s ∈ U := by
    have hh {w : V} (he : ev w p = 0) : w ∈ LinearMap.ker (ev p) :=
      LinearMap.mem_ker.mpr ((ev_comm _ _).trans he)
    obtain ⟨c,d,hc'⟩ := mix_of_mem hj (plane_dim hn) (hh hr) (hh ht) (hh hs)
    rw [hc',map_add,map_smul,map_smul,tail_val C t,ec,smul_zero,add_zero]
    exact U.smul_mem _ h₂
  refine ⟨r,s,U,hi,hr,hs,(finrank_span_singleton h₁).le,?_⟩
  intro Ψ hΨ
  constructor
  · obtain ⟨c,d,rfl⟩ := mix_of_mem (independent_tests hp hl hj na nc ea ec) hd ha hc hΨ
    rw [map_add,map_smul,map_smul,ea,smul_zero,zero_add]
    exact U.smul_mem _ h₂
  obtain ⟨c,d,rfl⟩ := mix_of_mem (independent_tests hp hl hk nb nc eb ec) hd hb hc hΨ
  rw [map_add,map_smul,map_smul,eb,smul_zero,zero_add]
  exact U.smul_mem _ h₃


lemma Gate.back_tests (G : Gate h z (n+1) p) (R : Ready h m k (n+4) z)
    (hb : HeightBound h 1) (hf : Few (Zone h)) (hg : hilb h (n+4) = 1)
    (hl : NoPath h (n+3)) (ha : a ≠ 0) (hh : Branches h a)
    (hv : v ≠ 0) (he : tensorVecQ v a ∈ opKerQ h)
    {Φ : GS h (n+4)} (hn : Φ ≠ 0) : ImageLine (backs Φ) p := by
  have hd : hilb h (n+3) = 3 := R.toRun.last_sizes.1.trans (by rw [hg])
  have hr := (terminal_planes R.base R.hp R.big hn hd
    (show hilb h (n+2) ≤ 5 from R.toRun.last_sizes.2.le.trans (by rw [hg]))).1
  have hw (w : V) (T : Test h (n+2) p w) (hn' : rightCut h (n+3) w Φ ≠ 0) :
      ∃ A ∈ fiber h (n+3) v, A ≠ 0 ∧ rightCut h (n+2) w A = 0 := by
    obtain ⟨A,hA,ea,ht⟩ := G.split R hf hg T
    exact ⟨_,only_initial R.hp hb hl ha hh hv he hA ht ea (top_inj hg hn'),hA,ea⟩
  obtain ⟨r,s,t,T,h₁,U,h₂,W,h₃,hi,hj,hk⟩ :=
    Test.three hf G.long.nz (n+2) (tail_open G.long.nz hr.ge)
  obtain ⟨A,ha,na,ea⟩ := hw _ T h₁
  obtain ⟨B,hb,nb,eb⟩ := hw _ U h₂
  obtain ⟨C,hc,nc,ec⟩ := hw _ W h₃
  have hS := forced_fiber R.base R.hp hl hn hr hd hv
    (at_least_two (independent_tests R.hp hl hi na nb ea eb) ha hb)
  rw [hS] at hr ⊢
  exact common_projection R.hp hl hr G.long.nz T.zero U.zero W.zero hi hj hk ha hb hc na nb nc ea eb ec

end
end G10
end QR3
end PU2
