module

public import PU2.QutritRank3G10PlateauStair

@[expose] public section


/-!
# The two possible last dimensions

A tested last diagonal ray forces a positive fixed boundary dimension
at its singular step. The dimension is minimal on the entire pencil
of tests at this ray. Testing at two independent covectors shows that
this minimum must be one, at either possible top dimension.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

variable {N k : ℕ} {p r s : V}

lemma Test.independent (H : Few (Zone h)) (hp : p ≠ 0) (n : ℕ) :
    ∃ r s, Test h n p r ∧ Test h n p s ∧ LinearIndependent ℂ ![r,s] := by
  have hc : Good fun _ : lineAt p => True := ⟨fun _ _ _ _ => Filter.Eventually.of_forall
    (fun _ => trivial),0,trivial⟩
  obtain ⟨r,s,_,hr,_,hs,_,_,_,hi,_⟩ := Test.three H hp n hc
  exact ⟨_,_,hr,hs,hi⟩

lemma Test.unique_value (H : Test h n p r) (hv : v ≠ 0)
    (hl : Long h v) (he : ev r v = 0) : ray v = ray p :=
  Classical.byContradiction fun hr => H.guard v hv (Or.inl hl) hr he

lemma tail_open (hp : p ≠ 0) {Φ : GS h (n+1)} (hb : 2 ≤ finrank ℂ (backs Φ)) :
    Good fun w : lineAt p => rightCut h n w.val Φ ≠ 0 := by
  let L := (tailCut Φ).comp (lineAt p).subtype
  have ht : ∃ w : lineAt p, L w ≠ 0 := by
    by_contra! he
    obtain ⟨r,s,hr,hs,hi⟩ := two_of_rank (plane_dim hp).ge
    exact (by decide : ¬ 2 ≤ 1) (hb.trans (tail_line hi (he ⟨r,hr⟩) (he ⟨s,hs⟩)))
  exact ⟨Stable.pull (f := L) Stable.nonzero (fun hc => hc.map L),ht⟩

lemma top_inj {Φ : GS h (n+1)} (hg : hilb h (n+1) = 1) (he : rightCut h n r Φ ≠ 0) :
    Function.Injective (rightCut h n r) := by
  have hr := LinearMap.finrank_range_add_finrank_ker (rightCut h n r)
  have hl := Submodule.one_le_finrank_iff.mpr
    (show LinearMap.range (rightCut h n r) ≠ ⊥ from
      fun hh => he (by
        have hm := LinearMap.mem_range_self (rightCut h n r) Φ
        rwa [hh,Submodule.mem_bot] at hm))
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  change finrank ℂ (GS h (n+1)) = 1 at hg
  omega

lemma past_inj (H : Last h n) (r : V) : Function.Injective (rightCut h n r) := by
  rw [injective_iff_map_eq_zero]
  intro Φ _
  by_contra he
  exact H.dies ⟨Φ.val,fun hu => he (Subtype.ext hu),Φ.property⟩

/-- The current transition is singular and its predecessor is injective
at tests through p. The lower degree of the predecessor is n. -/
structure Gate (h : TwoQuditOp 3) (z : V) (n : ℕ) (p : V) : Prop where
  long : Long h p
  probe : Probed h (n+1) z
  previous : ∀ r, Test h (n+1) p r → Function.Injective ((rho h z n).eval r)
  current : ∀ r, Test h (n+1) p r → ¬ Function.Injective ((rho h z (n+1)).eval r)

lemma Stair.gate (S : Stair h z N n) (H : Probed h (n+3) z)
    (hp : p = S.x ∨ p = S.y) (hc : ray S.c ≠ ray p) (hg : ray S.g ≠ ray p)
    (he : state h z N (n+3) = ⊤) : Gate h z (n+2) p :=
  ⟨hp.elim (fun h => h.symm ▸ S.left.long) (fun h => h.symm ▸ S.right.long),
    H,fun _ T => S.last_inj hc hg T he,fun _ T => S.singular hp T⟩

namespace Gate
variable (G : Gate h z n p)
include G

lemma positive (hp : NoPred h) (hn : 1 ≤ n) (hz : D h (n+1) z = ⊥)
    (hg : diff h (n+2) = 2) (hw : ev r p = 0) : 1 ≤ endDim h (n+1) r := by
  obtain ⟨w,T,ht⟩ := G.probe p G.long
  obtain ⟨Ψ,hΨ,he⟩ := end_nonzero hp hn hz hg (G.previous _ T) (G.current _ T) ht
  apply le_trans _ (T.minimal r hw)
  exact Submodule.one_le_finrank_iff.mpr (fun hh => hΨ (by
    rwa [← LinearMap.mem_ker,hh,Submodule.mem_bot] at he))

lemma forced_zero (hp : NoPred h) (hn : 1 ≤ n) (hz : D h (n+1) z = ⊥)
    (hg : diff h (n+2) = 2) (T : Test h (n+1) p r) (h₀ : 2 ≤ endDim h (n+1) r)
    (hk : Function.Injective (rightCut h (n+2) r)) :
    endDim h (n+1) r = 2 ∧ (rho h z (n+1)).eval r = 0 := by
  have hi := G.previous _ T
  have h₁ := G.positive hp hn hz hg T.zero
  have hz' := D_vanish_step h (by omega) hz
  have hh := ker_le hz' hk
  have hr := LinearMap.finrank_range_add_finrank_ker ((rho h z (n+1)).eval r)
  rw [← diff_eq (by omega) hz',hg] at hr
  exact ⟨by omega,LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))⟩


/-- Final space of dimension two. -/
lemma two (R : Ready h m k (n+2) z) (hf : Few (Zone h))
    (hg : hilb h (n+2) = 2) (T : Test h (n+1) p r) :
    endDim h n r = 1 ∧ endDim h (n+1) r = 1 := by
  have ho := R.order
  have hs := R.space
  have hz := D_vanish_of_le h R.start (by omega : m ≤ n+1) R.cut_zero
  have hn : 1 ≤ n := by omega
  have hh : diff h (n+2) = 2 := R.toRun.end_eq.trans hg
  rw [end_lift_eq hn hz (G.previous _ T)]
  suffices h : endDim h (n+1) r = 1 from ⟨h,h⟩
  have hl := G.positive R.hp hn hz hh T.zero
  by_contra he
  obtain ⟨w,s,U,S,hi⟩ := Test.independent hf G.long.nz (n+1)
  have hv (y : V) (Y : Test h (n+1) p y) : endDim h (n+1) y = hilb h (n+2) := by
    rw [hg]
    exact (G.forced_zero R.hp hn hz hh Y (by rw [Y.same T]; omega) (past_inj R.last y)).1
  exact two_end_tests R.hp ((R.base.no_path_fourteen R.hp).later R.big)
    R.last.alive hi (hv w U) (hv s S)

/-- Final space of dimension one. -/
lemma one (R : Ready h m k (n+3) z) (hf : Few (Zone h))
    (hg : hilb h (n+3) = 1) (T : Test h (n+1) p r) :
    endDim h n r = 1 ∧ endDim h (n+1) r = 1 := by
  have ho := R.order
  have hs := R.space
  have hz := D_vanish_of_le h R.start (by omega : m ≤ n+1) R.cut_zero
  have hn : 1 ≤ n := by omega
  have hh : diff h (n+2) = 2 := R.toRun.one_back
  rw [end_lift_eq hn hz (G.previous _ T)]
  suffices h : endDim h (n+1) r = 1 from ⟨h,h⟩
  have hl := G.positive R.hp hn hz hh T.zero
  by_contra he
  obtain ⟨ψ,hψ,hg'⟩ := R.last.alive
  let Φ : GS h (n+3) := ⟨ψ,hg'⟩
  have ht := tail_two R.hp ((R.base.no_path_fourteen R.hp).later R.big)
    (show Φ ≠ 0 from fun h₀ => hψ (congrArg Subtype.val h₀))
  obtain ⟨w,s,_,W,hw,S,hs',_,_,hi,_⟩ := Test.three hf G.long.nz (n+1) (tail_open G.long.nz ht)
  have hv (y : V) (Y : Test h (n+1) p y) (hY : rightCut h (n+2) y Φ ≠ 0) :
      (red h z (n+3) (n+1)).eval y = 0 :=
    red_zero (G.forced_zero R.hp hn hz hh Y (by rw [Y.same T]; omega) (top_inj hg hY)).2
  exact Band.single_support (red_join h z (n+3) (n+1)) (R.det (by omega))
    (R.red_regularAt (by omega)) (red_active (by omega)) R.end_one.1
    (R.top.trans hg) hi (hv _ W hw) (hv _ S hs')

lemma split (R : Ready h m k (n+3) z) (hf : Few (Zone h))
    (hg : hilb h (n+3) = 1) (T : Test h (n+1) p r) :
    ∃ Ψ : GS h (n+2), Ψ ≠ 0 ∧ rightCut h (n+1) r Ψ = 0 ∧ finrank ℂ (fronts Ψ) ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := G.one R hf hg T
  obtain ⟨Ψ,hΨ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp
      (show 1 ≤ finrank ℂ (LinearMap.ker (rightCut h (n+1) r)) from h₂.ge))
  exact ⟨Ψ,hne,LinearMap.mem_ker.mp hΨ,line_start (LinearMap.mem_ker.mp hΨ) h₁.le⟩

end Gate

end
end G10
end QR3
end PU2
