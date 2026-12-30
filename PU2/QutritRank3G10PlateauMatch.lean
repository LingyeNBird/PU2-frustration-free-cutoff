module

public import PU2.QutritRank3G10PlateauProjection

@[expose] public section


/-!
# Matching the two rails at a one-dimensional top

The second diagonal has a successor by activity. It must agree
with the penultimate letter of the first rail, since a fresh ray
would be terminal. Its unique successor then forces the first
diagonal ray into the physical support of the top word.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

variable {p r : V} {k : ℕ}

def Positioned {h : TwoQuditOp 3} {n : ℕ} (Φ : GS h (n+3)) (z : V) : Prop :=
  ∀ x, Long h x → ∃ r, Test h (n+1) x r ∧ rightCut h (n+2) r Φ ≠ 0 ∧
    cut h (n+1) z (rightCut h (n+2) r Φ) ∉ backs (rightCut h (n+2) r Φ)

lemma positioned (A : FinCase h) {Φ : GS h (n+3)} (hl : 6 ≤ n)
    (hf : Few (Zone h)) (ha : finrank ℂ (fronts Φ) ≤ 2)
    (hb : 2 ≤ finrank ℂ (backs Φ)) : Often (Positioned Φ) := by
  obtain ⟨s,hs,hm,he⟩ := finite_reps (show Few (Long h) from hf.mono (fun _ _ hh => Or.inl hh))
  have hh (v : V) (hv : v ∈ s) : Often fun z => ∃ r,
      Test h (n+1) v r ∧ rightCut h (n+2) r Φ ≠ 0 ∧
      cut h (n+1) z (rightCut h (n+2) r Φ) ∉ backs (rightCut h (n+2) r Φ) := by
    have hn := (hm v hv).1
    obtain ⟨r,_,_,T,hr,_⟩ := Test.three hf hn (n+1) (tail_open hn hb)
    exact (gap_avoid A hl ha hr |>.mono fun _ hz => ⟨r.val,T,hr,hz⟩)
  apply (Often.finite hs hh).mono
  intro z hz x hx
  obtain ⟨v,hv,hr⟩ := he _ hx.nz hx
  obtain ⟨r,h₁,h₂⟩ := hz _ hv
  exact ⟨_,h₁.change hr.symm,h₂⟩

namespace Stair

variable (S : Stair h z (n+5) n)

lemma follow : ∃ b, (red h z (n+5) (n+4)).col S.E.g b ≠ 0 := by
  by_contra! he
  have hh := red_active (h := h) (z := z) (by omega : n+4 < n+5) S.E.g
    (fun i b => congrFun (he b) i)
  exact zero_ne_one ((DFunLike.congr_fun hh S.E.b).symm.trans S.E.gb)

lemma matching (R : Ready h m k (n+5) z) (hf : Few (Zone h))
    (hg : hilb h (n+5) = 1) (hs : NoSucc h) (H : Probed h (n+3) z) :
    ray S.c = ray S.y := by
  by_contra he
  have ht := (earlier_edge S.right.nd S.right.cd).different R.base S.right.nc
  have G := S.gate H (Or.inr rfl) he ht R.end_two.2
  obtain ⟨b,hb⟩ := S.follow
  exact G.must_stop R hf hg hs ⟨_,hb,S.fourth.end_column (red_join _ _ _ _) b⟩

lemma follows (hcy : ray S.c = ray S.y) : tensorVecQ S.y S.x ∈ opKerQ h := by
  rw [← mem_succ,← succ_ray_eq h hcy]
  exact S.left.cd

lemma terminal (R : Ready h m k (n+5) z) (hf : Few (Zone h))
    (hg : hilb h (n+5) = 1) (hs : NoSucc h) (H : Probed h (n+3) z) :
    Gate h z (n+2) S.x ∧ ¬ HasSucc h S.x ∧ ray S.y ≠ ray S.x := by
  have hy := earlier_edge S.left.nd (S.follows (S.matching R hf hg hs H))
  have hc := (earlier_edge S.left.nd S.left.cd).different R.base S.left.nc
  have hv := ((earlier_edge S.right.nd S.right.cd).trans hy).different R.base S.right.nc
  have G := S.gate H (Or.inl rfl) hc hv R.end_two.2
  exact ⟨G,G.must_stop R hf hg hs,hy.different R.base S.right.nd⟩

lemma column_line (hs : NoSucc h) (hcy : ray S.c = ray S.y)
    (b : state h z (n+5) (n+5)) :
    (red h z (n+5) (n+4)).col S.E.g b ∈ ray S.x := by
  rw [ray,← line_rank (hs S.y S.right.nd) S.left.nd
    (show S.x ∈ succ h S.y from S.follows hcy)]
  exact S.fourth.end_column (red_join _ _ _ _) b


lemma preserves (hs : NoSucc h) (hcy : ray S.c = ray S.y) (hg : hilb h (n+5) = 1)
    {Φ : GS h (n+5)} (hn : Φ ≠ 0) (hw : rightCut h (n+4) w Φ = 0) : ev w S.x = 0 := by
  obtain ⟨b,hb⟩ := S.follow
  obtain ⟨U,hU⟩ := project_surj _ _ _ b.val
  have hline := line_rank (S := ⊤) ((finrank_top ℂ _).le.trans hg.le) hn Submodule.mem_top
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hline ▸ (Submodule.mem_top : U ∈ (⊤ : Submodule ℂ _)))
  have he : (red h z (n+5) (n+4)).eval w b = 0 := by
    apply Subtype.ext
    rw [red,Band.trim_eval,← hU,eval_project,map_smul,hw,smul_zero,map_zero]
    rfl
  have hh := (red h z (n+5) (n+4)).col_eval S.E.g b w
  rw [he,map_zero] at hh
  obtain ⟨d,hd⟩ := scalar_of_ray (ray_of_mem hb (S.column_line hs hcy b))
  rw [← hd,map_smul,← hh,smul_zero]

lemma through_end (hs : NoSucc h) (hcy : ray S.c = ray S.y) (hr : ev r S.x = 0)
    (Φ : GS h (n+5)) : (rho h z (n+3)).eval r
      (project h (n+4) z (rightCut h (n+4) r Φ)) = 0 := by
  let b : state h z (n+5) (n+5) := ⟨project _ _ _ Φ,by rw [state_last le_rfl]; trivial⟩
  let a := (red h z (n+5) (n+4)).eval r b
  have ha : S.E.g a = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (S.column_line hs hcy b)
    unfold a
    rw [Band.col_eval,← hc,map_smul,hr,smul_zero]
  have hd : (red h z (n+5) (n+3)).eval r a = 0 := by
    have hd := S.E.expand a
    rw [ha,zero_smul,add_zero] at hd
    rw [← hd,map_smul,S.fourth.first.eval_eq,hr,zero_smul,smul_zero]
  have he := congrArg Subtype.val hd
  simp only [a,red,Band.trim_eval,b,eval_project,Submodule.coe_zero] at he
  exact he

lemma survives (hy : ray S.y ≠ ray S.x) (T : Test h (n+3) S.x r) :
    (rho h z (n+3)).eval r ≠ 0 := by
  intro he
  apply T.guard _ S.right.nd (Or.inl S.right.long) hy
  rw [← S.fourth.snd,← Band.col_eval,red_zero (N := n+5) he,LinearMap.zero_apply,map_zero]

end Stair

/-- The data needed to start the backward insertion. -/
structure Seed {h : TwoQuditOp 3} {n : ℕ} (Φ : GS h (n+2)) (p r : V) : Prop where
  nz : p ≠ 0
  stop : ¬ HasSucc h p
  kills : ev r p = 0
  visible : ∀ w, rightCut h (n+1) w Φ = 0 → ev w p = 0
  active : rightCut h (n+1) r Φ ≠ 0
  last : EndsOn (rightCut h (n+1) r Φ) p

theorem Stair.seed (S : Stair h z (n+5) n) (R : Ready h m k (n+5) z) (hf : Few (Zone h))
    (hg : hilb h (n+5) = 1) (hs : NoSucc h) (H : Probed h (n+3) z)
    {Φ : GS h (n+5)} (hn : Φ ≠ 0) (hp : Positioned Φ z) : ∃ r, Seed Φ S.x r := by
  obtain ⟨r,T,hr,ha⟩ := hp _ S.left.long
  obtain ⟨G,hx,hy⟩ := S.terminal R hf hg hs H
  have hc := S.matching R hf hg hs H
  have hk := G.projected_end R hf hg hs hn rfl T.zero ha (S.survives hy T) (S.through_end hs hc T.zero Φ)
  have ht := line_start hk (G.one R hf hg T).1.le
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := head_gives_end hs hr ht
  obtain ⟨c,hc'⟩ := scalar_of_ray (T.unique_value hv (starts_mono (by omega) h₁) (h₃ _ hk)).symm
  refine ⟨r,S.left.nd,hx,T.zero,fun _ hw => S.preserves hs hc hg hn hw,hr,?_⟩
  intro w hw
  apply h₂
  rw [← hc',map_smul,hw,smul_zero]

end
end G10
end QR3
end PU2
