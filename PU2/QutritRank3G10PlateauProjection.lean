module

public import PU2.QutritRank3G10PlateauGate

@[expose] public section


/-!
# Projecting the final two cuts

A split first letter yields a pure path by successor uniqueness.
A last test then identifies its final ray. To recover a singular
column upstairs, choose the first cut to keep the first slice of a
specified nonzero last contraction outside its own last slice span.
This is possible by the nested support test. It avoids choosing the
same triangular basis at different first cuts.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QEnd
variable {p r s : V} {k : ℕ}

def EndsOn (Φ : GS h (n+1)) (p : V) : Prop :=
  ∀ w, ev w p = 0 → rightCut h n w Φ = 0

lemma end_entry (Φ : GS h (n+1)) (i : Fin 3) (t : Fin n → Fin 3) :
    (tailCut Φ (unitV i)).val t = Φ.val (Fin.snoc t i) := by
  rw [tail_at]
  rfl

lemma EndsOn.project {Φ : GS h (n+1)} (H : EndsOn Φ p)
    (he : ev r p = 1) (w : V) :
    tailCut Φ w = ev w p • tailCut Φ r := by
  have hh := H (w - ev w p • r) (by
    rw [ev_comm,map_sub,map_smul,ev_comm p w,ev_comm p r,he,smul_eq_mul,mul_one,sub_self])
  rw [← tail_val,map_sub,map_smul,sub_eq_zero] at hh
  exact hh

lemma EndsOn.value {Φ : GS h (n+1)} (H : EndsOn Φ p)
    (he : ev r p = 1) (i : Fin 3) (t : Fin n → Fin 3) :
    Φ.val (Fin.snoc t i) = (rightCut h n r Φ).val t * p i := by
  rw [← end_entry,H.project he,unit_eval,mul_comm]
  rfl

lemma EndsOn.ne {Φ : GS h (n+1)} (H : EndsOn Φ p) (hn : Φ ≠ 0)
    (he : ev r p = 1) : rightCut h n r Φ ≠ 0 := by
  intro hh
  apply hn
  apply Subtype.ext
  funext t
  have hx := H.value he (t (Fin.last n)) (Fin.init t)
  rwa [Fin.snoc_init_self,hh,Submodule.coe_zero,Pi.zero_apply,zero_mul] at hx

lemma head_gives_end (hs : NoSucc h) {Φ : GS h (n+1)} (hn : Φ ≠ 0)
    (hl : finrank ℂ (fronts Φ) ≤ 1) :
    ∃ v, v ≠ 0 ∧ Starts (revOp h) n v ∧ EndsOn Φ v ∧
      ∀ r, rightCut h n r Φ = 0 → ev r v = 0 := by
  rw [head_rank] at hl
  let Ψ := mirror h (n+1) Φ
  have hΨ : Ψ ≠ 0 := (mirror _ _).map_ne_zero_iff.mpr hn
  obtain ⟨s,hs'⟩ := exists_nonzero_config (show Ψ.val ≠ 0 from fun he => hΨ (Subtype.ext he))
  have hb : finrank ℂ (B Ψ.val) ≤ 1 := (rank_back_rev Φ.val).trans hl
  have hp := (noPred_rev h).mpr hs
  let v := site Ψ.val 0 s
  refine ⟨v,site_ne hs' _,⟨pathOfSplit hp Ψ.property hs' hb,rfl⟩,?_,?_⟩
  · intro w hw
    apply (mirror h n).injective
    rw [map_zero,mirror_tail]
    change cut _ _ w Ψ = 0
    apply Subtype.ext
    funext t
    obtain ⟨c,hc⟩ := all_directed hp Ψ.property hs' hb 0 (Fin.cons 0 t)
    have he : site Ψ.val 0 (Fin.cons 0 t) = letter Ψ.val t := by
      funext i
      change Ψ.val (Function.update (Fin.cons 0 t) 0 i) = Ψ.val (Fin.cons i t)
      apply congrArg Ψ.val
      funext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro k
        simp
    change ev w (letter Ψ.val t) = 0
    rw [← he,← hc,map_smul,show ev w (site Ψ.val 0 s) = 0 from hw,smul_zero]
  · intro r hr
    apply site_zero_mem (ψ := Ψ)
    rw [D_succ,LinearMap.mem_ker]
    exact (mirror_tail Φ r).symm.trans ((congrArg _ hr).trans (map_zero _))

lemma gap_avoid (A : FinCase h) (hl : 6 ≤ n) {Φ : GS h (n+3)}
    (hd : finrank ℂ (fronts Φ) ≤ 2) {r : V} (hr : rightCut h (n+2) r Φ ≠ 0) :
    Often fun z => cut h (n+1) z (rightCut h (n+2) r Φ) ∉ backs (rightCut h (n+2) r Φ) := by
  apply AvoidSubspace (T := headCut _)
  intro he
  apply nested_small A hl hr he
  have hm : fronts (rightCut h (n+2) r Φ) ≤ (fronts Φ).map (rightCut h (n+1) r) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,(cuts_commute Φ x r).symm⟩
  exact (Submodule.finrank_mono hm).trans ((Submodule.finrank_map_le _ _).trans hd)

lemma Gate.end_gate (G : Gate h z n p) (R : Ready h m k (n+3) z) (hf : Few (Zone h))
    (hg : hilb h (n+3) = 1) (hs : NoSucc h) :
    ∃ Ψ : GS h (n+2), Ψ ≠ 0 ∧ Starts (revOp h) (n+1) p ∧ EndsOn Ψ p := by
  obtain ⟨r,T,_⟩ := G.probe p G.long
  obtain ⟨Ψ,hΨ,he,hr⟩ := G.split R hf hg T
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := head_gives_end hs hΨ hr
  have hbig := R.big
  have hh := T.unique_value hv (starts_mono (by omega) h₁) (h₃ _ he)
  refine ⟨Ψ,hΨ,starts_ray G.long.nz hh h₁,?_⟩
  intro w hw
  apply h₂
  obtain ⟨c,hc⟩ := scalar_of_ray hh.symm
  rw [← hc,map_smul,hw,smul_zero]

lemma Gate.must_stop (G : Gate h z n p) (R : Ready h m k (n+3) z) (hf : Few (Zone h))
    (hg : hilb h (n+3) = 1) (hs : NoSucc h) : ¬ HasSucc h p := by
  obtain ⟨_,_,ht,_⟩ := G.end_gate R hf hg hs
  rintro ⟨x,hx,he⟩
  obtain ⟨q,_⟩ := starts_prepend hx ((edge_rev _ _ _).mpr he) ht
  exact ((R.base.reverse.no_path_fourteen ((noPred_rev h).mpr hs)).later R.big) q

/-- If the singular step has nullity one, a representative modulo
the first cut can be taken in the last kernel. -/
lemma Gate.lift_back (G : Gate h z n p) (R : Ready h m k (n+3) z) (hf : Few (Zone h))
    (hg : hilb h (n+3) = 1) (hs : NoSucc h)
    (hr : ev r p = 0) (he : (rho h z (n+1)).eval r ≠ 0)
    {Ω : GS h (n+2)} (hΩ : (rho h z (n+1)).eval r (project h (n+2) z Ω) = 0) :
    ∃ U : GS h (n+3), rightCut h (n+1) r Ω = cut h (n+1) z (rightCut h (n+2) r U) := by
  obtain ⟨Ψ,hΨ,_,hp⟩ := G.end_gate R hf hg hs
  have hl := R.space
  have ho := R.order
  have hz := D_vanish_of_le h R.start (by omega : m ≤ n+2) R.cut_zero
  have ht := LinearMap.finrank_range_add_finrank_ker ((rho h z (n+1)).eval r)
  have hi := Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp he)
  rw [← diff_eq (by omega) hz,show diff h (n+2) = 2 from R.toRun.one_back] at ht
  have hn : project h (n+2) z Ψ ≠ 0 := by
    intro h₀
    obtain ⟨U,rfl⟩ := (project_zero _ _ _ _).mp h₀
    have hU : U ≠ 0 := fun hu => hΨ (by rw [hu,map_zero])
    have hb := tail_two R.hp ((R.base.no_path_fourteen R.hp).later R.big) hU
    have hx' (v : V) (hv : ev v p = 0) : rightCut h (n+2) v U = 0 :=
      (LinearMap.ker_eq_bot.mp hz) (((cuts_commute U z v).trans (hp v hv)).trans (map_zero _).symm)
    obtain ⟨y,s,hy,hs',hys⟩ := two_of_rank (plane_dim G.long.nz).ge
    have hy' := hx' y ((ev_comm _ _).trans (LinearMap.mem_ker.mp hy))
    have hs'' := hx' s ((ev_comm _ _).trans (LinearMap.mem_ker.mp hs'))
    exact (by decide : ¬ 2 ≤ 1) (hb.trans (tail_line hys hy' hs''))
  have hk : project h (n+2) z Ψ ∈ LinearMap.ker ((rho h z (n+1)).eval r) :=
    LinearMap.mem_ker.mpr (by rw [eval_project,hp r hr,map_zero])
  have hle : finrank ℂ (LinearMap.ker ((rho h z (n+1)).eval r)) ≤ 1 := by omega
  have hu := line_rank hle hn hk
  have hm := LinearMap.mem_ker.mpr hΩ
  rw [hu] at hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨U,hU⟩ := (project_zero h (n+2) z (Ω-c • Ψ)).mp
    (by rw [map_sub,map_smul,hc,sub_self])
  exact ⟨U,by rw [cuts_commute,hU,map_sub,map_smul,hp _ hr,smul_zero,sub_zero]⟩


lemma Gate.projected_end (G : Gate h z n p) (R : Ready h m k (n+3) z)
    (hf : Few (Zone h)) (hg : hilb h (n+3) = 1) (hs : NoSucc h)
    {Φ : GS h (n+3)} (hn : Φ ≠ 0) {Ω : GS h (n+2)} (heq : Ω = rightCut h (n+2) r Φ)
    (hr : ev r p = 0) (ha : cut h (n+1) z Ω ∉ backs Ω)
    (he : (rho h z (n+1)).eval r ≠ 0)
    (hk : (rho h z (n+1)).eval r (project h (n+2) z Ω) = 0) :
    rightCut h (n+1) r Ω = 0 := by
  obtain ⟨U,hU⟩ := G.lift_back R hf hg hs hr he hk
  have hline := line_rank (S := ⊤) ((finrank_top ℂ _).le.trans hg.le) hn (Submodule.mem_top)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hline ▸ (Submodule.mem_top : U ∈ (⊤ : Submodule ℂ _)))
  rw [map_smul,← heq,map_smul] at hU
  by_cases hc : c = 0
  · rwa [hc,zero_smul] at hU
  exfalso
  apply ha
  have hmem : rightCut h (n+1) r Ω ∈ backs Ω := ⟨r,rfl⟩
  rw [hU] at hmem
  exact (Submodule.smul_mem_iff _ hc).mp hmem

end
end G10
end QR3
end PU2
