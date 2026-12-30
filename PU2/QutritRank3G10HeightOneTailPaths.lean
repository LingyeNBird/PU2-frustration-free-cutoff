module

public import PU2.QutritRank3G10HeightOneTailEnd

@[expose] public section


/-!
# Forced initial letters for a height-one branch

After two predecessor edges the successor is unique. Consequently
a nonzero word with three split initial letters yields an actual
path. With a single split letter a word must either start at the
branch or at its predecessor, if paths of that length are absent.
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

lemma forced_step {Φ : GS h (n+2)} (hn : Φ ≠ 0) (hx : x ≠ 0)
    (hf : Φ ∈ fiber h (n+2) x) (hu : ¬ Branches h x) :
    ∃ y, y ≠ 0 ∧ tensorVecQ x y ∈ opKerQ h ∧
      ∃ Ψ : GS h (n+1), Ψ ≠ 0 ∧ Ψ ∈ fiber h (n+1) y := by
  obtain ⟨Ψ,hΨ,hm,_⟩ := strip_first hn hx hf
  obtain ⟨y,hy,he⟩ := first_successor hΨ hm
  have hh : succ h x = ray y := line_rank (by unfold Branches at hu; omega) hy he
  exact ⟨y,hy,he,Ψ,hΨ,by rw [hh] at hm; exact hm⟩

lemma forced_path (hb : HeightBound h 1) (ht : Starts (revOp h) 2 x)
    {Φ : GS h (n+1)} (hn : Φ ≠ 0) (hx : x ≠ 0) (hf : Φ ∈ fiber h (n+1) x) :
    Starts h n x := by
  induction n generalizing x with
  | zero => exact starts_zero hx
  | succ n ih =>
    obtain ⟨y,hy,he,Ψ,hΨ,hm⟩ := forced_step hn hx hf (fun hu => hb x hx hu ht)
    exact starts_prepend hx he (ih (earlier_edge hy he 1 (starts_mono (by decide) ht)) hΨ hy hm)

lemma head_branch (hb : HeightBound h 1) (hl : NoPath h (n+3))
    {Φ : GS h (n+3)} (hn : Φ ≠ 0) (hx : x ≠ 0) (hf : Φ ∈ fiber h (n+3) x) :
    Branches h x ∨ ∃ y, y ≠ 0 ∧ tensorVecQ x y ∈ opKerQ h ∧ Branches h y := by
  by_cases hu : Branches h x
  · exact Or.inl hu
  obtain ⟨y,hy,he,Ψ,hΨ,hf'⟩ := forced_step hn hx hf hu
  refine Or.inr ⟨y,hy,he,?_⟩
  by_contra hh
  obtain ⟨v,hv,hv',Ω,hΩ,hf''⟩ := forced_step hΨ hy hf' hh
  have ht := earlier_edge hv hv' 1 (earlier_edge hy he 0 (starts_zero hx))
  obtain ⟨P,_⟩ := starts_prepend hx he (starts_prepend hy hv' (forced_path hb ht hΩ hv hf''))
  exact hl P

lemma split_three (hb : HeightBound h 1) (h₁ : endDim h n r = 1)
    (h₂ : endDim h (n+1) r = 1) (h₃ : endDim h (n+2) r = 1)
    (h₄ : endDim h (n+3) r = 1) : Nonempty (QBranch.Path h (n+4)) := by
  obtain ⟨Φ,hn,he⟩ := top_word h₄
  obtain ⟨x,hx,hf⟩ := head_ray hn (line_start he h₃.le)
  obtain ⟨Ψ,hΨ,hm,he'⟩ := strip_ray hn hx hf he
  obtain ⟨y,hy,hf'⟩ := head_ray hΨ (line_start he' h₂.le)
  have hxy := first_target hΨ hm hf'
  obtain ⟨Ω,hΩ,hm',ho⟩ := strip_ray hΨ hy hf' he'
  obtain ⟨v,hv,hf''⟩ := head_ray hΩ (line_start ho h₁.le)
  have hyv := first_target hΩ hm' hf''
  have ht := earlier_edge hv hyv 1 (earlier_edge hy hxy 0 (starts_zero hx))
  obtain ⟨P,_⟩ := starts_prepend hx hxy (starts_prepend hy hyv (forced_path hb ht hΩ hv hf''))
  exact ⟨P⟩

theorem Stair.height_two (S : Stair h z (n+4) n) (R : Ready h m k (n+4) z)
    (hb : HeightBound h 1) (hf : Few (Zone h)) (H : Probed h (n+3) z)
    (hg : hilb h (n+4) = 2) : False := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := S.end_chain R hf H hg
  obtain ⟨P⟩ := split_three hb h₁ h₂ h₃ h₄
  exact ((R.base.no_path_fourteen R.hp).later R.big) P

lemma first_all {Φ : GS h (n+1)} (he : ∀ w, cut h n w Φ = 0) : Φ = 0 := by
  apply Subtype.ext
  funext t
  have ht := congrFun (head_at Φ (t 0)) (Fin.tail t)
  rw [head_val,he,Submodule.coe_zero,Pi.zero_apply,QEnd.front,Fin.cons_self_tail] at ht
  exact ht.symm

lemma prepend_cut {Φ : GS h (n+1)} (hm : Φ ∈ restrictFirst h (n+1) (succ h x))
    (w : V) :
    cut h (n+1) w (⟨prepend x Φ.val,prepend_mem hm⟩ : GS h (n+2)) = ev w x • Φ := by
  apply Subtype.ext
  funext t
  simp only [cut_apply,prepend_cons,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,ev_apply,Finset.sum_mul,mul_assoc]

lemma cannot_prepend {Φ : GS h (n+1)} (hn : Φ ≠ 0) (he : rightCut h n r Φ = 0)
    (hi : Function.Injective (rightCut h (n+1) r))
    (hf : Φ ∈ fiber h (n+1) x) : ¬ HasPred h x := by
  rintro ⟨y,hy,hyx⟩
  have hm : Φ ∈ restrictFirst h (n+1) (succ h y) := by
    apply mem_first.mpr
    intro t
    obtain ⟨c,hc⟩ := fiber_mem.mp hf t
    rw [← hc]
    exact (succ h y).smul_mem _ hyx
  let Ψ : GS h (n+2) := ⟨_,prepend_mem hm⟩
  have hΨ : Ψ = 0 := by
    apply hi
    rw [map_zero]
    apply first_all
    intro w
    unfold Ψ
    rw [cuts_commute,prepend_cut hm,map_smul,he,smul_zero]
  obtain ⟨w,hw⟩ := test_one hy
  have ht := prepend_cut hm w
  change cut h (n+1) w Ψ = _ at ht
  rw [hΨ,map_zero,hw,one_smul] at ht
  exact hn ht.symm


lemma branch_ray (hp : NoPred h) (ha : a ≠ 0) (hb : Branches h a)
    (hx : x ≠ 0) (hh : Branches h x) : ray x = ray a :=
  ray_of_mem hx (Submodule.mem_span_singleton.mpr (only_one_successor_branch hp ha hb hh))

lemma only_initial (hp : NoPred h) (hb : HeightBound h 1) (hl : NoPath h (n+3))
    (ha : a ≠ 0) (hh : Branches h a) (hv : v ≠ 0) (he : tensorVecQ v a ∈ opKerQ h)
    {Φ : GS h (n+3)} (hn : Φ ≠ 0) (hf : finrank ℂ (fronts Φ) ≤ 1)
    (hk : rightCut h (n+2) r Φ = 0) (hi : Function.Injective (rightCut h (n+3) r)) :
    Φ ∈ fiber h (n+3) v := by
  obtain ⟨x,hx,hf⟩ := head_ray hn hf
  rcases head_branch hb hl hn hx hf with h₁ | ⟨y,hy,hxy,h₂⟩
  · exact (cannot_prepend hn hk hi hf
      ⟨v,hv,ray_edge he rfl (branch_ray hp ha hh hx h₁).symm⟩).elim
  have hxa := ray_edge hxy rfl (branch_ray hp ha hh hy h₂)
  have hr := ray_pred hp hx ha hv hxa he
  rwa [fiber,← hr]

end
end G10
end QR3
end PU2
