module

public import PU2.QutritRank3G10PlateauMatch

@[expose] public section


/-!
# Insertion along a forced product path

An insertion at the last bond has a right component outside the
span of the current letter and its successors. This exclusion is
preserved as one moves the insertion one place to the left. No
global choice of scalings of the path is required.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

variable {p q r s d e : V}

def tip (A : GS h (n+1)) (t : Fin n → Fin 3) : V := fun i => A.val (Fin.snoc t i)

lemma tip_apply (A : GS h (n+1)) (t : Fin n → Fin 3) (i : Fin 3) :
    tip A t i = A.val (Fin.snoc t i) := rfl

lemma tip_ev (A : GS h (n+1)) (t : Fin n → Fin 3) (s : V) :
    ev s (tip A t) = (rightCut h n s A).val t := by
  rw [rightCut_eval]
  rfl

lemma tip_ne {A : GS h (n+1)} (hn : A ≠ 0) : ∃ t, tip A t ≠ 0 := by
  obtain ⟨s,hs⟩ := exists_nonzero_config (show A.val ≠ 0 from fun he => hn (Subtype.ext he))
  exact ⟨Fin.init s,fun he => hs (by
    have ht := congrFun he (s (Fin.last n))
    rwa [tip_apply,Fin.snoc_init_self] at ht)⟩

lemma tip_ends {A : GS h (n+1)} (he : ∀ t, tip A t ∈ ray p) : EndsOn A p := by
  intro w hw
  apply Subtype.ext
  funext t
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (he t)
  rw [← tip_ev,← hc,map_smul,hw,smul_zero]
  rfl

lemma test_one (hp : p ≠ 0) : ∃ s, ev s p = 1 := by
  obtain ⟨f,hf⟩ := unit_dual hp
  exact ⟨represent f,(ev_represent _ _).trans hf⟩

lemma EndsOn.tip_eq {A : GS h (n+1)} (H : EndsOn A p) (he : ev s p = 1)
    (t : Fin n → Fin 3) : tip A t = (rightCut h n s A).val t • p :=
  funext fun i => H.value he i t

lemma EndsOn.pre {A : GS h (n+2)} (H : EndsOn A p) (he : ev s p = 1)
    (t : Fin n → Fin 3) : tip (rightCut h (n+1) s A) t ∈ pred h p := by
  have hh : lastPair A.val t = tensorVecQ (tip (rightCut h (n+1) s A) t) p :=
    funext fun i => H.value he i.2 (Fin.snoc t i.1)
  rw [mem_pred,← hh]
  exact lastPair_mem A.property t

def Insertion (h : TwoQuditOp 3) (n : ℕ) (p : V) : Prop :=
  p ≠ 0 ∧ ∃ (A B : GS h (n+1)) (d : V), A ≠ 0 ∧ EndsOn A p ∧
    d ∉ ray p ⊔ succ h p ∧
    ∀ t, tensorVecQ (tip A t) d + tensorVecQ (tip B t) p ∈ opKerQ h

namespace Seed
variable {Φ : GS h (n+2)} (H : Seed Φ p r)
include H

lemma expand (hb : finrank ℂ (backs Φ) = 2) (hs : ev s p = 1) :
    ∃ d, ev r d = 1 ∧ ∀ w, tailCut Φ w =
      ev w d • tailCut Φ r + ev w p • tailCut Φ s := by
  have hh : tailCut Φ s ∉ Submodule.span ℂ {tailCut Φ r} := by
    intro he
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    have ht := H.visible (s - c • r) (by rw [← tail_val,map_sub,map_smul,hc,sub_self])
    rw [ev_comm,map_sub,map_smul,ev_comm p s,ev_comm p r,hs,H.kills,smul_zero,sub_zero] at ht
    exact one_ne_zero ht
  have hi := pair_of_outside (show tailCut Φ r ≠ 0 from H.active) hh
  obtain ⟨f,_,hf,hf',_⟩ := two_duals hi
  let d := represent (f.comp (tailCut Φ))
  have hd (w : V) : ev w d = f (tailCut Φ w) := (ev_comm _ _).trans (ev_represent _ _)
  refine ⟨d,(hd _).trans hf,?_⟩
  intro w
  obtain ⟨a,b,he⟩ := mix_of_mem hi hb (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    (LinearMap.mem_range_self (tailCut Φ) w)
  have ht := H.visible (w - (a • r + b • s))
    (by rw [← tail_val,map_sub,map_add,map_smul,map_smul,he,sub_self])
  rw [ev_comm,map_sub,map_add,map_smul,map_smul,ev_comm p r,ev_comm p s,H.kills,hs,
    smul_zero,zero_add,smul_eq_mul,mul_one,ev_comm p w,sub_eq_zero] at ht
  rw [ht,hd,he,map_add,map_smul,map_smul,hf,hf',smul_zero,add_zero,smul_eq_mul,mul_one]

lemma insertion (hb : finrank ℂ (backs Φ) = 2) : Insertion h n p := by
  obtain ⟨s,hs⟩ := test_one H.nz
  obtain ⟨d,hd,he⟩ := H.expand hb hs
  refine ⟨H.nz,tailCut Φ r,tailCut Φ s,d,H.active,H.last,?_,?_⟩
  · rintro hh
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hh
    have hv' : v = 0 := Classical.byContradiction fun hn => H.stop ⟨_,hn,hv⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [hv',add_zero,map_smul,H.kills,smul_zero] at hd
    exact zero_ne_one hd
  intro t
  have hh : lastPair Φ.val t =
      tensorVecQ (tip (tailCut Φ r) t) d + tensorVecQ (tip (tailCut Φ s) t) p := by
    funext i
    change Φ.val (Fin.snoc (Fin.snoc t i.1) i.2) =
      _ * d i.2 + _ * p i.2
    rw [← end_entry,he,unit_eval,unit_eval,Submodule.coe_add,Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    rw [mul_comm (d _),mul_comm (p _)]
    rfl
  rw [← hh]
  exact lastPair_mem Φ.property t

end Seed

namespace Insertion

lemma move (hd : d ∉ ray p ⊔ succ h p)
    (he : tensorVecQ p d + tensorVecQ e p ∈ opKerQ h) :
    e ∉ ray p ⊔ pred h p := by
  intro hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have ht : d + a • p ∈ succ h p := by
    rw [mem_succ,tensor_add_right,tensor_scale_right]
    rw [tensor_add_left,tensor_scale_left,← add_assoc] at he
    exact ((opKerQ h).add_mem_iff_left hw).mp he
  apply hd
  rw [sup_comm]
  exact Submodule.mem_sup.mpr ⟨_,ht,_,(ray p).neg_mem ((ray p).smul_mem a (ray_mem p)),
    add_neg_cancel_right d (a • p)⟩

lemma local_step {A B : GS h (n+1)} (hn : A ≠ 0) (ha : EndsOn A p) (hs : ev s p = 1)
    (he : ∀ t, tensorVecQ (tip A t) d + tensorVecQ (tip B t) p ∈ opKerQ h) :
    ∃ e, tensorVecQ p d + tensorVecQ e p ∈ opKerQ h ∧
      ∀ t, tip B t - (rightCut h n s A).val t • e ∈ pred h p := by
  obtain ⟨t,ht⟩ := exists_nonzero_config
    (show (rightCut h n s A).val ≠ 0 from fun he => ha.ne hn hs (Subtype.ext he))
  let a := (rightCut h n s A).val
  let e := (a t)⁻¹ • tip B t
  have hm (u) : a u • tensorVecQ p d + tensorVecQ (tip B u) p ∈ opKerQ h := by
    have hh := he u
    rwa [ha.tip_eq hs,tensor_scale_left] at hh
  have hb : tensorVecQ p d + tensorVecQ e p ∈ opKerQ h := by
    have hh := (opKerQ h).smul_mem (a t)⁻¹ (hm t)
    rw [smul_add,inv_smul_smul₀ (show a t ≠ 0 from ht)] at hh
    unfold e
    rwa [tensor_scale_left]
  refine ⟨e,hb,?_⟩
  intro u
  have hh := (opKerQ h).sub_mem (hm u) ((opKerQ h).smul_mem (a u) hb)
  rw [smul_add,add_sub_add_left_eq_sub] at hh
  rwa [mem_pred,tensor_sub_left,tensor_scale_left]

lemma descend (H : Insertion h (n+1) p) (hp : NoPred h) (hs : NoSucc h) :
    ∃ q, Insertion h n q ∧ tensorVecQ q p ∈ opKerQ h := by
  obtain ⟨hn,A,B,d,hA,ha,hd,he⟩ := H
  obtain ⟨s,hs'⟩ := test_one hn
  obtain ⟨e,hk,hh⟩ := local_step hA ha hs' he
  let U := rightCut h (n+1) s A
  have hU : U ≠ 0 := ha.ne hA hs'
  obtain ⟨t,ht⟩ := tip_ne hU
  let q := tip U t
  have hq : q ∈ pred h p := ha.pre hs' t
  have hl : pred h p = ray q := line_rank (hp _ hn) ht hq
  have hl' : succ h q = ray p := line_rank (hs _ ht) hn hq
  have hc := move hd hk
  rw [hl,sup_comm] at hc
  have hi := pair_of_outside ht
    (show e ∉ ray q from fun hv => hc (Submodule.mem_sup_left hv))
  obtain ⟨f,_,hf,hf',_⟩ := two_duals hi
  let r := represent f
  let W := rightCut h (n+1) r B
  have eq (u) : tip B u = U.val u • e + W.val u • q := by
    have hh' := hh u
    rw [hl] at hh'
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh'
    have he' := (eq_add_of_sub_eq' hc.symm)
    have hw : W.val u = c := by
      change (rightCut h (n+1) r B).val u = c
      rw [← tip_ev,ev_represent,he',map_add,map_smul,map_smul,hf,hf',smul_zero,zero_add,
        smul_eq_mul,mul_one]
    rw [hw]
    exact he'
  refine ⟨q,⟨ht,U,W,e,hU,tip_ends (fun u => hl ▸ ha.pre hs' u),by rwa [hl'],?_⟩,hq⟩
  intro u
  have hi' : lastPair B.val u = tensorVecQ (tip U u) e + tensorVecQ (tip W u) q := by
    funext i
    exact congrFun (eq (Fin.snoc u i.1)) i.2
  rw [← hi']
  exact lastPair_mem B.property u

end Insertion

end
end G10
end QR3
end PU2
