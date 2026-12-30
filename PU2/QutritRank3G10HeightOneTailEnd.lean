module

public import PU2.QutritRank3G10HeightOneTailRank

@[expose] public section


/-!
# Triangular tails at height one

A full square at the end forces its predecessor to have two states.
The predecessor cannot itself be full, since a twist would give
successor uniqueness. Its second diagonal must branch, although two
edges end there. This is excluded by the height bound.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

variable {k N : ℕ} {p r : V}

namespace Ready

lemma height_thin (R : Ready h m k N z) (hb : HeightBound h 1) (hn : ¬ NoSucc h)
    (h₁ : k < n) (h₂ : n+4 ≤ N) (hf : size h z N (n+3) = 2)
    (hg : size h z N (n+4) = 2) : (red h z N (n+3)).Thin := by
  by_contra ht
  have ho := R.order
  have H := red_join h z N (n+2)
  have ha := red_active (h := h) (z := z) (by omega : n+2 < N)
  have hd := R.det (by omega : m ≤ n+2)
  have hq := R.det (by omega : m ≤ n+3)
  have he : size h z N (n+2) = 2 :=
    le_antisymm (H.full_previous R.hp R.base ha hq hf hg ht) (R.lower (by omega) (by omega))
  have hh : (red h z N (n+2)).Thin := by
    by_contra hh
    obtain ⟨D⟩ := Duo.exists_of_rank (E := ↥(state h z N (n+2))) he
    obtain ⟨L,e,hp⟩ := hd.full_frame D hh hf
    obtain ⟨B,f,hu⟩ := hq.full_frame L ht hg
    exact hn ((of_sym H hp hu).twist.noSucc R.hp)
  obtain ⟨D,L,x,y,T⟩ := Band.tri_of_thin ha he hf hh
  obtain ⟨B,f,hu⟩ := hq.full_frame L ht hg
  have hbr := H.forced_branch hu T
  obtain ⟨C,u,v,J,_,hvy⟩ := T.backward (red_join _ _ _ (n+1)) R.hp (R.det (by omega))
    (red_active (by omega)) (R.lower (by omega) (by omega))
  obtain ⟨_,_,w,U,_,hwv⟩ := J.backward (red_join _ _ _ n) R.hp (R.det (by omega))
    (red_active (by omega)) (R.lower h₁ (by omega))
  exact hb y T.ny hbr (earlier_edge T.ny hvy 1 (earlier_edge J.ny hwv 0 (starts_zero U.ny)))

theorem height_stair (R : Ready h m k N z) (hb : HeightBound h 1) (hn : ¬ NoSucc h)
    (h₁ : k < n) (h₂ : n+4 ≤ N) (hf : size h z N (n+3) = 2)
    (hg : size h z N (n+4) = 2) : Nonempty (Stair h z N n) :=
  Stair.make R h₁ h₂ hf hg (R.height_thin hb hn h₁ h₂ hf hg)

end Ready

lemma gate_previous (R : Ready h m k N z) (hl : k < n)
    (hs : state h z N (n+1) = ⊤) (hi : Function.Injective ((red h z N n).eval r)) :
    endDim h n r = endDim h (n+1) r := by
  have ho := R.order
  exact end_lift_eq (by omega) (D_vanish_of_le h R.start (by omega) R.cut_zero) (raw_inj hs hi)

theorem Stair.end_chain (S : Stair h z (n+4) n) (R : Ready h m k (n+4) z)
    (hf : Few (Zone h)) (H : Probed h (n+3) z) (hg : hilb h (n+4) = 2) :
    ∃ r, endDim h n r = 1 ∧ endDim h (n+1) r = 1 ∧
      endDim h (n+2) r = 1 ∧ endDim h (n+3) r = 1 := by
  obtain ⟨p,G,hx,hy⟩ := S.two_gate R H
  obtain ⟨r,T,_⟩ := G.probe p G.long
  obtain ⟨h₁,h₂⟩ := G.two R hf hg T
  obtain ⟨h₃,h₄,_⟩ := S.prev hx hy T
  have hs := R.space
  have he := (gate_previous R (by omega : k < n+1) R.end_two.2 h₄).trans h₁
  exact ⟨r,(gate_previous R (by omega : k < n) (R.end_three hg).2 h₃).trans he,he,h₁,h₂⟩


lemma start_ne {Φ : GS h (n+1)} (hn : Φ ≠ 0) : ∃ t, letter Φ.val t ≠ 0 := by
  obtain ⟨s,hs⟩ := exists_nonzero_config (show Φ.val ≠ 0 from fun he => hn (Subtype.ext he))
  refine ⟨Fin.tail s,fun he => hs ?_⟩
  have ht : Φ.val (Fin.cons (s 0) (Fin.tail s)) = 0 := congrFun he (s 0)
  rwa [Fin.cons_self_tail] at ht

lemma head_ray {Φ : GS h (n+1)} (hn : Φ ≠ 0) (hl : finrank ℂ (fronts Φ) ≤ 1) :
    ∃ x, x ≠ 0 ∧ Φ ∈ fiber h (n+1) x := by
  have ht := LinearMap.finrank_range_add_finrank_ker (headCut Φ)
  rw [finrank_fin_fun] at ht
  unfold fronts at hl
  obtain ⟨r,s,hr,hs,hi⟩ := two_of_rank (by omega : 2 ≤ finrank ℂ (LinearMap.ker (headCut Φ)))
  have hh (v : V) (hv : v ∈ LinearMap.ker (headCut Φ)) (t) : ev v (letter Φ.val t) = 0 :=
    (mem_D_iff _ _ _ _).mp hv t
  obtain ⟨t,ht'⟩ := start_ne hn
  exact ⟨_,ht',mem_first.mpr fun u => two_cuts_line ht' (hh r hr t) (hh s hs t)
    hi (hh r hr u) (hh s hs u)⟩

lemma strip_first {Φ : GS h (n+2)} (hn : Φ ≠ 0) (hx : x ≠ 0)
    (hf : Φ ∈ fiber h (n+2) x) :
    ∃ Ψ : GS h (n+1), Ψ ≠ 0 ∧ Ψ ∈ restrictFirst h (n+1) (succ h x) ∧
      prepend x Ψ.val = Φ.val ∧ ∀ w, cut h (n+1) w Φ = ev w x • Ψ := by
  obtain ⟨Ψ,hm,he⟩ := split_succ hx hf
  refine ⟨Ψ,?_,hm,he,?_⟩
  · intro h₀
    apply hn
    apply Subtype.ext
    rw [← he,h₀]
    funext t
    simp [prepend]
  intro w
  apply Subtype.ext
  funext t
  simp only [cut_apply,← he,prepend_cons,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,ev_apply,Finset.sum_mul,mul_assoc]

lemma strip_ray {Φ : GS h (n+2)} (hn : Φ ≠ 0) (hx : x ≠ 0)
    (hf : Φ ∈ fiber h (n+2) x) (hr : rightCut h (n+1) r Φ = 0) :
    ∃ Ψ : GS h (n+1), Ψ ≠ 0 ∧ Ψ ∈ restrictFirst h (n+1) (succ h x) ∧
      rightCut h n r Ψ = 0 := by
  obtain ⟨Ψ,hΨ,hm,_,he⟩ := strip_first hn hx hf
  obtain ⟨a,ha⟩ := test_one hx
  have ht := cuts_commute Φ a r
  rw [hr,map_zero,he,ha,one_smul] at ht
  exact ⟨Ψ,hΨ,hm,ht.symm⟩

lemma first_successor {Φ : GS h (n+1)} (hn : Φ ≠ 0)
    (hh : Φ ∈ restrictFirst h (n+1) (succ h x)) : HasSucc h x := by
  obtain ⟨t,ht⟩ := start_ne hn
  exact ⟨_,ht,mem_first.mp hh t⟩

lemma first_target {Φ : GS h (n+1)} (hn : Φ ≠ 0)
    (hh : Φ ∈ restrictFirst h (n+1) (succ h x)) (hf : Φ ∈ fiber h (n+1) y) :
    tensorVecQ x y ∈ opKerQ h := by
  obtain ⟨t,ht⟩ := start_ne hn
  exact ray_edge (mem_first.mp hh t) rfl (ray_of_mem ht (mem_first.mp hf t))

end
end G10
end QR3
end PU2
