module

public import PU2.QutritRank3G10PlateauCommon

@[expose] public section


/-!
# Excluding the two-dimensional plateau

An insertion would give a long path all of whose internal points
admit common-kernel relations. Counting consecutive internal points
leaves space for at most eight such pairs. This handles a line at
the top. For a plane at the top a single tested diagonal already
forces a split initial letter.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

variable {p r : V} {k N : ℕ}

lemma Insertion.path (H : Insertion h n p) (hp : NoPred h) (hs : NoSucc h) :
    ∃ P : QBranch.Path (revOp h) (n+1), P.v 0 = p ∧
      ∀ i, ∃ m, Insertion h m (P.v i) := by
  induction n generalizing p with
  | zero =>
    obtain ⟨P,hP⟩ := starts_zero H.1
    exact ⟨P,hP,fun i => ⟨0,by rw [Fin.eq_zero i,hP]; exact H⟩⟩
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := H.descend hp hs
    obtain ⟨P,hP,hP'⟩ := ih hq
    have hh : tensorVecQ p (P.v 0) ∈ opKerQ (revOp h) := by
      rw [hP,edge_rev]
      exact he
    refine ⟨P.prepend H.1 hh,by simp [QBranch.Path.prepend],?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · exact ⟨n+1,by simpa [QBranch.Path.prepend] using H⟩
    intro j
    simpa [QBranch.Path.prepend] using hP' j

lemma common_count (A : Square h z) (hp : NoPred h) :
    Bound (fun v => Common h v ∧ Next h (Common h) v) 8 := by
  have ho := common_off A hp
  have hb := A.two_targets (simple_of_no_pred hp z) A.nz
  apply ((ho.union (ho.from_targets hp)).union (hb.from_targets hp)).mono
  rintro p hn ⟨hc,q,hq,hq',he⟩
  by_cases hz : ev z p = 0
  · by_cases hw : ev z q = 0
    · exact Or.inr ⟨q,hq,⟨hw,p,hn,hz,he⟩,he⟩
    exact Or.inl (Or.inr ⟨q,hq,⟨hq',hw⟩,he⟩)
  exact Or.inl (Or.inl ⟨hc,hz⟩)

theorem no_insertion (A : Square h z) (hp : NoPred h) (hs : NoSucc h) (hl : 11 ≤ n)
    (H : Insertion h n p) : False := by
  obtain ⟨P,_,he⟩ := H.path hp hs
  have hh (i : Fin (n+1)) (hi : 0 < i.val) (hl' : i.val+1 < n+1) :
      Common (revOp h) (P.v i) := by
    obtain ⟨m,hm⟩ := he i
    have ht := path_mid P i hi hl'
    exact (hm.common A.base ⟨(hasPred_rev _ _).mp ht.2,(hasSucc_rev _ _).mp ht.1⟩).reverse
  let Q := P.window 1 9 (by omega)
  have ht := common_count A.reverse ((noPred_rev h).mpr hs)
  apply (by decide : ¬ 9 ≤ 8)
  apply ht.length (path_distinct Q A.base.reverse.finite)
  intro i
  let j : Fin (n+1) := ⟨1+i.val,by omega⟩
  have hj : j.val+2 < n+1 := by simp [j]; omega
  exact ⟨hh j (by simp [j]) (by omega),_,P.nz ⟨j.val+1,by omega⟩,hh _ (by simp) hj,
    P.edge j (by omega)⟩

lemma Stair.two_gate (S : Stair h z (n+4) n) (R : Ready h m k (n+4) z)
    (H : Probed h (n+3) z) : ∃ p, Gate h z (n+2) p ∧
      ¬ Earlier h p S.x ∧ ¬ Earlier h p S.y := by
  obtain ⟨p,hp,_,hx,hy⟩ := S.choice R.base
  have hc : ray S.c ≠ ray p := fun he =>
    hx fun j hj => earlier_edge S.fourth.nx S.left.cd j (starts_ray S.third.nx he.symm hj)
  have hg : ray S.g ≠ ray p := fun he =>
    hy fun j hj => earlier_edge S.fourth.ny S.right.cd j (starts_ray S.third.ny he.symm hj)
  exact ⟨p,S.gate H hp hc hg R.end_one.2,hx,hy⟩

lemma top_word (hh : endDim h n r = 1) : ∃ Φ : GS h (n+1), Φ ≠ 0 ∧ rightCut h n r Φ = 0 := by
  obtain ⟨Φ,h₁,h₂⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp
      (show 1 ≤ finrank ℂ (LinearMap.ker (rightCut h n r)) from hh.ge))
  exact ⟨Φ,h₂,LinearMap.mem_ker.mp h₁⟩

theorem Stair.no_top_two (S : Stair h z (n+4) n) (R : Ready h m k (n+4) z)
    (hs : NoSucc h) (hf : Few (Zone h)) (H : Probed h (n+3) z)
    (hg : hilb h (n+4) = 2) : False := by
  obtain ⟨p,G,_⟩ := S.two_gate R H
  obtain ⟨r,T,_⟩ := G.probe p G.long
  obtain ⟨h₁,h₂⟩ := G.two R hf hg T
  obtain ⟨Φ,hn,he⟩ := top_word h₂
  have hl := head_two hs ((R.base.reverse.no_path_fourteen ((noPred_rev h).mpr hs)).later R.big) hn
  exact (by decide : ¬ 2 ≤ 1) (hl.trans (line_start he h₁.le))

namespace Run


theorem no_one (R : Run h m k (n+5)) (A : Square h t) (hs : NoSucc h)
    (hk : k+6 < n+5) (hg : hilb h (n+5) = 1) : False := by
  have hb := (height_zero hs).later (by decide : 0 ≤ 1)
  have hf := few_zone A R.hp hb
  obtain ⟨ψ,hψ,hm⟩ := R.last.alive
  let Φ : GS h (n+5) := ⟨ψ,hm⟩
  have hn : Φ ≠ 0 := fun he => hψ (congrArg Subtype.val he)
  have hl := R.big
  obtain ⟨ha,_,_,hd⟩ := terminal_planes R.base R.hp hl hn
    (show hilb h (n+4) = 3 from R.last_sizes.1.trans (by rw [hg]))
    (show hilb h (n+3) ≤ 5 from R.last_sizes.2.le.trans (by rw [hg]))
  obtain ⟨z,H,hz,hw⟩ := R.ready.meet ((general_left A R.hp hb (n+3)).and
    (positioned R.base (by omega) hf hd ha.ge))
  obtain ⟨S⟩ := Stair.make H (by omega : k < n) (by omega) H.end_two.1 H.end_one.1
    (H.thin_all hs hk (by omega) (by omega))
  obtain ⟨r,hr⟩ := S.seed H hf hg hs hz hn hw
  exact no_insertion A R.hp hs (by omega) (hr.insertion ha)

theorem no_two (R : Run h m k (n+4)) (A : Square h t) (hs : NoSucc h)
    (hk : k+6 < n+4) (hg : hilb h (n+4) = 2) : False := by
  have hb := (height_zero hs).later (by decide : 0 ≤ 1)
  obtain ⟨z,H,hz⟩ := R.ready.meet (general_left A R.hp hb (n+3))
  have ht := H.thin_all hs hk (by omega : k < n+2) (by omega)
  have he := H.top.trans hg
  have hh := (red_join h z (n+4) (n+2)).next hs
    ((red_active (by omega)).wide H.end_two.1.ge) (H.det (R.order.trans (by omega)))
    H.end_one.1 he.ge ht
  obtain ⟨S⟩ := Stair.make H (by omega : k < n) (by omega) H.end_one.1 he hh
  exact S.no_top_two H hs (few_zone A R.hp hb) hz hg

theorem no_plain (R : Run h m k N) (A : Square h t) (hs : NoSucc h)
    (hk : k+6 < N) : False := by
  rcases R.small_end with hg | hg
  · obtain ⟨n,rfl⟩ : ∃ n, N = n+5 := ⟨N-5,by omega⟩
    exact R.no_one A hs hk hg
  obtain ⟨n,rfl⟩ : ∃ n, N = n+4 := ⟨N-4,by omega⟩
  exact R.no_two A hs hk hg

end Run

end
end G10
end QR3
end PU2
