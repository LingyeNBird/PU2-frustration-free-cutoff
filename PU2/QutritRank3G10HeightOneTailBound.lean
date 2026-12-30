module

public import PU2.QutritRank3G10HeightOneTailPaths

@[expose] public section


/-!
# Short paths in the presence of a binary successor branch

The conic of sources meets the moving target line in at most two
rays. A path can visit the fixed target plane of the branch at most
once after its first vertex. This proves a thirteen-site exclusion,
sufficient even after a single last contraction.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module Forms MvPolynomial
variable {a b p q r s : V}

lemma side_off (A : Square h z) (P : Branch h a y) (ha : ev z a = 0) :
    Bound (fun v => Mid h v ∧ ev z v ≠ 0 ∧ ev y v ≠ 0) 2 := by
  obtain ⟨q,hq,he⟩ := A.source_conic (simple_of_no_pred P.hp z)
  obtain ⟨f,hf,hn,ht⟩ := A.reverse.residual
  have hi := li_of_ne_ray A.nz P.nz (fun h => P.outside (ray_ev_zero h ha))
  have hh : ∀ v, ev y v = 0 → eval v f = 0 := by
    rcases line_alternative hf hn (by decide) P.nz with hb | hb
    · apply False.elim
      apply (Plane.mk _ (plane_dim P.nz)).not_few
      apply ((Bound.intersection hi).union hb).few.mono
      intro v _ hv
      have hy := LinearMap.mem_ker.mp hv
      exact ((ht _).mp ((hasSucc_rev _ _).mpr (P.targets v hy))).imp (fun h => ⟨h,hy⟩)
        (fun h => ⟨h,hy⟩)
    exact hb
  obtain ⟨g,_,hg,hg',hfg⟩ := linear_divides hf hn (by decide) P.nz hh
  obtain ⟨t,ht',hgt⟩ := linear_repr hg hg'
  apply (hq.2.2 _ ht').mono
  rintro v _ ⟨⟨hu,hv⟩,hz,hy⟩
  have hh' := ((ht v).mp ((hasSucc_rev _ _).mpr hv)).resolve_left hz
  rw [hfg,hgt,map_mul,eval_lin,eval_lin] at hh'
  exact ⟨((he v).mp hu).resolve_left hz,(mul_eq_zero.mp hh').resolve_left hy⟩

def Internal (P : QBranch.Path h n) (v : V) : Prop :=
  Mid h v ∧ ∃ i : Fin n, 0 < i.val ∧ P.v i = v

lemma side_middle (A : Square h z) (H : Branch h a y) (ha : ev z a = 0)
    (P : QBranch.Path h n) :
    Bound (fun v => Internal P v ∧ ev z v ≠ 0) 3 := by
  have hu : Bound (fun v => Internal P v ∧ ev y v = 0) 1 := by
    apply Bound.single
    rintro u v _ _ ⟨⟨_,i,hi,rfl⟩,hx⟩ ⟨⟨_,j,hj,rfl⟩,hy⟩
    rw [H.target_once P hi hj hx hy]
  apply ((side_off A H ha).union hu).mono
  rintro v _ ⟨hv,hz⟩
  by_cases hy : ev y v = 0
  · exact Or.inr ⟨hv,hy⟩
  exact Or.inl ⟨hv.1,hz,hy⟩

theorem side_thirteen (A : Square h z) (H : Branch h a y) (ha : ev z a = 0) :
    NoPath h 13 := by
  intro P
  have ho := side_middle A H ha P
  have hb := A.two_targets (simple_of_no_pred H.hp z) A.nz
  have hh : Bound (fun v => Internal P v ∧ Next h (Internal P) v) 8 := by
    apply ((ho.union (ho.from_targets H.hp)).union (hb.from_targets H.hp)).mono
    rintro p hn ⟨hc,q,hq,hq',he⟩
    by_cases hz : ev z p = 0
    · by_cases hw : ev z q = 0
      · exact Or.inr ⟨q,hq,⟨hw,p,hn,hz,he⟩,he⟩
      exact Or.inl (Or.inr ⟨q,hq,⟨hq',hw⟩,he⟩)
    exact Or.inl (Or.inl ⟨hc,hz⟩)
  let Q := P.window 1 9 (by decide)
  have hm (i : Fin 13) (hi : 0 < i.val) (hl : i.val+1 < 13) : Internal P (P.v i) :=
    ⟨path_mid P i hi hl,i,hi,rfl⟩
  apply (by decide : ¬ 9 ≤ 8)
  apply hh.length (path_distinct Q A.base.finite)
  intro i
  let j : Fin 13 := ⟨1+i.val,by omega⟩
  have hj : j.val+2 < 13 := by simp [j]; omega
  exact ⟨hm j (by simp [j]) (by omega),_,P.nz ⟨j.val+1,by omega⟩,hm _ (by simp) hj,
    P.edge j (by omega)⟩

lemma branch_height (H : Branch h a y) (ht : ¬ Starts (revOp h) (n+1) a) :
    HeightBound h n := by
  intro x hx hb hs
  exact ht (starts_ray H.na (branch_ray H.hp H.na H.rank.ge hx hb) hs)

lemma first_pair_start (H : Branch h a y) (hb : b ≠ 0)
    (he : tensorVecQ b a ∈ opKerQ h) (hi : ¬ HasPred h b) : HeightBound h 1 := by
  apply branch_height H
  intro hs
  obtain ⟨v,hv,ht,hv'⟩ := starts_next hs
  have hr := ray_pred H.hp hv H.na hb ((edge_rev _ _ _).mp hv') he
  exact hi ((hasSucc_rev _ _).mp (starts_source (starts_ray hb hr ht)))


lemma fiber_proper (A : FinCase h) (hv : v ≠ 0) {Φ : GS h (n+2)} (hn : Φ ≠ 0) :
    fiber h (n+1) v ≠ ⊤ := by
  intro he
  have hm : Φ ∈ fiber h (n+2) v := fiber_assemble fun _ => by rw [he]; trivial
  obtain ⟨Ψ,hΨ,hh,_⟩ := strip_first hn hv hm
  exact no_loop A.finite hv (first_target hΨ hh (by rw [he]; trivial))

lemma back_fiber (hp : NoPred h) (hl : NoPath h (n+1)) {Φ : GS h (n+2)}
    (hr : finrank ℂ (backs Φ) = 2) {Ψ : GS h (n+1)}
    (hn : Ψ ≠ 0) (hm : Ψ ∈ backs Φ) (hf : Ψ ∈ fiber h (n+1) v) :
    backs Φ ≤ fiber h (n+1) v := by
  have hh (w : V) (hw : ev w v = 0) : cut h (n+1) w Φ = 0 := by
    have ht : Ψ ∈ (backs Φ) ⊓ LinearMap.ker (cut h n w) := by
      refine ⟨hm,(mem_D_iff _ _ _ _).mpr ?_⟩
      intro s
      obtain ⟨c,he⟩ := fiber_mem.mp hf s
      change ev w (letter Ψ.val s) = 0
      rw [← he,map_smul,hw,smul_zero]
    have hk := Submodule.one_le_finrank_iff.mpr (show (backs Φ) ⊓ LinearMap.ker (cut h n w) ≠ ⊥ from
      fun he => hn (by rwa [he,Submodule.mem_bot] at ht))
    have h₁ := rank_map_ker (backs Φ) (cut h n w)
    have h₂ : backs (cut h (n+1) w Φ) ≤ (backs Φ).map (cut h n w) := by
      rintro _ ⟨r,rfl⟩
      exact ⟨_,⟨r,rfl⟩,cuts_commute Φ w r⟩
    by_contra he
    have h₃ := (tail_two hp hl he).trans (Submodule.finrank_mono h₂)
    rw [hr] at h₁
    exact (by decide : ¬ 2 + 1 ≤ 2) ((Nat.add_le_add h₃ hk).trans h₁.le)
  rintro _ ⟨r,rfl⟩
  apply mem_first.mpr
  intro s
  by_contra he
  obtain ⟨w,_,hw,hv⟩ := plane_missing he
  have h₀ := hh w (LinearMap.mem_ker.mp (hv (ray_mem _)))
  apply hw
  have he' : cut h n w (rightCut h (n+1) r Φ) = 0 := by rw [cuts_commute,h₀,map_zero]
  exact (mem_D_iff _ _ _ _).mp he' s

end
end G10
end QR3
end PU2
