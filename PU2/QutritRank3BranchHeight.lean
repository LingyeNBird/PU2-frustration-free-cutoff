module

public import PU2.QutritRank3Tangent

@[expose] public section


/-!
# Incoming height at most five

If the branching point has a predecessor it lies on the residual
target conic. Away from that point the two rows prescribe a unique
successor candidate. At least one row must fail this test somewhere,
so by tangent reduction at most four other points of the conic can
be sources. A path ending at the branch has at most five edges.

This file also combines the cases with and without product relations
and removes both geometric hypotheses from the one-sided tail bound.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open MvPolynomial Forms FrameQuad
variable {a : V} {e : Frame}

lemma Branch.source (P : Branch h a z) : HasSucc h a := by
  obtain ⟨v,hv,hn⟩ := (Plane.mk _ (plane_dim P.nz)).exists_point
  exact ⟨v,hn,(P.edge _).mpr (LinearMap.mem_ker.mp hv)⟩

namespace BranchPencil

lemma prescribed (D : BranchPencil h a z x y e) (hu : u ≠ 0) (ha : ray u ≠ ray a)
    (hs : HasSucc h u) : tensorVecQ u (choice e (ev x u) (ev y u)) ∈ opKerQ h := by
  obtain ⟨v,hv,he⟩ := hs
  obtain ⟨h₁,h₂⟩ := D.equations he
  exact ray_edge he rfl (choice_ray e (D.off hu ha) hv h₁ h₂)

lemma missing (D : BranchPencil h a z x y e) :
    ∃ u M, eval u (form e) = 0 ∧ M ∈ rowSpaceQ h ∧
      M ⬝ᵥ tensorVecQ u (choice e (ev x u) (ev y u)) ≠ 0 := by
  have hn := D.branch.no_all (degree e) D.target
  push Not at hn
  obtain ⟨u,hq,hs⟩ := hn
  have hu : u ≠ 0 := by
    intro he
    apply hs
    refine ⟨a,D.branch.na,?_⟩
    rw [he,tensor_zero_l]
    exact Submodule.zero_mem _
  have hr : ray u ≠ ray a := fun he => hs (hasSucc_of_ray he.symm D.branch.source)
  by_contra! hf
  exact hs ⟨_,choice_ne e (D.off hu hr),
    (mem_opKerQ_iff_forall_rowSpaceQ _ _).mpr (fun M hM => hf u M hq hM)⟩

/-- Once the branch is a target, at most four other points of
the residual conic occur as sources. -/
theorem four (D : BranchPencil h a z x y e) (hq : eval a (form e) = 0) :
    Bound (fun u => eval u (form e) = 0 ∧ ray u ≠ ray a ∧ HasSucc h u) 4 := by
  obtain ⟨v,M,hv,hM,hf⟩ := D.missing
  obtain ⟨p,hp,he⟩ := lift_row D.branch.na hq D.first D.second M
  have hn : ¬ ∀ u, eval u (form e) = 0 → eval u p = 0 :=
    fun hh => hf (by rw [he _ hv,hh v hv,mul_zero])
  apply ((conic e).four hp hn).mono
  rintro u hu ⟨h₁,h₂,h₃⟩
  have hh := (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp (D.prescribed hu h₂ h₃) M hM
  rw [he u h₁] at hh
  exact ⟨h₁,(mul_eq_zero.mp hh).resolve_left (tangent_off D.branch.na hq hu h₁ h₂)⟩

theorem no_six (D : BranchPencil h a z x y e) (p : QBranch.Path (revOp h) 7)
    (ha : p.v 0 = a) : False := by
  have hi := path_distinct p D.branch.base.reverse.finite
  have on_conic (i : Fin 7) (hle : i.val+1 < 7) : eval (p.v i) (form e) = 0 :=
    D.target _ (p.nz i) ((hasSucc_rev _ _).mp ⟨_,p.nz _,p.edge i hle⟩)
      (D.branch.incoming_outside p ha i)
  have hq := on_conic 0 (by decide)
  rw [ha] at hq
  let q := p.window 1 5 (by decide)
  have hc := (D.four hq).length (path_distinct q D.branch.base.reverse.finite) (by
    intro i
    let j : Fin 7 := ⟨1+i.val,by omega⟩
    have hj : 0 < j.val := by simp [j]
    have hl : j.val + 1 < 7 := by dsimp [j]; omega
    have hr : ray (p.v j) ≠ ray a := by
      rw [← ha]
      exact ne_ray_of_li (hi.indep (by omega))
    exact ⟨on_conic j hl,hr,(hasPred_rev _ _).mp (path_mid p j hj hl).2⟩)
  omega

end BranchPencil


lemma Nine.height (F : Nine h) (hp : NoPred h) : HeightBound h 5 := by
  by_cases he : ∃ a b, Factor h a b
  · obtain ⟨_,_,H⟩ := he
    exact H.height F hp
  rintro a ha hb ⟨p,hp'⟩
  obtain ⟨z,P⟩ := F.toFinCase.branch hp ha hb
  obtain ⟨x,y,e,D⟩ := P.pencil_form (F.toFinCase.no_products he)
  exact D.no_six p hp'

lemma branch_exists (hs : ¬ NoSucc h) : ∃ a, a ≠ 0 ∧ Branches h a := by
  unfold NoSucc at hs
  push Not at hs
  exact hs

theorem Nine.branched_no_path (F : Nine h) (hp : NoPred h) (hs : ¬ NoSucc h) :
    NoPath h 10 := by
  by_cases he : ∃ a b, Factor h a b
  · obtain ⟨_,_,H⟩ := he
    exact H.no_path_ten F hp
  obtain ⟨a,ha,hb⟩ := branch_exists hs
  obtain ⟨z,P⟩ := F.toFinCase.branch hp ha hb
  obtain ⟨x,y,e,D⟩ := P.pencil_form (F.toFinCase.no_products he)
  exact D.no_path_ten

theorem Nine.no_path_13 (F : Nine h) (hp : NoPred h) : NoPath h 13 := by
  by_cases hs : NoSucc h
  · exact F.unbranched_no_path hp hs
  exact (F.branched_no_path hp hs).later (by decide)

theorem Nine.sixteen (F : Nine h) (hp : NoPred h) : ¬ IsFF1DOpenQ h 16 :=
  F.sixteen_of_paths hp (F.height hp) ((F.no_path_13 hp).later (by decide))

lemma Nine.guard (F : Nine h) (hp : NoPred h) (H : Last h n) (hn : 13 ≤ n) :
    EndGuard h n := guard_of_no_path H hp (by omega) ((F.no_path_13 hp).later hn)

theorem Nine.height_three (F : Nine h) (hp : NoPred h) (hf : IsFF1DOpenQ h 14) :
    ∃ a, a ≠ 0 ∧ Branches h a ∧ Starts (revOp h) 3 a := by
  obtain ⟨N,hn,H⟩ := F.toFinCase.last_ge hf
  exact F.must_enter hp H (F.guard hp H (by omega)) hn

theorem Nine.height_five (F : Nine h) (hp : NoPred h) (hf : IsFF1DOpenQ h 15) :
    Jump h 12 ∧ ∃ a, a ≠ 0 ∧ Branches h a ∧ Starts (revOp h) 5 a := by
  have H : Last h 15 := ⟨hf,F.sixteen hp⟩
  exact F.near_top hp (F.height hp) H (F.guard hp H (by decide))

end
end QR3
end PU2
