module

public import PU2.QutritRank3EndpointProfiles

@[expose] public section


/-!
# The square stratum and the fourteen-site numerical test

The determinant cubics both have the binary line as a factor. With
unique predecessors on this line, three distinct binary directions
cannot have predecessors on any one line. Hence the residual source
quadratic does not split. It has at most four points on the residual
target quadratic. These account for all internal vertices outside the
binary plane. Inside the plane there can be at most two internal edges.
The proof allows successor branching and needs no choice of chart.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open MvPolynomial Forms

namespace Square

/-- Binary targets with a predecessor in a given plane. -/
lemma two_targets (A : Square h z) (hp : SimpleIn h z) (hw : w ≠ 0) :
    Bound (fun v => ev z v = 0 ∧ Receives h w v) 2 := by
  apply Bound.of_test
  intro p hi he
  obtain ⟨hu,x,hx,tx,ex⟩ := he 0
  obtain ⟨hv,y,hy,ty,ey⟩ := he 1
  obtain ⟨ht,t,hn,tt,et⟩ := he 2
  exact A.factor.three_pred hp hu hv ht (hi.indep (by decide)) (hi.indep (by decide))
    (hi.indep (by decide)) hx hy hn ex ey et hw tx ty tt

lemma residual (A : Square h z) :
    ∃ q : Pol, q.IsHomogeneous 2 ∧ q ≠ 0 ∧ ∀ v, HasSucc h v ↔ ev z v = 0 ∨ eval v q = 0 := by
  obtain ⟨q,hq,hn,he⟩ := A.base.source_factor A.nz (fun _ hv => A.factor.source hv)
  refine ⟨q,hq,hn,?_⟩
  intro v
  rw [← A.base.source_iff,he,map_mul,eval_lin,mul_eq_zero]

theorem source_conic (A : Square h z) (hp : SimpleIn h z) :
    ∃ q : Pol, Conic q ∧ ∀ v, HasSucc h v ↔ ev z v = 0 ∨ eval v q = 0 := by
  obtain ⟨q,hq,hn,he⟩ := A.residual
  rcases quadratic_cases hq hn with hh | ⟨x,y,hx,hy,hf⟩
  · exact ⟨q,hh,he⟩
  apply False.elim
  apply (Plane.mk _ (plane_dim A.nz)).not_few
  apply ((A.two_targets hp A.nz).union ((A.two_targets hp hx).union (A.two_targets hp hy))).few.mono
  intro v hv hm
  have hz := LinearMap.mem_ker.mp hm
  obtain ⟨u,hu,huv⟩ := A.factor.pred hz
  rcases (he _).mp ⟨v,hv,huv⟩ with h₁ | h₁
  · exact Or.inl ⟨hz,u,hu,h₁,huv⟩
  rw [hf,map_mul,eval_lin,eval_lin,mul_eq_zero] at h₁
  exact Or.inr (h₁.imp (fun h₂ => ⟨hz,u,hu,h₂,huv⟩) (fun h₂ => ⟨hz,u,hu,h₂,huv⟩))

theorem off_binary (A : Square h z) (hp : SimpleIn h z) :
    Bound (fun v => Mid h v ∧ ev z v ≠ 0) 4 := by
  obtain ⟨q,hq,he⟩ := A.source_conic hp
  obtain ⟨r,hr,_,hf⟩ := A.reverse.residual
  have hn : ¬ ∀ v, eval v q = 0 → eval v r = 0 := by
    intro hh
    apply A.base.reverse.no_containment
    intro v _ hv
    exact (hf v).mpr (((he v).mp ((hasPred_rev _ _).mp hv)).imp id (hh v))
  apply (hq.four hr hn).mono
  rintro v _ ⟨⟨hs,ht⟩,hz⟩
  exact ⟨((he v).mp hs).resolve_left hz,((hf v).mp ((hasSucc_rev _ _).mpr ht)).resolve_left hz⟩

theorem no_path_fourteen (A : Square h z) (hp : NoPred h) : NoPath h 14 := by
  have hi := simple_of_no_pred hp z
  have off := A.off_binary hi
  have both := A.two_targets hi A.nz
  apply bounded_one A.base (m := 10)
  apply ((off.union (off.from_targets hp)).union (both.from_targets hp)).mono
  rintro u hu ⟨hm,v,hv,hm',he⟩
  by_cases hz : ev z u = 0
  · by_cases hz' : ev z v = 0
    · exact Or.inr ⟨v,hv,⟨hz',u,hu,hz,he⟩,he⟩
    exact Or.inl (Or.inr ⟨v,hv,⟨hm',hz'⟩,he⟩)
  exact Or.inl (Or.inl ⟨hm,hz⟩)

end Square

/-- An exclusion for product words on every rank-three stratum
with unique predecessors. -/
theorem FinCase.no_path_fourteen (F : FinCase h) (hp : NoPred h) : NoPath h 14 := by
  rcases F.window with hg | hg
  · exact ((Nine.mk F hg).no_path_twelve hp).later (by decide)
  obtain ⟨_,A⟩ := F.ten_square hg
  exact A.no_path_fourteen hp

lemma FinCase.guard (F : FinCase h) (hp : NoPred h) (H : Last h n) (hn : 14 ≤ n) :
    EndGuard h n :=
  guard_of_no_path H hp (by omega) ((F.no_path_fourteen hp).later hn)

/-- Test T+ with threshold fourteen. The first restriction and the
absence of successor planes refer to the same orientation. -/
theorem FinCase.test_fourteen (F : FinCase h) (hs : NoSucc h)
    (hm : 2 ≤ m) (hd : dim h m = 0) (hle : m+3 ≤ 14)
    (ht : hilb h m < 2 * (14-m) ∨ hilb h (m+1) ≤ 2 * (14-m) - 2) :
    ¬ IsFF1DOpenQ h 14 :=
  cutoff_test F hs hm hd hle (by decide) (F.reverse.no_path_fourteen ((noPred_rev h).mpr hs)) ht

lemma FinCase.small_six (F : FinCase h) (hs : NoSucc h) (hd : dim h 6 = 0)
    (hg : hilb h 6 ≤ 15) : ¬ IsFF1DOpenQ h 14 :=
  F.test_fourteen hs (by decide) hd (by decide) (Or.inl (by omega))

end
end QR3
end PU2
