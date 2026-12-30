module

public import PU2.QutritRank3CommonLines

@[expose] public section


/-!
# The unbranched thirteen-site test

Count internal vertices with one or two more internal vertices still
to come. On a common line each edge lands on a different line. With
two shared lines, at least one sends outside the pair of lines, since
a cycle of entire lines gives survival at all lengths. Uniqueness of
predecessors transfers bounds on targets back to bounds on sources,
including at line crossings.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

def Next (h : TwoQuditOp 3) (A : V → Prop) (x : V) : Prop :=
  ∃ v, v ≠ 0 ∧ A v ∧ tensorVecQ x v ∈ opKerQ h

def MiddleOne (h : TwoQuditOp 3) (x : V) : Prop := Mid h x ∧ Next h (Mid h) x
def MiddleTwo (h : TwoQuditOp 3) (x : V) : Prop := Mid h x ∧ Next h (MiddleOne h) x

lemma path_middle_one (p : QBranch.Path h n) (i : Fin n) (hi : 0 < i.val)
    (hl : i.val+2 < n) : MiddleOne h (p.v i) :=
  ⟨path_mid p i hi (by omega),_,p.nz ⟨i.val+1,by omega⟩,
    path_mid p _ (by simp) hl,p.edge i (by omega)⟩

lemma path_middle_two (p : QBranch.Path h n) (i : Fin n) (hi : 0 < i.val)
    (hl : i.val+3 < n) : MiddleTwo h (p.v i) :=
  ⟨path_mid p i hi (by omega),_,p.nz ⟨i.val+1,by omega⟩,
    path_middle_one p _ (by simp) hl,p.edge i (by omega)⟩

lemma MiddleTwo.one (H : MiddleTwo h x) : MiddleOne h x := by
  obtain ⟨hm,v,hv,he,hx⟩ := H
  exact ⟨hm,v,hv,he.1,hx⟩

lemma bounded_one (F : FinCase h) (hb : Bound (MiddleOne h) m) : NoPath h (m+4) := by
  intro p
  let q := p.window 1 (m+1) (by omega)
  have hh := hb.length (path_distinct q F.finite) (fun i => path_middle_one p
    ⟨1+i.val,by omega⟩ (by simp) (by simp; omega))
  omega

lemma bounded_two (F : FinCase h) (hb : Bound (MiddleTwo h) m) : NoPath h (m+5) := by
  intro p
  let q := p.window 1 (m+1) (by omega)
  have hh := hb.length (path_distinct q F.finite) (fun i => path_middle_two p
    ⟨1+i.val,by omega⟩ (by simp) (by simp; omega))
  omega

lemma Sends.pull (H : Sends h z w) (hp : NoPred h) (hb : Bound (fun v => ev w v = 0 ∧ Mid h v) n) :
    Bound (fun x => ev z x = 0 ∧ MiddleOne h x) n := by
  apply (hb.from_targets hp).mono
  rintro x hx ⟨hz,_,y,hy,hm,he⟩
  exact ⟨y,hy,⟨H.send _ _ hx hz he,hm⟩,he⟩

theorem OneLine.no_path (L : OneLine h z) (F : FinCase h) (H : NoProducts h) (hp : NoPred h) :
    NoPath h 13 := by
  obtain ⟨hz,hs,hb⟩ := L
  obtain ⟨w,W⟩ := H.line_image F hp hz hs
  have hi := Bound.intersection (li_of_ne_ray hz W.nw (W.distinct F))
  have hh : Bound (fun v => ev w v = 0 ∧ Mid h v) 5 := by
    apply (hi.union hb).mono
    rintro v _ ⟨hw,hv⟩
    by_cases he : ev z v = 0
    · exact Or.inl ⟨he,hw⟩
    exact Or.inr ⟨hv,he⟩
  have hl : Bound (MiddleOne h) 9 := by
    apply ((W.pull hp hh).union hb).mono
    intro v _ hv
    by_cases he : ev z v = 0
    · exact Or.inl ⟨he,hv⟩
    exact Or.inr ⟨hv.1,he⟩
  exact bounded_one F hl

namespace TwoLines
variable {r s : V}

lemma swap (L : TwoLines h z w) : TwoLines h w z :=
  ⟨L.2.1,L.1,L.2.2.2.1,L.2.2.1,L.2.2.2.2.mono (fun _ _ hh => ⟨hh.1,hh.2.2,hh.2.1⟩)⟩

lemma off_both (L : TwoLines h z w) (hr : r ≠ 0)
    (he : ray r ≠ ray z) (hf : ray r ≠ ray w) :
    Bound (fun v => ev r v = 0 ∧ Mid h v) 3 := by
  have h₁ := Bound.intersection (li_of_ne_ray hr L.1 he)
  have h₂ := Bound.intersection (li_of_ne_ray hr L.2.1 hf)
  apply ((h₁.union h₂).union L.2.2.2.2).mono
  rintro v _ ⟨hv,hm⟩
  by_cases hz : ev z v = 0
  · exact Or.inl (Or.inl ⟨hv,hz⟩)
  by_cases hw : ev w v = 0
  · exact Or.inl (Or.inr ⟨hv,hw⟩)
  exact Or.inr ⟨hm,hz,hw⟩

lemma one_tail (L : TwoLines h z w) (F : FinCase h) (hp : NoPred h)
    (Z : Sends h z r) (he : ray r ≠ ray w) :
    Bound (fun x => ev z x = 0 ∧ MiddleOne h x) 3 :=
  Z.pull hp (L.off_both Z.nw (Ne.symm (Z.distinct F)) he)

lemma two_tail (L : TwoLines h z w) (F : FinCase h) (hp : NoPred h)
    (Z : Sends h z r) (W : Sends h w s) :
    Bound (fun x => ev z x = 0 ∧ MiddleTwo h x) 3 := by
  by_cases he : ray r = ray w
  · have T := Z.change rfl he Z.nz W.nz
    have hh := L.swap.one_tail F hp W (T.no_cycle W F)
    apply (hh.from_targets hp).mono
    rintro x hx ⟨hz,_,v,hv,hm,he⟩
    exact ⟨v,hv,⟨T.send _ _ hx hz he,hm⟩,he⟩
  exact (L.one_tail F hp Z he).mono fun _ _ hx => ⟨hx.1,hx.2.one⟩

theorem no_path (L : TwoLines h z w) (F : FinCase h) (H : NoProducts h) (hp : NoPred h) :
    NoPath h 12 := by
  obtain ⟨r,Z⟩ := H.line_image F hp L.1 L.2.2.1
  obtain ⟨s,W⟩ := H.line_image F hp L.2.1 L.2.2.2.1
  have h₁ := L.two_tail F hp Z W
  have h₂ := L.swap.two_tail F hp W Z
  apply bounded_two F (m := 7)
  apply ((h₁.union h₂).union L.2.2.2.2).mono
  intro v _ hv
  by_cases hz : ev z v = 0
  · exact Or.inl (Or.inl ⟨hz,hv⟩)
  by_cases hw : ev w v = 0
  · exact Or.inl (Or.inr ⟨hw,hv⟩)
  exact Or.inr ⟨hv.1,hz,hw⟩

end TwoLines

theorem NoProducts.no_path_13 (H : NoProducts h) (F : FinCase h)
    (hp : NoPred h) (hs : NoSucc h) : NoPath h 13 := by
  rcases H.middle_cases F hp hs with hb | ⟨_,L⟩ | ⟨_,_,L⟩
  · exact (path_middle_bound F hb).later (by decide)
  · exact L.no_path F H hp
  · exact (L.no_path F H hp).later (by decide)

theorem Nine.unbranched_no_path (F : Nine h) (hp : NoPred h) (hs : NoSucc h) :
    NoPath h 13 := by
  by_cases he : ∃ a b, Factor h a b
  · obtain ⟨_,_,H⟩ := he
    exact (H.no_path_ten F hp).later (by decide)
  exact (F.toFinCase.no_products he).no_path_13 F.toFinCase hp hs

theorem Nine.thirteen (F : Nine h) (hp : NoPred h) (hs : NoSucc h) :
    ¬ IsFF1DOpenQ h 13 :=
  F.thirteen_of_no_path hp hs (F.unbranched_no_path hp hs)

end
end QR3

open QBranch

/-- With unique projective predecessors and successors, the thirteen-site
test suffices throughout the nine stratum, including shared components. -/
theorem qutrit_rank_three_nine_unbranched_cutoff_thirteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hp : NoPred h) (hs : NoSucc h) (hf : IsFF1DOpenQ h 13) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact (QR3.Nine.mk ⟨hk,hn⟩ hg).thirteen hp hs hf

end PU2
