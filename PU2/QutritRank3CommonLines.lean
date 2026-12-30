module

public import PU2.QutritRank3ConicExits

@[expose] public section


/-!
# The shared components of the two determinant cubics

Remove a common homogeneous factor until the remaining forms are
relatively prime. Their intersection accounts for at most the square
of their residual degree. A common cubic is impossible by finite death.
With neither branch and no products, a shared conic is impossible by
the exit lemma. We are left with quantitative covers by zero, one or
two lines, without a squarefreeness hypothesis.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open MvPolynomial

namespace Forms
variable {f g p a b : Pol} {k : ℕ}

structure Reduction (f g : Pol) (n k : ℕ) (p a b : Pol) : Prop where
  small : k ≤ n
  degree : p.IsHomogeneous k
  left : a.IsHomogeneous (n-k)
  right : b.IsHomogeneous (n-k)
  nz : p ≠ 0
  lnz : a ≠ 0
  rnz : b ≠ 0
  prime : IsRelPrime a b
  fst : f = p*a
  snd : g = p*b

/-- The induction decreases the degree, even if a removed divisor
has repeated factors. -/
theorem reduce (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hf' : f ≠ 0) (hg' : g ≠ 0) : ∃ k p a b, Reduction f g n k p a b := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases hc : IsRelPrime f g
    · exact ⟨0,1,f,g,Nat.zero_le _,isHomogeneous_one _ _,hf,hg,one_ne_zero,hf',hg',hc,
        (one_mul _).symm,(one_mul _).symm⟩
    obtain ⟨d,q,r,s,hd,h₁,_,hq,hr,hs,qn,rn,sn,he,hh⟩ := split_common hf hg hf' hg' hc
    obtain ⟨j,p,a,b,D⟩ := ih (n-d) (by omega) hr hs rn sn
    have hj := D.small
    have hu : n-(d+j) = n-d-j := by omega
    refine ⟨d+j,q*p,a,b,by omega,hq.mul D.degree,?_,?_,mul_ne_zero qn D.nz,
      D.lnz,D.rnz,D.prime,?_,?_⟩
    · rw [hu]; exact D.left
    · rw [hu]; exact D.right
    · rw [he,D.fst,mul_assoc]
    · rw [hh,D.snd,mul_assoc]

lemma Reduction.off (D : Reduction f g 3 k p a b) :
    Bound (fun v => eval v f = 0 ∧ eval v g = 0 ∧ eval v p ≠ 0) ((3-k)*(3-k)) := by
  apply (intersection D.left D.right D.lnz D.rnz D.prime (by omega) (by omega)).mono
  rintro v _ ⟨hf,hg,hp⟩
  rw [D.fst,map_mul] at hf
  rw [D.snd,map_mul] at hg
  exact ⟨(mul_eq_zero.mp hf).resolve_left hp,(mul_eq_zero.mp hg).resolve_left hp⟩

lemma Reduction.zero (D : Reduction f g 3 0 p a b) :
    Bound (fun v => eval v f = 0 ∧ eval v g = 0) 9 := by
  obtain ⟨c,hc,hp⟩ := constant D.degree D.nz
  apply D.off.mono
  exact fun _ _ hv => ⟨hv.1,hv.2,by rwa [hp,eval_C]⟩

lemma Reduction.two (D : Reduction f g 3 2 p a b) :
    ∃ x y : V, x ≠ 0 ∧ y ≠ 0 ∧ f = p * lin x ∧ g = p * lin y := by
  obtain ⟨x,hx,hx'⟩ := linear_repr (show a.IsHomogeneous 1 from D.left) D.lnz
  obtain ⟨y,hy,hy'⟩ := linear_repr (show b.IsHomogeneous 1 from D.right) D.rnz
  exact ⟨x,y,hx,hy,by rw [D.fst,hx'],by rw [D.snd,hy']⟩

lemma Reduction.three (D : Reduction f g 3 3 p a b) :
    ∀ v, eval v g = 0 → eval v f = 0 := by
  obtain ⟨c,hc,hb⟩ := constant D.right D.rnz
  intro v hv
  rw [D.snd,hb,map_mul,eval_C] at hv
  rw [D.fst,map_mul,(mul_eq_zero.mp hv).resolve_right hc,zero_mul]

end Forms

open Forms

/-- One common line and at most four other internal vertices. -/
def OneLine (h : TwoQuditOp 3) (z : V) : Prop :=
  z ≠ 0 ∧ SourcesOn h z ∧ Bound (fun v => Mid h v ∧ ev z v ≠ 0) 4

/-- Two common lines and at most one other internal vertex. -/
def TwoLines (h : TwoQuditOp 3) (z w : V) : Prop :=
  z ≠ 0 ∧ w ≠ 0 ∧ SourcesOn h z ∧ SourcesOn h w ∧
  Bound (fun v => Mid h v ∧ ev z v ≠ 0 ∧ ev w v ≠ 0) 1

lemma FinCase.one_line (F : FinCase h) {p a b : Pol}
    (D : Reduction F.sourceForm F.targetForm 3 1 p a b) : ∃ z, OneLine h z := by
  obtain ⟨z,hz,he⟩ := linear_repr D.degree D.nz
  refine ⟨z,hz,?_,?_⟩
  · intro v hv
    rw [← F.source_iff,D.fst,he,map_mul,eval_lin,hv,zero_mul]
  · apply D.off.mono
    rintro v _ ⟨⟨hx,hy⟩,hn⟩
    exact ⟨(F.source_iff _).mpr hx,(F.target_iff _).mpr hy,by rwa [he,eval_lin]⟩

lemma NoProducts.two_lines (H : NoProducts h) (F : FinCase h) (hp : NoPred h) (hs : NoSucc h)
    {p a b : Pol} (D : Reduction F.sourceForm F.targetForm 3 2 p a b) :
    ∃ z w, TwoLines h z w := by
  rcases quadratic_cases D.degree D.nz with hc | ⟨z,w,hz,hw,he⟩
  · obtain ⟨x,y,_,hy,ef,eg⟩ := D.two
    exact (H.no_split_conic F hp hs hc hy ef eg).elim
  refine ⟨z,w,hz,hw,?_,?_,?_⟩
  · intro v hv
    rw [← F.source_iff,D.fst,he,map_mul,map_mul,eval_lin,hv,zero_mul,zero_mul]
  · intro v hv
    rw [← F.source_iff,D.fst,he,map_mul,map_mul,eval_lin w,hv,mul_zero,zero_mul]
  · apply D.off.mono
    rintro v _ ⟨⟨hx,hy⟩,hn,hn'⟩
    rw [he,map_mul,eval_lin,eval_lin]
    exact ⟨(F.source_iff _).mpr hx,(F.target_iff _).mpr hy,mul_ne_zero hn hn'⟩

theorem NoProducts.middle_cases (H : NoProducts h) (F : FinCase h)
    (hp : NoPred h) (hs : NoSucc h) :
    Bound (Mid h) 9 ∨ (∃ z, OneLine h z) ∨ ∃ z w, TwoLines h z w := by
  obtain ⟨k,p,a,b,D⟩ := Forms.reduce F.source_degree F.target_degree F.source_ne F.target_ne
  have hk := D.small
  interval_cases k
  · exact Or.inl (D.zero.mono fun _ _ hv =>
      ⟨(F.source_iff _).mpr hv.1,(F.target_iff _).mpr hv.2⟩)
  · exact Or.inr (Or.inl (F.one_line D))
  · exact Or.inr (Or.inr (H.two_lines F hp hs D))
  · exact (F.no_containment fun v _ hv => (F.source_iff v).mp
      (D.three _ ((F.target_iff _).mpr hv))).elim

end
end QR3
end PU2
