module

public import PU2.QutritRank3LineImages

@[expose] public section


/-!
# Why a conic cannot be a common factor with unique edges

A homogeneous quadratic has a projective zero in every plane.
We prove this by the two affine charts of a binary pencil. For a
conic without line components, at most two of its rays lie on any
given projective line. If it is shared by the source and target
cubics, there must be infinitely many exits into the remaining target
line. With unique edges and no product relations the predecessors of
that line also lie on a line, giving the contradiction.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open MvPolynomial QPoly

namespace Forms
variable {q f : Pol}

lemma eval_line_scalar (f : Pol) (x y : V) :
    Scalar fun c : ℂ => eval (x + c • y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (Scalar.const a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact hp.mul ((Scalar.const _).add (Scalar.param.mul (Scalar.const _)))

lemma chart_constant (f : Pol) (x y : V) (hn : ∀ c : ℂ, eval (x+c • y) f ≠ 0) :
    ∀ c : ℂ, eval (x+c • y) f = eval x f := by
  obtain ⟨p,hp⟩ := eval_line_scalar f x y
  change ∀ t : ℂ, p.eval t = eval (x+t • y) f at hp
  have hd : p.degree = 0 := by
    by_contra he
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p he
    exact hn t ((hp t).symm.trans ht)
  have hh := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_of_degree_eq_some hd)
  intro c
  have h₀ := hp 0
  rw [zero_smul,add_zero] at h₀
  rw [← hp,← h₀,hh,Polynomial.eval_C,Polynomial.eval_C]

lemma quad_plane_zero (hq : q.IsHomogeneous 2) (hz : z ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ ev z v = 0 ∧ eval v q = 0 := by
  obtain ⟨x,y,hx,hy,hi⟩ := two_of_rank (plane_dim hz).ge
  by_contra! he
  have h₁ := chart_constant q x y (fun c => he _ (Few.affine_ne hi c)
    (LinearMap.mem_ker.mp ((LinearMap.ker (ev z)).add_mem hx
      ((LinearMap.ker (ev z)).smul_mem c hy))))
  have h₂ := chart_constant q y x (fun c => he _ (Few.affine_ne (pairLI_flip hi) c)
    (LinearMap.mem_ker.mp ((LinearMap.ker (ev z)).add_mem hy
      ((LinearMap.ker (ev z)).smul_mem c hx))))
  have hxy : eval y q = eval x q := by
    rw [← h₂ 1,one_smul,add_comm,← h₁ 1,one_smul]
  have ht := h₂ 2
  have hv : y + (2 : ℂ) • x = (2 : ℂ) • (x + (1/2 : ℂ) • y) := by module
  rw [hv,hq.eval_smul,h₁,hxy] at ht
  exact he x (pairLI_left_ne hi) (LinearMap.mem_ker.mp hx) (by linear_combination ht / 3)

theorem quad_many (hq : q.IsHomogeneous 2) : ¬ Few fun v => eval v q = 0 := by
  intro hf
  obtain ⟨z,hz,he⟩ := Good.nonzero.meet (good_avoid hf)
  obtain ⟨v,hv,h₁,h₂⟩ := quad_plane_zero hq hz
  exact he v hv h₂ h₁


lemma Conic.four (H : Conic q) (hf : f.IsHomogeneous 2)
    (he : ¬ ∀ v, eval v q = 0 → eval v f = 0) :
    Bound (fun v => eval v q = 0 ∧ eval v f = 0) 4 := by
  have hn : f ≠ 0 := fun h₀ => he (fun _ _ => by rw [h₀,map_zero])
  by_cases hc : IsRelPrime q f
  · exact intersection H.1 hf H.2.1 hn hc (by decide) (by decide)
  obtain ⟨k,p,a,b,hl,hk,_,hp,ha,_,pn,an,_,eq,ef⟩ :=
    split_common H.1 hf H.2.1 hn hc
  interval_cases k
  · obtain ⟨x,hx,rfl⟩ := linear_repr hp pn
    exact (H.no_factor hx eq).elim
  · obtain ⟨c,hc,rfl⟩ := constant ha an
    apply False.elim
    apply he
    intro v hv
    rw [eq,map_mul,eval_C] at hv
    rw [ef,map_mul,(mul_eq_zero.mp hv).resolve_right hc,zero_mul]

lemma Conic.six (H : Conic q) (hf : f.IsHomogeneous 3)
    (he : ¬ ∀ v, eval v q = 0 → eval v f = 0) :
    Bound (fun v => eval v q = 0 ∧ eval v f = 0) 6 := by
  have hn : f ≠ 0 := fun h₀ => he (fun _ _ => by rw [h₀,map_zero])
  by_cases hc : IsRelPrime f q
  · exact (intersection hf H.1 hn H.2.1 hc (by decide) (by decide)).mono
      fun _ _ hv => hv.symm
  obtain ⟨z,_,hz⟩ := quad_divides H hf hn hc
  exact (he fun _ hv => by rw [hz,map_mul,hv,zero_mul]).elim

lemma conic_of_no_line (hq : q.IsHomogeneous 2) (hn : q ≠ 0)
    (he : ∀ z : V, z ≠ 0 → ¬ ∀ v, ev z v = 0 → eval v q = 0) :
    Conic q :=
  ⟨hq,hn,fun _ hz => (line_alternative hq hn (by decide) hz).resolve_right (he _ hz)⟩

lemma Conic.not_few (H : Conic q) : ¬ Few fun v => eval v q = 0 := quad_many H.1

lemma Conic.off (H : Conic q) (hz : z ≠ 0) :
    ¬ Few fun v => eval v q = 0 ∧ ev z v ≠ 0 := by
  intro hf
  apply H.not_few
  apply (hf.union (H.2.2 z hz).few).mono
  intro x _ hx
  by_cases hm : ev z x = 0
  · exact Or.inr ⟨hx,hm⟩
  exact Or.inl ⟨hx,hm⟩

end Forms

open Forms
variable {q : Pol}

lemma Branch.no_all (P : Branch h x z) (hq : q.IsHomogeneous 2)
    (ht : ∀ v, v ≠ 0 → HasPred h v → ev z v ≠ 0 → eval v q = 0) :
    ¬ ∀ u, eval u q = 0 → HasSucc h u := by
  intro hs
  have hf := P.base.exits_to_line P.hp (quad_many hq) (fun u _ => hs u)
    (z := z) (fun v hv hpred he => Classical.byContradiction fun hn => he (ht v hv hpred hn))
  apply hf
  apply (Few.point x).mono
  rintro u hu ⟨_,v,hv,hz,he⟩
  exact P.unique_in hu hv he hz

lemma Branch.few_on_conic (P : Branch h x z) (H : Forms.Conic q)
    (ht : ∀ v, v ≠ 0 → HasPred h v → ev z v ≠ 0 → eval v q = 0) :
    Bound (fun v => eval v q = 0 ∧ HasSucc h v) 6 := by
  have hh := H.six P.base.source_degree (fun he => P.no_all H.1 ht
    (fun v hv => (P.base.source_iff v).mp (he v hv)))
  exact hh.mono fun v _ hv => ⟨hv.1,(P.base.source_iff v).mpr hv.2⟩

/-- A common quadratic factor with no line component is impossible.
The image of the reversed residual line carries all possible exits. -/
theorem NoProducts.no_common_conic (H : NoProducts h) (F : FinCase h)
    (hp : NoPred h) (hs : NoSucc h) (hq : Forms.Conic q)
    (he : ∀ v, eval v q = 0 → HasSucc h v)
    (hz : z ≠ 0) (ht : ∀ v, HasPred h v ↔ eval v q = 0 ∨ ev z v = 0) : False := by
  have hh := F.exits_to_line hp hq.not_few (fun u _ => he u)
    (z := z) (fun v _ hv hn => ((ht _).mp hv).resolve_left hn)
  have hline : TargetsOn h z := fun v hv => (ht _).mpr (Or.inr hv)
  obtain ⟨w,hw⟩ := H.reverse.line_image F.reverse ((noPred_rev h).mpr hs) hz
    (reversed_sources.mpr hline)
  apply hh
  apply (hq.2.2 w hw.nw).few.mono
  rintro x _ ⟨hx,y,hy,hzy,hxy⟩
  exact ⟨hx,hw.send y x hy hzy ((edge_rev _ _ _).mpr hxy)⟩

lemma NoProducts.no_split_conic (H : NoProducts h) (F : FinCase h)
    (hp : NoPred h) (hs : NoSucc h) (hq : Forms.Conic q)
    (hy : z ≠ 0) (he : F.sourceForm = q * lin x) (ht : F.targetForm = q * lin z) : False := by
  refine H.no_common_conic F hp hs hq ?_ hy ?_
  · intro v hv
    rw [← F.source_iff,he,map_mul,hv,zero_mul]
  · intro v
    rw [← F.target_iff,ht,map_mul,eval_lin,mul_eq_zero]

end
end QR3
end PU2
