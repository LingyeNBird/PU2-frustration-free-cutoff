module

public import PU2.QutritRank3ExtraProduct

@[expose] public section


/-!
# Exceptional coefficients give short product cycles

With a product besides zz, the other equation has rows
X=x+pz, Y=kx+ly+qz, Z=rx+sy. Four elementary obstructions on the
coefficients suffice. In particular q=kp and s=rk already give
the two-cycle between a-kb and d without a condition on l.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

lemma no_four_cycle (hf : ¬ ∀ L, IsFF1DOpenQ h L)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hx : x ≠ 0)
    (e₁ : tensorVecQ u v ∈ opKerQ h) (e₂ : tensorVecQ v w ∈ opKerQ h)
    (e₃ : tensorVecQ w x ∈ opKerQ h) (e₄ : tensorVecQ x u ∈ opKerQ h) : False := by
  let P : QBranch.Path h 4 :=
    { v := ![u,v,w,x]
      nz := by
        intro i
        fin_cases i
        · exact hu
        · exact hv
        · exact hw
        · exact hx
      edge := by
        intro i hi
        fin_cases i
        · exact e₁
        · exact e₂
        · exact e₃
        · exact False.elim ((by decide : ¬ 3+1 < 4) hi) }
  exact P.no_return hf 0 3 (by decide) e₄

lemma no_mutual (F : FinCase h) (hx : x ≠ 0)
    (ho : 2 ≤ Module.finrank ℂ (succ h x)) (hi : 2 ≤ Module.finrank ℂ (pred h x)) : False := by
  obtain ⟨y,hy,hxy,hyx⟩ := plane_intersection ho hi
  exact no_two_cycle F.finite hx hy hxy hyx

namespace ProdForm
variable {S : Pair} {E : Axes z} (P : ProdForm h z E S)

include P

lemma out_b (i j k : ℂ) :
    tensorVecQ E.b (E.point i j k) ∈ opKerQ h ↔ j = 0 ∧ i+k*P.p = 0 := by
  rw [P.edge_b,ev_comm _ E.y,E.point_y,E.point_eval,P.Xb,P.Xa,P.Xd]
  simp

lemma out_a (i j k : ℂ) :
    tensorVecQ E.a (E.point i j k) ∈ opKerQ h ↔ i*P.k + j*P.l + k*P.q = 0 := by
  rw [P.edge_a,E.point_eval,P.Yb,P.Ya,P.Yd]

lemma Y_ne : P.Y ≠ 0 := Pencil.nonzero_ev (by rw [ev_comm,P.Ya]; exact P.nz : ev P.Y E.a ≠ 0)

lemma p_ne_r : P.p ≠ P.r := by
  intro he
  let v := E.point (-P.p) 0 1
  have hv : v ≠ 0 := E.point_ne (Or.inr (Or.inr one_ne_zero))
  exact no_two_cycle P.table.sq.base.finite E.nb hv
    ((P.out_b _ _ _).mpr ⟨rfl,by ring⟩) ((P.into_b _ _ _).mpr (by rw [he]; ring))

lemma s_ne_q : P.s ≠ P.q := by
  intro he
  let v := E.point 0 (-P.s) P.l
  have hv : v ≠ 0 := E.point_ne (Or.inr (Or.inr P.nz))
  exact no_two_cycle P.table.sq.base.finite E.na hv
    ((P.out_a _ _ _).mpr (by rw [he]; ring)) ((P.into_a _ _ _).mpr ⟨rfl,by ring⟩)

lemma no_critical (hq : P.q = P.k*P.p) (hs : P.s = P.r*P.k) : False := by
  have hv : E.point (-P.k) 1 0 ≠ 0 := E.point_ne (Or.inr (Or.inl one_ne_zero))
  have hw : E.point 0 0 1 ≠ 0 := E.point_ne (Or.inr (Or.inr one_ne_zero))
  apply no_two_cycle P.table.sq.base.finite hv hw
  · rw [P.edge,hq]
    exact ⟨by ring,by ring,by ring⟩
  · rw [P.edge,hs]
    exact ⟨by ring,by ring,by ring⟩

lemma return_b : ∃ v, v ≠ 0 ∧ tensorVecQ E.a v ∈ opKerQ h ∧ tensorVecQ v E.b ∈ opKerQ h := by
  obtain ⟨v,hv,h₁,h₂⟩ := common_zero P.Y (lastEval E.b S)
  refine ⟨v,hv,(P.edge_a _).mpr ((ev_comm _ _).trans h₁),?_⟩
  rw [P.table.edge',E.zb,mul_zero,lastEval_tensor,E.by0,zero_smul,map_zero,ev_comm v,h₂]
  exact ⟨rfl,rfl,rfl⟩

lemma p_nonzero (hs : P.s = 0) : P.p ≠ 0 := by
  intro h₀
  obtain ⟨v,hv,he,hf⟩ := P.return_b
  have hd : E.point 0 0 1 ≠ 0 := E.point_ne (Or.inr (Or.inr one_ne_zero))
  exact no_four_cycle P.table.sq.base.finite E.na hv E.nb hd he hf
    ((P.out_b _ _ _).mpr ⟨rfl,by rw [h₀]; ring⟩)
    ((P.into_a _ _ _).mpr ⟨rfl,by rw [hs]; ring⟩)


/-- The tested form L is either y or Y. Its coordinates on b,a,d
are respectively B,A,C. -/
def Test (P : ProdForm h z E S) (A B C : ℂ) : Prop :=
  (A = 1 ∧ B = 0 ∧ C = 0) ∨ (A = P.l ∧ B = P.k ∧ C = P.q)

lemma test_nz {A B C : ℂ} (ht : P.Test A B C) : A ≠ 0 := by
  rcases ht with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
  · exact one_ne_zero
  · exact P.nz

lemma test_zero {A B C : ℂ} (ht : P.Test A B C) (hz : A*P.s-C*P.l = 0) :
    A = 1 ∧ B = 0 ∧ C = 0 ∧ P.s = 0 := by
  rcases ht with ⟨rfl,rfl,rfl⟩ | ⟨rfl,_,rfl⟩
  · rw [one_mul,zero_mul,sub_zero] at hz
    exact ⟨rfl,rfl,rfl,hz⟩
  · exact (P.s_ne_q (mul_left_cancel₀ P.nz ((sub_eq_zero.mp hz).trans (mul_comm _ _)))).elim

lemma test_cancel {A B C : ℂ} (ht : P.Test A B C) (hk : A-B*P.k = 0)
    (hs : A*P.s-C*P.l = (A*P.r-C*P.k)*P.k) : P.s = P.r*P.k := by
  rcases ht with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rw [zero_mul,sub_zero] at hk
    exact (one_ne_zero hk).elim
  · apply mul_left_cancel₀ P.nz
    linear_combination hs + P.q * hk

/-- Four scalar rows suffice in the nonsingular case. H and D are
the b- and d-coordinates of the unknown multiplier. -/
lemma scalar_exclusion {A B C H D f g : ℂ} (ht : P.Test A B C) (hg : g ≠ 0)
    (h₁ : (A-B*P.k)*H = f) (h₂ : (A*P.p-B*P.q)*H = f*P.r)
    (h₃ : (A*P.r-C*P.k)*H = g) (h₄ : (A*P.r-C*P.k)*D = g*P.p)
    (h₅ : (A*P.s-C*P.l)*H = g*P.k) (h₆ : (A*P.s-C*P.l)*D = g*P.q) : False := by
  have hc : A*P.r-C*P.k ≠ 0 := fun he => hg (by rw [← h₃,he,zero_mul])
  have hh : H ≠ 0 := fun he => hg (by rw [← h₃,he,mul_zero])
  have hd : D = H*P.p := by
    apply mul_left_cancel₀ hc
    rw [← mul_assoc,h₃,h₄]
  have hq : P.q = P.k*P.p := by
    apply mul_left_cancel₀ hg
    rw [← h₆,hd,← mul_assoc,h₅,mul_assoc]
  have he : A*P.s-C*P.l = (A*P.r-C*P.k)*P.k := by
    apply mul_right_cancel₀ hh
    rw [h₅]
    linear_combination -P.k * h₃
  have hf : f * (P.p-P.r) = 0 := by
    rw [hq] at h₂
    linear_combination h₂ - P.p * h₁
  have hk := (mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr P.p_ne_r)
  have hx : A-B*P.k = 0 := (mul_eq_zero.mp (h₁.trans hk)).resolve_right hh
  exact P.no_critical hq (P.test_cancel ht hx he)

/-- The singular row forces s=0 and hence p nonzero. The x- and
y-components of the other comparison then determine the multiplier. -/
lemma singular_exclusion {u : V} {c f g : ℂ} (hs : P.s = 0)
    (h₁ : u = c • E.y + f • P.X) (h₂ : P.p • u = g • z + f • P.Z) : u = 0 := by
  have hb := congrArg (ev E.b) h₁
  rw [map_add,map_smul,map_smul,E.by0,P.Xb,smul_zero,zero_add,smul_eq_mul,mul_one] at hb
  have hb' := congrArg (ev E.b) h₂
  rw [map_smul,map_add,map_smul,map_smul,E.bz,P.Zb,smul_zero,zero_add,hb,
    smul_eq_mul,smul_eq_mul,mul_comm P.p] at hb'
  have hf : f = 0 := by
    by_contra hn
    exact P.p_ne_r (mul_left_cancel₀ hn hb')
  rw [hf,zero_smul,add_zero] at h₁ h₂
  have ha := congrArg (ev E.a) h₂
  rw [h₁,map_smul,map_smul,map_smul,E.ay,E.az,smul_zero,smul_eq_mul,smul_eq_mul,mul_one] at ha
  rw [h₁,(mul_eq_zero.mp ha).resolve_left (P.p_nonzero hs),zero_smul]

end ProdForm
end
end QR3
end PU2
