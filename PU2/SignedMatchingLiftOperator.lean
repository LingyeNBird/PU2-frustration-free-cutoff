module

public import PU2.SignedMatchingLiftWords
public import PU2.InvolutiveYangBaxterExampleSpaces

@[expose] public section


/-!
# Complete signed matchings as orthogonal projectors

Each nontrivial orbit is a pair, with the same sign in both directions.
In a complete matching there are no monomial relations. We exhibit a
kernel vector taking value one at any prescribed computational coordinate.
-/
namespace PU2.MatchLift

open scoped Matrix ComplexOrder

noncomputable section

def Sign (u : ℂ) : Prop := u = 1 ∨ u = -1

lemma Sign.mul {u v : ℂ} (hu : Sign u) (hv : Sign v) : Sign (u*v) := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [Sign]

lemma Sign.star {u : ℂ} (hu : Sign u) : star u = u := by
  rcases hu with rfl|rfl <;> simp

lemma Sign.sq {u : ℂ} (hu : Sign u) : u*u = 1 := by
  rcases hu with rfl|rfl <;> simp

lemma Sign.nz {u : ℂ} (hu : Sign u) : u ≠ 0 := left_ne_zero_of_mul (hu.sq.trans_ne one_ne_zero)

structure Matching (X : Type) where
  ban : Pair X → Prop
  mate : Pair X → Pair X
  sign : Pair X → ℂ
  inv : Function.Involutive mate
  invariant : ∀ p, ban (mate p) ↔ ban p
  signs : ∀ p, Sign (sign p)
  same : ∀ p, sign (mate p) = sign p
  fixed : ∀ p, mate p = p → sign p = 1

namespace Matching

variable {X : Type} (M : Matching X)

def law : Law X where
  ok v := (∀ p, M.ban p → v p = 0) ∧
    ∀ p, ¬M.ban p → v p = M.sign p * v (M.mate p)
  zero := by simp

def Complete := (∀ p, ¬ M.ban p) ∧ ∀ p, M.mate p ≠ p

def Positive := ∀ p, M.sign p = 1

variable {M}

lemma State_zero {f : Amp X} (h : M.law.State f) (a b : X) (hban : M.ban (a,b))
    (l r : List X) : f (l ++ a :: b :: r) = 0 :=
  (h l r).1 _ hban

lemma State_eq {f : Amp X} (h : M.law.State f) (p : Pair X)
    (l r : List X) :
    f (l ++ p.1 :: p.2 :: r) =
    M.sign p * f (l ++ (M.mate p).1 :: (M.mate p).2 :: r) := by
  by_cases he : M.ban p
  · rw [State_zero h _ _ he,State_zero h _ _ ((M.invariant p).mpr he),mul_zero]
  exact (h l r).2 p he

variable (M) {d : ℕ} (e : X ≃ Fin d)

def U : TwoQuditOp d := Matrix.of fun p q =>
  let a := (e.symm p.1,e.symm p.2)
  if q = (e (M.mate a).1,e (M.mate a).2) then M.sign a else 0

def op := YB.proj (M.U e)

lemma U_apply (v : TwoQudit d) (a : Pair X) :
    (M.U e *ᵥ v) (e a.1,e a.2) =
      M.sign a * v (e (M.mate a).1,e (M.mate a).2) := by
  simp [U,Matrix.mulVec,dotProduct]

lemma U_square : M.U e * M.U e = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change (M.U e * M.U e) *ᵥ v = (1 : TwoQuditOp d) *ᵥ v
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  funext ⟨i,j⟩
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  rw [M.U_apply e _ (x,y),M.U_apply,M.inv _,M.same,← mul_assoc,(M.signs _).sq,one_mul]

lemma U_herm : (M.U e).IsHermitian := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  obtain ⟨u,rfl⟩ := e.surjective k
  obtain ⟨v,rfl⟩ := e.surjective l
  have he (a b : Pair X) : a = M.mate b ↔ b = M.mate a :=
    ⟨fun h => by rw [h,M.inv _],fun h => by rw [h,M.inv _]⟩
  classical
  have ht (a b : Pair X) : M.U e (e a.1,e a.2) (e b.1,e b.2) =
      if b = M.mate a then M.sign a else 0 := by
    simp [U,Prod.ext_iff]
  rw [Matrix.conjTranspose_apply,ht (u,v) (x,y),ht (x,y) (u,v)]
  by_cases hp : (u,v) = M.mate (x,y)
  · rw [ite_eq_left ((he _ _).mpr hp),ite_eq_left hp,hp,M.same,(M.signs _).star]
  · rw [ite_eq_right (mt (he _ _).mp hp),ite_eq_right hp,star_zero]

theorem psd : (M.op e).PosSemidef := YB.proj_psd (M.U_square e) (M.U_herm e)

variable {M}

theorem Complete.realizes (hc : M.Complete) : Realizes e M.law (M.op e) := by
  intro v
  rw [op,YB.proj_ker]
  change (M.U e-1) *ᵥ v = 0 ↔ _
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  constructor
  · intro he
    refine ⟨fun p hp => (hc.1 p hp).elim,fun p _ => ?_⟩
    exact (congrFun he.symm _).trans (M.U_apply e v p)
  · intro hv
    funext ⟨a,b⟩
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    exact (M.U_apply e v (x,y)).trans (hv.2 (x,y) (hc.1 _)).symm

theorem Complete.overlap (hc : M.Complete) (p : Fin d × Fin d) :
    ∃ v ∈ opKerQ (M.op e), v p = 1 := by
  let x : TwoQudit d := Pi.single p 1
  let u := M.U e
  refine ⟨x + u *ᵥ x,?_,?_⟩
  · rw [op,YB.proj_ker]
    change (u - 1) *ᵥ (x + u *ᵥ x) = 0
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,
      show u*u=1 from M.U_square e,Matrix.one_mulVec,add_comm,sub_self]
  · obtain ⟨a,b⟩ := p
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    have hne : (e (M.mate (i,j)).1,e (M.mate (i,j)).2) ≠ (e i,e j) := by
      intro he
      apply hc.2 (i,j)
      exact Prod.ext (e.injective (congrArg Prod.fst he)) (e.injective (congrArg Prod.snd he))
    rw [Pi.add_apply,show (u *ᵥ x) (e i,e j) = _ from M.U_apply e x (i,j),
      show x _ = 0 from Pi.single_eq_of_ne hne _,mul_zero,add_zero]
    exact Pi.single_eq_same _ _

theorem Complete.no_row (hc : M.Complete) (p : Fin d × Fin d) :
    Pi.single p (1:ℂ) ∉ rowSpaceQ (M.op e) := by
  intro he
  obtain ⟨v,hv,heq⟩ := hc.overlap e p
  have hh := (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp hv _ he
  simp [dotProduct,Pi.single_apply,heq] at hh

theorem Complete.rank (hc : M.Complete) :
    2 * Module.finrank ℂ (rowSpaceQ (M.op e)) = d*d := by
  have hz : (M.U e).trace = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ _
    obtain ⟨x,rfl⟩ := e.surjective i
    obtain ⟨y,rfl⟩ := e.surjective j
    have hn : ¬ (x = (M.mate (x,y)).1 ∧ y = (M.mate (x,y)).2) :=
      fun h => hc.2 (x,y) (Prod.ext h.1.symm h.2.symm)
    simp [U,hn]
  have hr : rowSpaceQ (M.op e) = LinearMap.range (M.op e)ᵀ.mulVecLin := rfl
  have hid : M.op e * M.op e = M.op e := by
    unfold op YB.proj
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,sub_mul,mul_sub,one_mul,one_mul,
      mul_sub,mul_one,M.U_square]
    module
  let T := (M.op e)ᵀ.mulVecLin
  have hp : LinearMap.IsProj (LinearMap.range T) T := by
    constructor
    · exact fun x => LinearMap.mem_range_self _ _
    · rintro _ ⟨x,rfl⟩
      change (M.op e)ᵀ *ᵥ ((M.op e)ᵀ *ᵥ x) = _
      rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,hid]
      rfl
  have he := hp.trace
  unfold T at he
  rw [Matrix.trace_mulVecLin_eq,Matrix.trace_transpose,← hr,op,YB.proj,
    Matrix.trace_smul,Matrix.trace_sub,hz,sub_zero] at he
  have he' : (2:ℂ) * Module.finrank ℂ (rowSpaceQ (M.op e)) = (d:ℂ)*d := by
    change (2:ℂ)⁻¹ • (1 : TwoQuditOp d).trace = (Module.finrank ℂ (rowSpaceQ (M.op e)) : ℂ) at he
    rw [← he]
    simp
  exact_mod_cast he'

end Matching

end

end PU2.MatchLift
