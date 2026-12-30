module

public import PU2.QutritRank5PeriodicContractions
public import Mathlib.Tactic.Module

@[expose] public section


/-!
# Normalized two by two pencils with double determinant

A single change of basis makes the traceless part of every pencil value
strictly upper triangular. The proof uses the polarized determinant, so it
also covers a pencil whose traceless part vanishes identically.
-/
namespace PU2.PeriodicFive

noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℂ E]

structure Frame (E : Type) [AddCommGroup E] [Module ℂ E] where
  e : E
  f : E
  indep : ∀ c d : ℂ, c • e + d • f = 0 → c = 0 ∧ d = 0
  covers : ∀ y : E, ∃ c d : ℂ, y = c • e + d • f

lemma Frame.left_ne (b : Frame E) : b.e ≠ 0 := by
  intro he
  exact one_ne_zero (b.indep 1 0 (by simp [he])).1

def Frame.exchange (b : Frame E) : Frame E where
  e := b.f
  f := b.e
  indep c d he := (b.indep d c ((add_comm _ _).trans he)).symm
  covers y := by
    obtain ⟨c,d,h⟩ := b.covers y
    exact ⟨d,c,h.trans (add_comm _ _)⟩

def Frame.shear (b : Frame E) (s : ℂ) : Frame E where
  e := b.e + s • b.f
  f := b.f
  indep c d he := by
    rw [smul_add,smul_smul,add_assoc,← add_smul] at he
    obtain ⟨rfl,h⟩ := b.indep _ _ he
    exact ⟨rfl,by simpa using h⟩
  covers y := by
    obtain ⟨c,d,h⟩ := b.covers y
    refine ⟨c,d-c*s,?_⟩
    rw [h,smul_add,smul_smul,add_assoc,← add_smul,add_sub_cancel]

def flag (T : V3 →ₗ[ℂ] Module.End ℂ E) (μ : V3 →ₗ[ℂ] ℂ) : Prop :=
  ∃ b : Frame E, ∃ ν : V3 →ₗ[ℂ] ℂ,
    ∀ x : V3, T x b.e = μ x • b.e ∧ T x b.f = μ x • b.f + ν x • b.e

structure Chart (T : V3 →ₗ[ℂ] Module.End ℂ E) where
  base : Frame E
  a : V3 →ₗ[ℂ] ℂ
  b : V3 →ₗ[ℂ] ℂ
  c : V3 →ₗ[ℂ] ℂ
  d : V3 →ₗ[ℂ] ℂ
  col1 : ∀ x, T x base.e = a x • base.e + c x • base.f
  col2 : ∀ x, T x base.f = b x • base.e + d x • base.f

def chartOfDim (T : V3 →ₗ[ℂ] Module.End ℂ E) (h : Module.finrank ℂ E = 2)
    [FiniteDimensional ℂ E] : Chart T := by
  let B := Module.finBasisOfFinrankEq ℂ E h
  have expansion (y : E) : (B.coord 0 y) • B 0 + (B.coord 1 y) • B 1 = y := by
    have he := B.sum_repr y
    rw [Fin.sum_univ_two] at he
    exact he
  let F : Frame E :=
    { e := B 0
      f := B 1
      indep := by
        intro c d he
        have h0 := congrArg (B.coord 0) he
        have h1 := congrArg (B.coord 1) he
        exact ⟨by simpa using h0,by simpa using h1⟩
      covers := fun y => ⟨_,_,(expansion y).symm⟩ }
  exact ⟨F,(B.coord 0).comp (T.flip F.e),(B.coord 0).comp (T.flip F.f),
    (B.coord 1).comp (T.flip F.e),(B.coord 1).comp (T.flip F.f),
    fun x => (expansion (T x F.e)).symm, fun x => (expansion (T x F.f)).symm⟩

namespace Chart

variable {T : V3 →ₗ[ℂ] Module.End ℂ E}

def quad (A : Chart T) : Form V3 where
  toFun x := A.a x • A.d - A.b x • A.c
  map_add' x y := by simp only [map_add,add_smul]; abel
  map_smul' r x := by simp [smul_sub,mul_smul]

lemma determinant (A : Chart T) (x y : V3) :
    A.quad x y = A.a x * A.d y - A.b x * A.c y := rfl

lemma singular (A : Chart T) (x : V3) (h : A.quad x x = 0) :
    ∃ y : E, y ≠ 0 ∧ T x y = 0 := by
  have q := A.determinant x x
  rw [h] at q
  have aux (r s : ℂ) (hn : ¬ (r = 0 ∧ s = 0))
      (h1 : r * A.a x + s * A.b x = 0)
      (h2 : r * A.c x + s * A.d x = 0) :
      ∃ y : E, y ≠ 0 ∧ T x y = 0 := by
    refine ⟨r • A.base.e + s • A.base.f, fun he => hn (A.base.indep r s he),?_⟩
    rw [map_add,map_smul,map_smul,A.col1,A.col2,smul_add,smul_add,
      smul_smul,smul_smul,smul_smul,smul_smul,add_add_add_comm,← add_smul,
      ← add_smul,h1,h2,zero_smul,zero_smul,add_zero]
  by_cases hab : A.b x = 0 ∧ A.a x = 0
  · by_cases hcd : A.d x = 0 ∧ A.c x = 0
    · exact ⟨A.base.e,A.base.left_ne,by rw [A.col1,hab.2,hcd.2];simp⟩
    · exact aux (A.d x) (-A.c x) (by simpa using hcd)
        (by linear_combination -q) (by ring)
  · exact aux (A.b x) (-A.a x) (by simpa using hab)
      (by ring) (by linear_combination q)

lemma at_one (A : Chart T) (u : V3) (hu : ∀ y, T u y = y) :
    A.a u = 1 ∧ A.b u = 0 ∧ A.c u = 0 ∧ A.d u = 1 := by
  have e1 := A.col1 u
  have e2 := A.col2 u
  rw [hu] at e1 e2
  obtain ⟨ha,hc⟩ := A.base.indep (A.a u - 1) (A.c u) (by
    rw [sub_smul,one_smul,sub_add_eq_add_sub,← e1,sub_self])
  obtain ⟨hb,hd⟩ := A.base.indep (A.b u) (A.d u - 1) (by
    rw [sub_smul,one_smul,← add_sub_assoc,← e2,sub_self])
  exact ⟨sub_eq_zero.mp ha,hb,hc,sub_eq_zero.mp hd⟩

lemma simultaneous (A : Chart T) (u : V3) (hu : ∀ y, T u y = y)
    (μ : V3 →ₗ[ℂ] ℂ) (hm : μ u = 1) (hq : ∀ x, A.quad x x = μ x ^ 2) :
    flag T μ := by
  obtain ⟨ha,hb,hc,hd⟩ := A.at_one u hu
  have tr (x : V3) : A.d x = 2*μ x - A.a x := by
    have he := hq (x+u)
    have hx := hq x
    rw [determinant] at he hx
    simp only [map_add,ha,hb,hc,hd,hm] at he
    linear_combination he - hx
  let p := A.a - μ
  have nil (x : V3) : p x ^ 2 + A.b x * A.c x = 0 := by
    have he := hq x
    rw [A.determinant,tr] at he
    change (A.a x - μ x)^2 + _ = _
    linear_combination -he
  by_cases hb' : ∀ x, A.b x = 0
  · refine ⟨A.base.exchange,A.c,fun x => ?_⟩
    have hx := nil x
    rw [hb' x,zero_mul,add_zero] at hx
    have hax : A.a x = μ x := sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hx)
    have hdx : A.d x = μ x := by rw [tr,hax]; ring
    change T x A.base.f = _ ∧ T x A.base.e = _
    rw [A.col2,A.col1,hb',hax,hdx,zero_smul,zero_add]
    exact ⟨rfl, rfl⟩
  · push Not at hb'
    obtain ⟨w,hw⟩ := hb'
    let s := -p w / A.b w
    have hs : p w = -s * A.b w := by unfold s;field_simp
    have hcw : A.c w = -(s^2) * A.b w := by
      apply mul_left_cancel₀ hw
      have he := nil w
      rw [hs] at he
      linear_combination he
    have pol (x) : A.c x = 2*s*p x + s^2*A.b x := by
      have h1 := nil (x+w)
      rw [map_add,map_add,map_add,hs,hcw] at h1
      apply mul_left_cancel₀ hw
      linear_combination h1 - nil x
    have hp (x) : p x = -s * A.b x := by
      have h1 := nil x
      rw [pol] at h1
      apply sub_eq_zero.mp
      apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      linear_combination h1
    refine ⟨A.base.shear s,A.b,fun x => ?_⟩
    have hax : A.a x = μ x - s*A.b x := by
      have ht : A.a x - μ x = -s * A.b x := hp x
      linear_combination ht
    have hdx : A.d x = μ x + s*A.b x := by rw [tr,hax];ring
    have hcx : A.c x = -(s^2) * A.b x := by rw [pol,hp];ring
    change T x (A.base.e+s•A.base.f) = μ x • (A.base.e+s•A.base.f) ∧
      T x A.base.f = μ x • A.base.f + A.b x • (A.base.e+s•A.base.f)
    rw [map_add,map_smul,A.col1,A.col2,hax,hdx,hcx]
    constructor <;> module

end Chart

end

end PU2.PeriodicFive
