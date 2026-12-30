module

public import PU2.QutritRank4WordAlgebra
public import Mathlib.Tactic.Module

@[expose] public section


/-!
# Factoring binary forms on the commuting plane

We need homogeneous forms of degree at most three. An affine root and
one division give the factorizations including the root at infinity.
The evaluation identities hold in any complex associative algebra.
In the absence of a joint pair kernel the degree-six survival test
makes binary cubics independent.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
open scoped Matrix BigOperators
noncomputable section

structure Lin where
  a : ℂ
  b : ℂ

structure Quad where
  a : ℂ
  b : ℂ
  c : ℂ

structure Cub where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

def Lin.nz (l : Lin) : Prop := l.a ≠ 0 ∨ l.b ≠ 0
def Quad.nz (p : Quad) : Prop := p.a ≠ 0 ∨ p.b ≠ 0 ∨ p.c ≠ 0
def Cub.nz (q : Cub) : Prop := q.a ≠ 0 ∨ q.b ≠ 0 ∨ q.c ≠ 0 ∨ q.d ≠ 0

def Lin.val (l : Lin) {E : Type*} [AddCommGroup E] [Module ℂ E] (x y : E) :=
  l.a • x + l.b • y

def Quad.val (p : Quad) {A : Type*} [Ring A] [Algebra ℂ A] (x y : A) :=
  p.a • (x*x) + p.b • (x*y) + p.c • (y*y)

def Cub.val (q : Cub) {A : Type*} [Ring A] [Algebra ℂ A] (x y : A) :=
  q.a • (x*(x*x)) + q.b • (x*(x*y)) + q.c • (x*(y*y)) + q.d • (y*(y*y))

def Lin.atPair (l : Lin) (x y : ℂ) := l.a*x + l.b*y

def Quad.atPair (p : Quad) (x y : ℂ) := p.a*x^2 + p.b*x*y + p.c*y^2

def Cub.atPair (q : Cub) (x y : ℂ) := q.a*x^3 + q.b*x^2*y + q.c*x*y^2 + q.d*y^3

def Lin.times (l m : Lin) : Quad :=
  ⟨l.a*m.a,l.a*m.b+l.b*m.a,l.b*m.b⟩

def Lin.byQuad (l : Lin) (p : Quad) : Cub :=
  ⟨l.a*p.a,l.a*p.b+l.b*p.a,l.a*p.c+l.b*p.b,l.b*p.c⟩

def Lin.X : Lin := ⟨1,0⟩
def Lin.Y : Lin := ⟨0,1⟩

def Quad.minus (p q : Quad) : Quad := ⟨p.a-q.a,p.b-q.b,p.c-q.c⟩
def Cub.minus (p q : Cub) : Cub := ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩

lemma Lin.times_pair (l m : Lin) (x y : ℂ) :
    (l.times m).atPair x y = l.atPair x y * m.atPair x y := by
  simp only [times,Lin.atPair,Quad.atPair]
  ring

lemma Lin.byQuad_pair (l : Lin) (p : Quad) (x y : ℂ) :
    (l.byQuad p).atPair x y = l.atPair x y * p.atPair x y := by
  simp only [byQuad,Lin.atPair,Quad.atPair,Cub.atPair]
  ring

lemma Quad.root (p : Quad) : ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ p.atPair x y = 0 :=
  exists_quad_root_c2 p.a p.b p.c

lemma quad_root {a b c : ℂ} (hc : c ≠ 0) : ∃ t : ℂ, a + b*t + c*t^2 = 0 := by
  obtain ⟨x,y,hn,he⟩ := exists_quad_root_c2 a b c
  have hx : x ≠ 0 := by
    intro hz
    have hy := hn.resolve_left (not_not.mpr hz)
    simp [hz,hc,hy] at he
  refine ⟨y/x,?_⟩
  field_simp
  linear_combination he

lemma cube_root {a b c d : ℂ} (hd : d ≠ 0) :
    ∃ t : ℂ, a + b*t + c*t^2 + d*t^3 = 0 := by
  let P : Polynomial ℂ := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X^2 + Polynomial.C d * Polynomial.X^3
  have hdeg : P.degree ≠ 0 := by
    have he : P.coeff 3 = d := by simp [P]
    have hl : 3 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [he]; exact hd)
    intro hz
    have he' : P.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hz
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨t,?_⟩
  simpa [Polynomial.IsRoot.def,P] using ht

theorem Quad.factor (p : Quad) (hn : p.nz) :
    ∃ l m : Lin, l.nz ∧ m.nz ∧ p = l.times m := by
  obtain ⟨a,b,c⟩ := p
  by_cases hc : c = 0
  · subst c
    refine ⟨.X,⟨a,b⟩,Or.inl one_ne_zero,?_,?_⟩
    · simpa [Quad.nz,Lin.nz] using hn
    · simp [Lin.X,Lin.times]
  obtain ⟨t,ht⟩ := quad_root (a := a) (b := b) hc
  refine ⟨⟨-t,1⟩,⟨b+t*c,c⟩,Or.inr one_ne_zero,Or.inr hc,?_⟩
  simp only [Lin.times,mk.injEq]
  refine ⟨?_,?_,one_mul _ |>.symm⟩
  · linear_combination ht
  · ring

theorem Cub.factor (q : Cub) (hn : q.nz) :
    ∃ l : Lin, ∃ p : Quad, l.nz ∧ p.nz ∧ q = l.byQuad p := by
  obtain ⟨a,b,c,d⟩ := q
  by_cases hd : d = 0
  · subst d
    refine ⟨.X,⟨a,b,c⟩,Or.inl one_ne_zero,?_,?_⟩
    · simpa [Cub.nz,Quad.nz] using hn
    · simp [Lin.X,Lin.byQuad]
  obtain ⟨t,ht⟩ := cube_root (a := a) (b := b) (c := c) hd
  refine ⟨⟨-t,1⟩,⟨b+t*(c+t*d),c+t*d,d⟩,Or.inr one_ne_zero,Or.inr (Or.inr hd),?_⟩
  simp only [Lin.byQuad,mk.injEq]
  refine ⟨?_,?_,?_,one_mul _ |>.symm⟩
  · linear_combination ht
  · ring
  · ring

section Ring
variable {A : Type*} [Ring A] [Algebra ℂ A] {x y : A}

omit [Algebra ℂ A] in
lemma move (hc : x*y = y*x) (z : A) : y*(x*z) = x*(y*z) := by
  rw [← mul_assoc,← hc,mul_assoc]

lemma Lin.times_val (hc : x*y = y*x) (l m : Lin) :
    (l.times m).val x y = l.val x y * m.val x y := by
  simp only [Lin.times,Lin.val,Quad.val,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,← hc]
  module

lemma Lin.byQuad_val (hc : x*y = y*x) (l : Lin) (p : Quad) :
    (l.byQuad p).val x y = l.val x y * p.val x y := by
  simp only [Lin.byQuad,Lin.val,Quad.val,Cub.val,mul_add,add_mul,mul_smul_comm,
    smul_mul_assoc,move hc,← hc]
  module

lemma Quad.minus_val (p q : Quad) (x y : A) :
    (p.minus q).val x y = p.val x y - q.val x y := by
  unfold minus val
  module

lemma Cub.minus_val (p q : Cub) (x y : A) :
    (p.minus q).val x y = p.val x y - q.val x y := by
  unfold minus val
  module

lemma Quad.commute_l (hc : x*y = y*x) (p : Quad) :
    p.val x y * x = x * p.val x y := by
  simp only [Quad.val,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,mul_assoc,← hc,move hc]

lemma Quad.commute_r (hc : x*y = y*x) (p : Quad) :
    p.val x y * y = y * p.val x y := by
  simp only [Quad.val,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,mul_assoc,← hc,move hc]

lemma Quad.commute (hc : x*y = y*x) (p q : Quad) :
    p.val x y * q.val x y = q.val x y * p.val x y := by
  have hx := p.commute_l hc
  have hy := p.commute_r hc
  unfold Quad.val at hx hy ⊢
  exact (show Commute _ _ from
    ((Commute.smul_right (Commute.mul_right hx hx) q.a).add_right
      (Commute.smul_right (Commute.mul_right hx hy) q.b)).add_right
        (Commute.smul_right (Commute.mul_right hy hy) q.c))

/-- An algebraic condition on a commuting pair. -/
def FreeCubic (x y : A) : Prop := ∀ q : Cub, q.val x y = 0 → ¬ q.nz

lemma FreeCubic.eq {x y : A} (hf : FreeCubic x y) {p q : Cub}
    (he : p.val x y = q.val x y) : p = q := by
  have hz := hf (p.minus q) (by rw [Cub.minus_val,he,sub_self])
  simp only [Cub.nz,Cub.minus,ne_eq,not_or,not_not,sub_eq_zero] at hz
  cases p
  cases q
  exact Cub.mk.injEq .. |>.mpr hz

lemma FreeCubic.eq_at {x y : A} (hf : FreeCubic x y) (hc : x*y = y*x)
    {l m : Lin} {p q : Quad} (he : l.val x y * p.val x y = m.val x y * q.val x y)
    (u v : ℂ) : l.atPair u v * p.atPair u v = m.atPair u v * q.atPair u v := by
  rw [← Lin.byQuad_val hc,← Lin.byQuad_val hc] at he
  rw [← Lin.byQuad_pair,← Lin.byQuad_pair,hf.eq he]

end Ring

variable {h : TwoQuditOp 3} {x y : V}

lemma Lin.gen_val (l : Lin) (x y : V) (h : TwoQuditOp 3) :
    l.val (gen h x) (gen h y) = gen h (l.val x y) := by
  simp only [Lin.val,map_add,map_smul]

/-- Assumptions for the two-generator module case. -/
structure TwoRows (h : TwoQuditOp 3) (x y : V) : Prop where
  comm : Comm h x y
  li : LinearIndependent ℂ ![x,y]
  joint_zero : joint h 2 x y = ⊥
  finite : ¬ ∀ L, IsFF1DOpenQ h L
  live : IsFF1DOpenQ h 6

lemma TwoRows.inj (H : TwoRows h x y) {l : Lin} (hl : l.nz) {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (cut h n (l.val x y)) :=
  H.comm.injective H.li H.joint_zero H.finite hl hn

lemma TwoRows.triple (H : TwoRows h x y) (l m r : Lin) (hl : l.nz) (hm : m.nz) (hr : r.nz) :
    l.val (gen h x) (gen h y) * (m.val (gen h x) (gen h y) * r.val (gen h x) (gen h y)) ≠ 0 := by
  rw [Lin.gen_val,Lin.gen_val,Lin.gen_val,← mul_assoc]
  intro he
  obtain ⟨φ,hφ,hg⟩ := H.live
  let Φ : GS h 6 := ⟨φ,hg⟩
  have hh := congrArg (readAt (singleton h 6 Φ) 3) he
  rw [read_append,read_append,read_gen,singleton_at,map_zero] at hh
  have h₁ := H.inj hr (by decide : 3 ≤ 3) (hh.trans (map_zero _).symm)
  have h₂ := H.inj hm (by decide : 3 ≤ 4) (h₁.trans (map_zero _).symm)
  have h₃ := H.inj hl (by decide : 3 ≤ 5) (h₂.trans (map_zero _).symm)
  exact hφ (congrArg Subtype.val h₃)

theorem TwoRows.free (H : TwoRows h x y) : FreeCubic (gen h x) (gen h y) := by
  intro q he hq
  obtain ⟨l,p,hl,hp,rfl⟩ := q.factor hq
  obtain ⟨m,r,hm,hr,rfl⟩ := p.factor hp
  rw [Lin.byQuad_val H.comm.mul,Lin.times_val H.comm.mul] at he
  exact H.triple l m r hl hm hr he


/-- A second letter not vanishing at the root of l is injective on
the l-restricted space once the joint kernel is zero. -/
lemma TwoRows.cancel (H : TwoRows h x y) {l m : Lin} (hm : m.atPair (-l.b) l.a ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {Φ : GS h (n+1)}
    (h₁ : cut h n (l.val x y) Φ = 0) (h₂ : cut h n (m.val x y) Φ = 0) : Φ = 0 := by
  simp only [Lin.val,cut_add,cut_smul] at h₁ h₂
  have hx : cut h n x Φ = 0 := by
    have he : m.atPair (-l.b) l.a • cut h n x Φ = 0 := by
      calc
        _ = m.b • (l.a • cut h n x Φ + l.b • cut h n y Φ) -
            l.b • (m.a • cut h n x Φ + m.b • cut h n y Φ) := by
          unfold Lin.atPair
          module
        _ = 0 := by rw [h₁,h₂,smul_zero,smul_zero,sub_zero]
    exact (smul_eq_zero.mp he).resolve_left hm
  have hy : cut h n y Φ = 0 := by
    have he : m.atPair (-l.b) l.a • cut h n y Φ = 0 := by
      calc
        _ = l.a • (m.a • cut h n x Φ + m.b • cut h n y Φ) -
            m.a • (l.a • cut h n x Φ + l.b • cut h n y Φ) := by
          unfold Lin.atPair
          module
        _ = 0 := by rw [h₁,h₂,smul_zero,smul_zero,sub_zero]
    exact (smul_eq_zero.mp he).resolve_left hm
  have hh : Φ ∈ joint h (n+1) x y := ⟨LinearMap.mem_ker.mpr hx,LinearMap.mem_ker.mpr hy⟩
  rwa [joint_later (by decide) (show 2 ≤ n+1 by omega) H.joint_zero,Submodule.mem_bot] at hh

def RootFree (p q : Quad) : Prop :=
  ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) → p.atPair a b = 0 → q.atPair a b ≠ 0

lemma RootFree.symm {p q : Quad} (hr : RootFree p q) : RootFree q p :=
  fun a b hn hq hp => hr a b hn hp hq

lemma RootFree.nz {p q : Quad} (hr : RootFree p q) : p.nz := by
  obtain ⟨a,b,hn,he⟩ := q.root
  by_contra hbad
  simp only [Quad.nz,ne_eq,not_or,not_not] at hbad
  exact hr a b hn (by simp [Quad.atPair,hbad.1,hbad.2.1,hbad.2.2]) he

lemma Lin.root_nz {l : Lin} (hl : l.nz) : -l.b ≠ 0 ∨ l.a ≠ 0 :=
  hl.elim Or.inr (fun h => Or.inl (neg_ne_zero.mpr h))

/-- A root-free pair of quadrics cannot have both p² and pq zero.
After the common first three letters the remaining two factors of q
act injectively on the same restricted family. -/
theorem TwoRows.no_square_product (H : TwoRows h x y) {p q : Quad}
    (hr : RootFree p q)
    (hpp : p.val (gen h x) (gen h y) * p.val (gen h x) (gen h y) = 0)
    (hpq : p.val (gen h x) (gen h y) * q.val (gen h x) (gen h y) = 0) : False := by
  obtain ⟨l,m,hl,hm,rfl⟩ := p.factor hr.nz
  obtain ⟨u,v,_,_,rfl⟩ := q.factor hr.symm.nz
  have h₀ := hr (-m.b) m.a (Lin.root_nz hm) (by rw [Lin.times_pair]; unfold Lin.atPair; ring)
  rw [Lin.times_pair] at h₀
  have hu := left_ne_zero_of_mul h₀
  have hv := right_ne_zero_of_mul h₀
  rw [Lin.times_val H.comm.mul,Lin.times_val H.comm.mul,Lin.gen_val,Lin.gen_val,Lin.gen_val,
    Lin.gen_val,← mul_assoc] at hpq
  rw [Lin.times_val H.comm.mul,Lin.gen_val,Lin.gen_val,← mul_assoc] at hpp
  obtain ⟨φ,hφ,hg⟩ := H.live
  let Φ : GS h 6 := ⟨φ,hg⟩
  let Ψ := cut h 4 (m.val x y) (cut h 5 (l.val x y) Φ)
  let Θ := cut h 3 (l.val x y) Ψ
  have h₁ : cut h 2 (m.val x y) Θ = 0 := by
    have hh := congrArg (readAt (singleton h 6 Φ) 2) hpp
    simp only [read_append,read_gen,singleton_at,map_zero] at hh
    exact hh
  have h₂ : cut h 1 (v.val x y) (cut h 2 (u.val x y) Θ) = 0 := by
    have hh := congrArg (readAt (singleton h 6 Φ) 1)
      (show gen h (l.val x y) * (gen h (l.val x y) * gen h (m.val x y) *
        gen h (u.val x y) * gen h (v.val x y)) = 0 by rw [hpq,mul_zero])
    have hcomm : gen h (l.val x y) * gen h (m.val x y) =
        gen h (m.val x y) * gen h (l.val x y) := (H.comm.mixed _ _ _ _).mul
    rw [hcomm,← mul_assoc,← mul_assoc,← mul_assoc] at hh
    simp only [read_append,read_gen,singleton_at,map_zero] at hh
    exact hh
  have h₃ : cut h 1 (m.val x y) (cut h 2 (u.val x y) Θ) = 0 := by
    have he : Comm h (u.val x y) (m.val x y) := H.comm.mixed _ _ _ _
    rw [he.cuts,h₁,map_zero]
  have h₄ := H.cancel hu (by decide : 1 ≤ 2) h₁ (H.cancel hv (by decide) h₃ h₂)
  have h₅ : Ψ = 0 := H.inj hl (by decide : 3 ≤ 3) (h₄.trans (map_zero _).symm)
  have h₆ := H.inj hm (by decide : 3 ≤ 4) (h₅.trans (map_zero _).symm)
  have h₇ := H.inj hl (by decide : 3 ≤ 5) (h₆.trans (map_zero _).symm)
  exact hφ (congrArg Subtype.val h₇)

end
end QSkew
end PU2
