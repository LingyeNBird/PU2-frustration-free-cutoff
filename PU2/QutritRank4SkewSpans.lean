module

public import PU2.QutritRank4SkewNormal

@[expose] public section


/-!
# Six normal words and the cubic and quartic tests

Once the common cubic kernel vanishes it suffices to prepend either
commuting letter. This gives a uniform six-word spanning list in both
degrees for a monic binary quadratic, also for a square after exchanging
the letters. The split binary relation has a separate cubic list.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
noncomputable section

variable {E : Type*} [Ring E] [Algebra ℂ E] {x y z U V W : E}
    {h : TwoQuditOp 3} {e : Frame} {a b : ℂ} {l m : Lin} {c p q : Quad}

def blocks (x y U V W : E) : Fin 6 → E :=
  ![x*U,y*U,x*V,y*V,x*W,y*W]

def cubicList (x y z w : E) : Fin 6 → E := blocks x y (x*x) (x*z) (z*w)
def quarticList (x y z w : E) : Fin 6 → E := blocks x y (x*(x*x)) (x*(x*z)) (x*(z*w))

/-- The monic relation in its word form. -/
def Recurs (x y : E) (a b : ℂ) : Prop := y*y = a • (x*y) + b • (x*x)

lemma Model.recurs (D : Model x y z (monic a b) l m p q) : Recurs x y a b := by
  have he := D.rel
  simp only [monic,Quad.val,neg_smul,one_smul] at he
  unfold Recurs
  rw [eq_neg_of_add_eq_zero_right he]
  abel

lemma Model.xx (D : Model x y z sqX l m p q) : x*x = 0 := by
  simpa [Quad.val,sqX] using D.rel

lemma Model.split (D : Model x y z xy l m p q) : x*y = 0 := by
  simpa [Quad.val,xy] using D.rel

lemma Recurs.step (hr : Recurs x y a b) (hc : x*y = y*x) (U : E) :
    y*(y*U) = a • (y*(x*U)) + b • (x*(x*U)) := by
  rw [← mul_assoc,show y*y = _ from hr,add_mul,smul_mul_assoc,smul_mul_assoc,hc,
    mul_assoc,mul_assoc]

lemma Recurs.two (hr : Recurs x y a b) (hc : x*y = y*x)
    (f : E →ₗ[ℂ] ℂ) (U : E) (hx : f (x*(x*U)) = 0) (hy : f (y*(x*U)) = 0) :
    f (x*(y*U)) = 0 ∧ f (y*(y*U)) = 0 := by
  rw [← move hc,hr.step hc,map_add,map_smul,map_smul,hx,hy,smul_zero,smul_zero,add_zero]
  exact ⟨rfl,rfl⟩

lemma Recurs.cubics (hr : Recurs x y a b) (hc : x*y = y*x) (f : E →ₗ[ℂ] ℂ)
    (hx : f (x*(x*x)) = 0) (hy : f (y*(x*x)) = 0) :
    f (x*(x*y)) = 0 ∧ f (y*(x*y)) = 0 ∧ f (x*(y*y)) = 0 ∧ f (y*(y*y)) = 0 := by
  have hh := hr.two hc f x hx hy
  rw [← hc] at hh
  exact ⟨hh.1,hh.2,hr.two hc f y hh.1 hh.2⟩

lemma Recurs.quartics (hr : Recurs x y a b) (hc : x*y = y*x)
    (f : E →ₗ[ℂ] ℂ) {w : E} (hf : ∀ i, f (quarticList x y z w i) = 0)
    (i : Fin 6) :
    f (x*cubicList x y z w i) = 0 ∧ f (y*cubicList x y z w i) = 0 := by
  fin_cases i
  · exact ⟨hf 0,hf 1⟩
  · exact hr.two hc f (x*x) (hf 0) (hf 1)
  · exact ⟨hf 2,hf 3⟩
  · exact hr.two hc f (x*z) (hf 2) (hf 3)
  · exact ⟨hf 4,hf 5⟩
  · exact hr.two hc f (z*w) (hf 4) (hf 5)

lemma Table.monic_three (D : Table h e (monic a b) l m p q) :
    Covers h 3 (cubicList (gen h e.a) (gen h e.b) (gen h e.c) (gen h e.b)) := by
  apply cover_two D.cover_pairs (by decide) (D.joint_zero (Or.inl one_ne_zero))
  intro f hf i
  have hr := D.model.recurs
  have hc := D.model.comm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hr.cubics hc f (hf 0) (hf 1)
  fin_cases i
  · exact ⟨hf 0,hf 1⟩
  · exact ⟨h₁,h₂⟩
  · exact ⟨h₃,h₄⟩
  · exact ⟨hf 2,hf 3⟩
  · exact hr.two hc f (gen h e.c) (hf 2) (hf 3)
  · exact ⟨hf 4,hf 5⟩

lemma Table.monic_four (D : Table h e (monic a b) l m p q) :
    Covers h 4 (quarticList (gen h e.a) (gen h e.b) (gen h e.c) (gen h e.b)) := by
  apply cover_two D.monic_three (by decide) (D.joint_zero (Or.inl one_ne_zero))
  exact fun f hf i => D.model.recurs.quartics D.model.comm f hf i

lemma Model.square_recurs (D : Model x y z sqX l m p q) : Recurs y x 0 0 := by
  rw [Recurs,D.xx,zero_smul,zero_smul,zero_add]

lemma Table.square_three (D : Table h e sqX l m p q) (hl : l.b = 0) (hp : p.c ≠ 0) :
    Covers h 3 (cubicList (gen h e.b) (gen h e.a) (gen h e.c) (gen h e.b)) := by
  apply cover_two D.cover_pairs (by decide) (D.joint_zero (Or.inr ⟨hl,hp⟩))
  intro f hf i
  have hr := D.model.square_recurs
  have hc := D.model.comm.symm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hr.cubics hc f (hf 0) (hf 1)
  rw [hc] at h₁ h₂
  fin_cases i
  · exact ⟨h₄,h₃⟩
  · exact ⟨h₂,h₁⟩
  · exact ⟨hf 1,hf 0⟩
  · exact (hr.two hc f (gen h e.c) (hf 2) (hf 3)).symm
  · exact ⟨hf 3,hf 2⟩
  · exact ⟨hf 5,hf 4⟩

lemma Table.square_four (D : Table h e sqX l m p q) (hl : l.b = 0) (hp : p.c ≠ 0) :
    Covers h 4 (quarticList (gen h e.b) (gen h e.a) (gen h e.c) (gen h e.b)) := by
  apply cover_two (D.square_three hl hp) (by decide) (D.joint_zero (Or.inr ⟨hl,hp⟩))
  exact fun f hf i => (D.model.square_recurs.quartics D.model.comm.symm f hf i).symm

def splitList (x y z : E) : Fin 6 → E :=
  ![x*(x*x),y*(y*y),x*(x*z),y*(y*z),x*(z*y),y*(z*y)]

lemma split_covers_aux (hxy : x*y = 0) (hyx : y*x = 0) (f : E →ₗ[ℂ] ℂ)
    (hf : ∀ i, f (splitList x y z i) = 0) (i : Fin 6) :
    f (x*sixPairs x y z i) = 0 ∧ f (y*sixPairs x y z i) = 0 := by
  have hx (u : E) : f (x*(y*u)) = 0 := by rw [← mul_assoc,hxy,zero_mul,map_zero]
  have hy (u : E) : f (y*(x*u)) = 0 := by rw [← mul_assoc,hyx,zero_mul,map_zero]
  fin_cases i
  · exact ⟨hf 0,hy _⟩
  · have he : f (x*(x*y)) = 0 := by rw [hxy,mul_zero,map_zero]
    exact ⟨he,hy _⟩
  · exact ⟨hx _,hf 1⟩
  · exact ⟨hf 2,hy _⟩
  · exact ⟨hx _,hf 3⟩
  · exact ⟨hf 4,hf 5⟩

lemma Table.split_three (D : Table h e xy l m p q) (hl : l.b = 0) (hp : p.c ≠ 0) :
    Covers h 3 (splitList (gen h e.a) (gen h e.b) (gen h e.c)) := by
  apply cover_two D.cover_pairs (by decide) (D.joint_zero (Or.inr ⟨hl,hp⟩))
  exact fun f hf i =>
    split_covers_aux D.model.split (D.model.comm.symm.trans D.model.split) f hf i

/-- Arbitrary dual coordinates on six cubic words. -/
def IndependentSix (w : Fin 6 → E) : Prop :=
  ∀ a b c d e f : ℂ, ∃ φ : E →ₗ[ℂ] ℂ,
    φ (w 0) = a ∧ φ (w 1) = b ∧ φ (w 2) = c ∧ φ (w 3) = d ∧ φ (w 4) = e ∧ φ (w 5) = f

lemma Forced.independent (H : Forced h) {w : Fin 6 → WAlg h} (hw : Covers h 3 w) :
    IndependentSix w := by
  intro a b c d e f
  obtain ⟨φ,hφ⟩ := hw.dual H.three.ge ![a,b,c,d,e,f]
  exact ⟨φ,hφ 0,hφ 1,hφ 2,hφ 3,hφ 4,hφ 5⟩

omit [Algebra ℂ E] in
lemma vanish_xyy (hxy : x*y = 0) : x*(y*y) = 0 := by rw [← mul_assoc,hxy,zero_mul]

lemma Model.split_obstruction (D : Model x y z xy l m p q)
    (hi : IndependentSix (splitList x y z)) (hl : l.b = 0) (hp : p.c ≠ 0) : False := by
  have hz : z*(x*y) = 0 := by rw [D.split,mul_zero]
  rw [← mul_assoc,D.zx] at hz
  have he : l.a • (x*(z*y)) + p.c • (y*(y*y)) = 0 := by
    simpa only [Lin.val,Quad.val,hl,D.split,zero_smul,smul_zero,add_zero,zero_add,add_mul,
      smul_mul_assoc,mul_assoc,mul_zero,zero_mul] using hz
  obtain ⟨φ,_,h₁,_,_,h₄,_⟩ := hi 0 1 0 0 0 0
  have hv := congrArg φ he
  change φ (y*(y*y)) = 1 at h₁
  change φ (x*(z*y)) = 0 at h₄
  simp [h₁,h₄,hp] at hv

lemma Model.square_mixed (D : Model x y z sqX l m p q) (hl : l.b = 0) :
    z*x = l.a • (x*z) + p.b • (x*y) + p.c • (y*y) := by
  rw [D.zx]
  simp only [Lin.val,Quad.val,hl,zero_smul,add_zero,D.xx,smul_zero,zero_add,
    smul_mul_assoc,add_assoc]

lemma Model.square_coefficient (D : Model x y z sqX l m p q)
    (hi : IndependentSix (cubicList y x z y)) (hl : l.b = 0) (hp : p.c ≠ 0) :
    l.a = -1 := by
  have hm := D.square_mixed hl
  have he : z*(x*x) = 0 := by rw [D.xx,mul_zero]
  rw [← mul_assoc,hm] at he
  have hxy : x*(y*x) = 0 := by rw [← D.comm,← mul_assoc,D.xx,zero_mul]
  have hyx : y*(y*x) = x*(y*y) := by rw [← D.comm,move D.comm]
  have hx : x*(x*y) = 0 := by rw [← mul_assoc,D.xx,zero_mul]
  have ht : x*(x*z) = 0 := by rw [← mul_assoc,D.xx,zero_mul]
  simp only [add_mul,smul_mul_assoc,mul_assoc,hm,mul_add,mul_smul_comm,hxy,hyx,hx,ht,
    smul_zero,zero_add,add_zero] at he
  obtain ⟨φ,_,h₁,_,_,_,_⟩ := hi 0 1 0 0 0 0
  change φ (x*(y*y)) = 1 at h₁
  have hu := congrArg φ he
  simp only [map_add,map_smul,map_zero,smul_eq_mul,h₁,mul_one] at hu
  apply mul_right_cancel₀ hp
  linear_combination hu

theorem singular_reduction (hs : SingularCase) :
    ∃ (h : TwoQuditOp 3) (e : Frame) (m : Lin) (p q : Quad),
      Forced h ∧ Table h e sqX ⟨-1,0⟩ m p q ∧ m.b ≠ 0 ∧ p.c ≠ 0 := by
  obtain ⟨h,e,c,l,m,p,q,H,D,hc,hl,hm,hp⟩ := hs
  rcases hc with rfl | rfl
  · exact (D.model.split_obstruction (H.independent (D.split_three hl hp)) hl hp).elim
  · have ha := D.model.square_coefficient (H.independent (D.square_three hl hp)) hl hp
    have he : l = ⟨-1,0⟩ := by cases l; exact Lin.mk.injEq .. |>.mpr ⟨ha,hl⟩
    exact ⟨h,e,m,p,q,H,he ▸ D,hm,hp⟩


/-- An error vector records one homogeneous identity on a list of words. -/
def Error (w : Fin 6 → E) (u : Qudit 6) : Prop :=
  ∀ φ : E →ₗ[ℂ] ℂ, ev u (fun i => φ (w i)) = 0

def OneError (w : Fin 6 → E) : Prop :=
  ∀ u v, Error w u → Error w v → ∀ s t, ev u s * ev v t = ev u t * ev v s

lemma Error.range {w : Fin 6 → WAlg h} {u : Qudit 6} (he : Error w u) :
    LinearMap.range (coordinates 4 w) ≤ LinearMap.ker (ev u) := by
  rintro _ ⟨Φ,rfl⟩
  exact LinearMap.mem_ker.mpr (he (coeffAt (singleton h 4 Φ) 0 ![]))

lemma Forced.range {w : Fin 6 → WAlg h} (H : Forced h) (hw : Covers h 4 w)
    {u : Qudit 6} (he : Error w u) (hu : u ≠ 0) :
    LinearMap.range (coordinates 4 w) = LinearMap.ker (ev u) := by
  apply Submodule.eq_of_le_of_finrank_eq he.range
  rw [LinearMap.finrank_range_of_inj hw.injective,H.four]
  have hh := LinearMap.finrank_range_add_finrank_ker (ev u)
  rw [LinearMap.range_eq_top.mpr (ev_surjective hu),finrank_top,Module.finrank_self,
    Module.finrank_fin_fun] at hh
  omega

/-- The six normal words in degree four can have only one independent
relation. The test permits arbitrary probes, including evaluations on
the two coordinates of a binary quadratic quotient. -/
lemma Forced.one_error {w : Fin 6 → WAlg h} (H : Forced h) (hw : Covers h 4 w) :
    OneError w := by
  intro u v hu hv s t
  by_cases hne : u = 0
  · simp [hne,ev_apply]
  have he : ev u s • t - ev u t • s ∈ LinearMap.range (coordinates 4 w) := by
    rw [H.range hw hu hne,LinearMap.mem_ker,map_sub,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul,mul_comm,sub_self]
  have ht := LinearMap.mem_ker.mp (hv.range he)
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at ht
  exact ht

lemma error_of_sum {w : Fin 6 → E} {u : Qudit 6}
    (he : ∑ i, u i • w i = 0) : Error w u := by
  intro φ
  have hh := congrArg φ he
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hh
  exact hh

lemma error_of_six {w : Fin 6 → E} {a b c d e f : ℂ}
    (he : a • w 0 + b • w 1 + c • w 2 + d • w 3 + e • w 4 + f • w 5 = 0) :
    Error w ![a,b,c,d,e,f] := by
  intro φ
  rw [ev_apply,sum_six]
  have hh := congrArg φ he
  simp only [map_add,map_smul,smul_eq_mul,map_zero] at hh
  exact hh

lemma OneError.minor {w : Fin 6 → E} (H : OneError w) {u v : Qudit 6}
    (hu : Error w u) (hv : Error w v) (i j : Fin 6) :
    u i * v j = u j * v i := by
  simpa only [ev_single] using H u v hu hv (Pi.single i 1) (Pi.single j 1)

end
end QSkew
end PU2
