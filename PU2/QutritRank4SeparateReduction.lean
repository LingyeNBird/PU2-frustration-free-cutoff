module

public import PU2.QutritRank4SeparateWords

@[expose] public section


/-!
# Separated rules on distinct directions

Two overlaps give binary equations of degrees three and four. If the
two relevant axial coefficients are nonzero, their only possible
common roots would give forbidden scalar solutions. Otherwise an affine
change of the third letter puts the first mixed rule in the form zx = 0.
-/

namespace PU2
namespace QSkew
noncomputable section

variable {E : Type*} [Ring E] [Algebra ℂ E] {x y z U V : E} {n : ℕ}
    {p q r : Quad} {A B : ℂ}

def separateCubic (p q : Quad) := (Lin.Y.byQuad p).minus (Lin.X.byQuad q)

lemma separate_eval (p q : Quad) (s t : ℂ) :
    (separateCubic p q).atPair s t = t*p.atPair s t - s*q.atPair s t := by
  simp only [separateCubic,Cub.minus,Cub.atPair,Lin.byQuad,Lin.X,Lin.Y,Quad.atPair]
  ring

lemma Laws.cubic_zero (L : Laws x y z x y p q r A B) :
    (separateCubic p q).val x y = 0 := by
  rw [separateCubic,Cub.minus_val,Lin.byQuad_val L.comm,Lin.byQuad_val L.comm]
  simp only [Lin.X,Lin.Y,Lin.val,zero_smul,one_smul,zero_add,add_zero]
  rw [← q.commute_l L.comm,← L.vz,← L.zx,mul_assoc,sub_self]

lemma Laws.quartic_zero (L : Laws x y z x y p q r A B) :
    q.val x y * p.val x y -
      (y*(r.val x y*x) + A • (y*(x*p.val x y)) + B • (q.val x y*(y*x))) = 0 := by
  rw [sub_eq_zero,← L.vz,← L.zx]
  calc
    _ = y*(z*z*x) := by simp only [mul_assoc]
    _ = _ := by
      rw [L.zz]
      simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,mul_assoc]

lemma axial_nonzero {c t : ℂ} (hc : c ≠ 0) (ht : t ≠ 0) : t * (c * t^2) ≠ 0 :=
  mul_ne_zero ht (mul_ne_zero hc (pow_ne_zero _ ht))

lemma SeparateNoPoint.no_root (H : SeparateNoPoint p q r A B)
    (hp : p.c ≠ 0) (hq : q.a ≠ 0) {s t : ℂ} (hn : s ≠ 0 ∨ t ≠ 0)
    (hc : (separateCubic p q).atPair s t = 0) :
    q.atPair s t * p.atPair s t -
      (t*(r.atPair s t*s) + A*(t*(s*p.atPair s t)) + B*(q.atPair s t*(t*s))) ≠ 0 := by
  intro hf
  rw [separate_eval,sub_eq_zero] at hc
  have hs : s ≠ 0 := by
    intro he
    subst s
    have ht := hn.resolve_left (not_not.mpr rfl)
    exact axial_nonzero hp ht (by simpa [Quad.atPair] using hc)
  have ht : t ≠ 0 := by
    intro he
    subst t
    exact axial_nonzero hq hs (by simpa [Quad.atPair] using hc.symm)
  let w := p.atPair s t / s
  have h₁ : w*s = p.atPair s t := div_mul_cancel₀ _ hs
  have h₂ : t*w = q.atPair s t := by
    unfold w
    rw [← mul_div_assoc,hc,mul_div_cancel_left₀ _ hs]
  apply H s t w hn h₁ h₂
  rw [← h₁,← h₂] at hf
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  linear_combination hf

theorem Laws.separate_regular (L : Laws x y z x y p q r A B)
    (H : SeparateNoPoint p q r A B) (hp : p.c ≠ 0) (hq : q.a ≠ 0) :
    Exhaust x y z 6 1 := by
  have hn : (separateCubic p q).nz := by
    apply Or.inl
    simp [separateCubic,Cub.minus,Lin.byQuad,Lin.X,Lin.Y,hq]
  have hd : Dead x y 6 1 := by
    apply binary_elimination (n := 4) L.comm hn L.cubic_zero
    intro s t hst hc T F M k W hle he
    have hv := ((M.quad q).mul (M.quad p)).sub
      (((M.yval.mul ((M.quad r).mul M.xval)).add
        ((M.yval.mul (M.xval.mul (M.quad p))).smul A)).add
        (((M.quad q).mul (M.yval.mul M.xval)).smul B))
    exact hv.block L.quartic_zero (H.no_root hp hq hst hc) hle he
  exact separate_bound (i := 2) (j := 2) hd L (L.left_pure hq) (L.right_pure hp) (by decide)

omit [Algebra ℂ E] in
lemma Exhaust.add (hu : Exhaust x y z n U) (hv : Exhaust x y z n V) :
    Exhaust x y z n (U+V) := by
  induction n generalizing U V with
  | zero => rw [Exhaust] at hu hv ⊢; rw [hu,hv,add_zero]
  | succ n ih =>
    rw [Exhaust] at hu hv ⊢
    rw [mul_add,mul_add,mul_add]
    exact ⟨ih hu.1 hv.1,ih hu.2.1 hv.2.1,ih hu.2.2 hv.2.2⟩

lemma Exhaust.smul (hu : Exhaust x y z n U) (a : ℂ) : Exhaust x y z n (a • U) := by
  induction n generalizing U with
  | zero => rw [Exhaust] at hu ⊢; rw [hu,smul_zero]
  | succ n ih =>
    rw [Exhaust] at hu ⊢
    rw [mul_smul_comm,mul_smul_comm,mul_smul_comm]
    exact ⟨ih hu.1,ih hu.2.1,ih hu.2.2⟩

lemma Exhaust.unshift {l : Lin} (hu : Exhaust x y (z-l.val x y) n U) :
    Exhaust x y z n U := by
  induction n generalizing U with
  | zero => exact hu
  | succ n ih =>
    rw [Exhaust] at hu ⊢
    have h₁ := ih hu.1
    have h₂ := ih hu.2.1
    have h₃ := ih hu.2.2
    refine ⟨h₁,h₂,?_⟩
    have hl : Exhaust x y z n (l.val x y*U) := by
      rw [Lin.val,add_mul,smul_mul_assoc,smul_mul_assoc]
      exact (h₁.smul _).add (h₂.smul _)
    have hh := h₃.add hl
    rwa [sub_mul,sub_add_cancel] at hh

def Quad.empty : Quad := ⟨0,0,0⟩
def Quad.plus (p q : Quad) : Quad := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
def Quad.scaleBy (p : Quad) (a : ℂ) : Quad := ⟨a*p.a,a*p.b,a*p.c⟩
def Quad.head (p : Quad) : Lin := ⟨p.a,p.b⟩

lemma Quad.empty_val (x y : E) : empty.val x y = 0 := by
  simp [empty,val]

lemma Quad.empty_pair (s t : ℂ) : empty.atPair s t = 0 := by
  simp [empty,atPair]

lemma Quad.plus_val (p q : Quad) (x y : E) : (p.plus q).val x y = p.val x y + q.val x y := by
  unfold plus val
  module

lemma Quad.scale_val (p : Quad) (c : ℂ) (x y : E) : (p.scaleBy c).val x y = c • p.val x y := by
  unfold scaleBy val
  module

lemma Quad.plus_pair (p q : Quad) (s t : ℂ) :
    (p.plus q).atPair s t = p.atPair s t + q.atPair s t := by
  unfold plus atPair
  ring

lemma Quad.scale_pair (p : Quad) (a s t : ℂ) :
    (p.scaleBy a).atPair s t = a * p.atPair s t := by
  unfold scaleBy atPair
  ring

lemma Quad.head_times (hp : p.c = 0) : p = Lin.X.times p.head := by
  cases p
  simp [head,Lin.times,Lin.X] at hp ⊢
  exact hp

lemma Quad.head_pair (hp : p.c = 0) (s t : ℂ) : p.atPair s t = s * p.head.atPair s t := by
  simp only [Quad.atPair,Lin.atPair,Quad.head,hp]
  ring

lemma Quad.head_left (hp : p.c = 0) (hc : x*y = y*x) : p.val x y = p.head.val x y * x := by
  simp only [Quad.val,Lin.val,Quad.head,hp,zero_smul,add_zero,add_mul,smul_mul_assoc,← hc]

lemma Quad.head_right (hp : p.c = 0) (x y : E) : p.val x y = x * p.head.val x y := by
  simp only [Quad.val,Lin.val,Quad.head,hp,zero_smul,add_zero,mul_add,mul_smul_comm]

def shiftQ (p q : Quad) := q.minus (Lin.Y.times p.head)
def shiftR (p q r : Quad) (A B : ℂ) :=
  ((r.plus (p.scaleBy (A-p.a))).plus ((Lin.Y.times p.head).scaleBy B)).minus (q.scaleBy p.b)

lemma SeparateNoPoint.shift (H : SeparateNoPoint p q r A B) (hp : p.c = 0) :
    SeparateNoPoint .empty (shiftQ p q) (shiftR p q r A B) (A-p.a) (B-p.b) := by
  intro s t w hn h₀ h₁ h₂
  rw [Quad.empty_pair] at h₀
  simp only [shiftQ,shiftR,Quad.minus_pair,Quad.plus_pair,Quad.scale_pair,
    Lin.times_pair,Lin.Y,Lin.atPair,zero_mul,one_mul,zero_add,Quad.head] at h₁ h₂
  let l := p.a*s+p.b*t
  apply H s t (w+l) hn
  · rw [Quad.head_pair hp]
    unfold l
    simp only [Quad.head,Lin.atPair]
    linear_combination h₀
  · unfold l
    linear_combination h₁
  · unfold l
    rw [Quad.head_pair hp] at h₂
    simp only [Quad.head,Lin.atPair] at h₂
    linear_combination h₂ + p.a*h₀ + p.b*h₁

lemma Laws.shift (L : Laws x y z x y p q r A B) (hp : p.c = 0) :
    Laws x y (z-p.head.val x y) x y .empty (shiftQ p q) (shiftR p q r A B)
      (A-p.a) (B-p.b) := by
  have hx : (z-p.head.val x y)*x = 0 := by
    rw [sub_mul,L.zx,Quad.head_left hp L.comm,sub_self]
  have hy : y*(z-p.head.val x y) = (shiftQ p q).val x y := by
    simp only [shiftQ,Quad.minus_val,Lin.times_val L.comm,Lin.Y,Lin.val,zero_smul,
      one_smul,zero_add,mul_sub,L.vz]
  refine ⟨L.comm,by rw [hx,Quad.empty_val],hy,?_⟩
  have h₁ : (z-p.head.val x y)*p.head.val x y = p.b • ((z-p.head.val x y)*y) := by
    rw [show p.head.val x y = p.a • x + p.b • y from rfl] at hx ⊢
    rw [mul_add,mul_smul_comm,mul_smul_comm,hx,smul_zero,zero_add]
  have h₂ : p.head.val x y * z = p.a • (x*z) + p.b • q.val x y := by
    rw [show p.head.val x y = p.a • x + p.b • y from rfl,add_mul,smul_mul_assoc,
      smul_mul_assoc,L.vz]
  have h₃ : (Lin.Y.times p.head).val x y = p.head.val x y*y := by
    rw [Lin.times_val L.comm,p.head.commute_r L.comm]
    simp [Lin.Y,Lin.val]
  rw [mul_sub,h₁,sub_mul z _ z,L.zz,h₂,shiftR,Quad.minus_val,Quad.plus_val,Quad.plus_val,
    Quad.scale_val,Quad.scale_val,Quad.scale_val,h₃,Quad.head_right hp,
    mul_sub,sub_mul]
  module


/-- Overlap equations after the shift. -/
lemma Laws.zero_zx (L : Laws x y z x y .empty q r A B) : z*x = 0 :=
  L.zx.trans (Quad.empty_val x y)

lemma Laws.zero_xq (L : Laws x y z x y .empty q r A B) : x*q.val x y = 0 := by
  rw [← q.commute_l L.comm,← L.vz,mul_assoc,L.zero_zx,mul_zero]

lemma Laws.zero_xr (L : Laws x y z x y .empty q r A B) : x*r.val x y = 0 := by
  have hh : z*z*x = 0 := by rw [mul_assoc,L.zero_zx,mul_zero]
  rw [L.zz,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc x z,L.zero_zx,
    mul_assoc z y,← L.comm,← mul_assoc z x,L.zero_zx,mul_zero,zero_mul,smul_zero,
    smul_zero,add_zero,add_zero,r.commute_l L.comm] at hh
  exact hh

def Cub.plus (p q : Cub) : Cub := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩

lemma Cub.plus_val (p q : Cub) (x y : E) : (p.plus q).val x y = p.val x y + q.val x y := by
  unfold plus val
  module

def residual (q r : Quad) (A B : ℂ) : Cub :=
  (Lin.Y.byQuad r).plus ((Lin.mk (A-q.b) (B-q.c)).byQuad q)

lemma residual_eval (q r : Quad) (A B s t : ℂ) :
    (residual q r A B).atPair s t =
      t*r.atPair s t + ((A-q.b)*s + (B-q.c)*t)*q.atPair s t := by
  simp only [residual,Cub.atPair,Cub.plus,Lin.byQuad,Lin.Y,Quad.atPair]
  ring

lemma Laws.residual_val (L : Laws x y z x y p q r A B) :
    (residual q r A B).val x y = q.a • (x^2*z) := by
  rw [residual,Cub.plus_val,Lin.byQuad_val L.comm,Lin.byQuad_val L.comm,L.xx_z]
  simp only [Lin.Y,Lin.val,zero_smul,one_smul,zero_add,add_mul,smul_mul_assoc,add_assoc]

lemma Laws.residual_zero (L : Laws x y z x y .empty q r A B) :
    y * (residual q r A B).val x y = 0 := by
  rw [L.residual_val,mul_smul_comm,← mul_assoc y,← show x^2*y = y*x^2 from
    Commute.pow_left L.comm _,mul_assoc,L.vz,sq,mul_assoc,L.zero_xq,mul_zero,smul_zero]

lemma SeparateNoPoint.first (H : SeparateNoPoint .empty q r A B) : q.a ≠ 0 ∨ r.a ≠ 0 := by
  by_contra! he
  apply H 1 0 0 (Or.inl one_ne_zero) <;>
    simp [Quad.atPair,Quad.empty,he.1,he.2]

lemma SeparateNoPoint.last (H : SeparateNoPoint .empty q r A B) :
    (residual q r A B).d ≠ 0 := by
  have he := H 0 1 q.c (Or.inr one_ne_zero) (by simp [Quad.empty_pair])
    (by simp [Quad.atPair])
  simp only [residual,Cub.plus,Lin.byQuad,Lin.Y,one_mul]
  simp only [Quad.atPair,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero,zero_mul,one_pow,mul_one,zero_add,add_zero] at he
  intro hz
  apply he
  linear_combination -hz

end
end QSkew
end PU2
