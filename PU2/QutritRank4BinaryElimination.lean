module

public import PU2.QutritRank4SkewAlternatives

@[expose] public section


/-!
# Binary elimination by successive linear factors

If a homogeneous cubic vanishes on two commuting operators and every
projective root admits an additional vanishing equation of degree n
nonzero at that root, all pure binary words of degree n+2 vanish.
The result also holds for a system of equations of degree at most n.
We remove the factors one at a time, so multiplicities cause no issue.
-/

namespace PU2
namespace QSkew
noncomputable section

variable {E : Type*} [Ring E] {x y z U V W : E} {m n : ℕ}

/-- All ways to put n binary letters on the left of w give zero. -/
def Dead (x y : E) : ℕ → E → Prop
  | 0, w => w = 0
  | n+1, w => Dead x y n (x*w) ∧ Dead x y n (y*w)

lemma Dead.zero (x y : E) (n : ℕ) : Dead x y n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Dead,mul_zero,ih,and_self]

lemma Dead.later (hd : Dead x y m W) (hl : m ≤ n) : Dead x y n W := by
  induction m generalizing n W with
  | zero => rw [Dead] at hd; rw [hd]; exact Dead.zero _ _ _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Dead] at hd ⊢
      exact ⟨ih hd.1 (by omega),ih hd.2 (by omega)⟩

lemma Dead.power (hd : Dead x y n W) (a b : ℕ) (he : n ≤ a+b) :
    x^a * (y^b * W) = 0 := by
  have hh := hd.later he
  clear hd he
  induction b generalizing W with
  | zero =>
    rw [pow_zero,one_mul]
    induction a generalizing W with
    | zero => rw [pow_zero,one_mul]; exact hh
    | succ a ih =>
      rw [pow_succ,mul_assoc]
      rw [Dead] at hh
      exact ih hh.1
  | succ b ih =>
    rw [pow_succ,mul_assoc]
    change Dead x y (a+b+1) W at hh
    rw [Dead] at hh
    exact ih hh.2

lemma Dead.right (hd : Dead x y n W) (v : E) : Dead x y n (W*v) := by
  induction n generalizing W with
  | zero => rw [Dead] at hd ⊢; rw [hd,zero_mul]
  | succ n ih =>
    rw [Dead] at hd ⊢
    rw [← mul_assoc,← mul_assoc]
    exact ⟨ih hd.1,ih hd.2⟩

variable [Algebra ℂ E] {s t : ℂ} {T : E}


omit [Algebra ℂ E] in
lemma Dead.add (hu : Dead x y n U) (hv : Dead x y n V) : Dead x y n (U+V) := by
  induction n generalizing U V with
  | zero => rw [Dead] at hu hv ⊢; rw [hu,hv,add_zero]
  | succ n ih =>
    rw [Dead] at hu hv ⊢
    rw [mul_add,mul_add]
    exact ⟨ih hu.1 hv.1,ih hu.2 hv.2⟩

lemma Dead.smul (hu : Dead x y n U) (c : ℂ) : Dead x y n (c • U) := by
  induction n generalizing U with
  | zero => rw [Dead] at hu ⊢; rw [hu,smul_zero]
  | succ n ih =>
    rw [Dead] at hu ⊢
    rw [mul_smul_comm,mul_smul_comm]
    exact ⟨ih hu.1,ih hu.2⟩

lemma Dead.sub (hu : Dead x y n U) (hv : Dead x y n V) : Dead x y n (U-V) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ V]
  exact hu.add (hv.smul _)

lemma Dead.unscale {a : ℂ} (hu : Dead x y n (a • U)) (ha : a ≠ 0) : Dead x y n U := by
  have he := hu.smul a⁻¹
  rwa [inv_smul_smul₀ ha] at he

/-- Each degree n pure expression consumes n of the remaining letters. -/
def Pure (x y : E) (n : ℕ) (U : E) : Prop :=
  ∀ ⦃W : E⦄ ⦃k : ℕ⦄, Dead x y (k+n) W → Dead x y k (U*W)

omit [Algebra ℂ E] in
lemma Pure.left (x y : E) : Pure x y 1 x := by
  intro W k hd
  rw [Dead] at hd
  exact hd.1

omit [Algebra ℂ E] in
lemma Pure.right (x y : E) : Pure x y 1 y := by
  intro W k hd
  rw [Dead] at hd
  exact hd.2

lemma Pure.smul (hu : Pure x y n U) (c : ℂ) : Pure x y n (c • U) := by
  intro W k hd
  rw [smul_mul_assoc]
  exact (hu hd).smul _

omit [Algebra ℂ E] in
lemma Pure.mul (hu : Pure x y n U) (hv : Pure x y m V) : Pure x y (n+m) (U*V) := by
  intro W k hd
  rw [← Nat.add_assoc] at hd
  rw [mul_assoc]
  exact hu (hv hd)

omit [Algebra ℂ E] in
lemma Pure.add (hu : Pure x y n U) (hv : Pure x y n V) : Pure x y n (U+V) := by
  intro W k hd
  rw [add_mul]
  exact (hu hd).add (hv hd)

lemma Pure.sub (hu : Pure x y n U) (hv : Pure x y n V) : Pure x y n (U-V) := by
  intro W k hd
  rw [sub_mul]
  exact (hu hd).sub (hv hd)

omit [Algebra ℂ E] in
lemma Pure.pow (hT : Pure x y 1 T) (n : ℕ) : Pure x y n (T^n) := by
  induction n with
  | zero => intro W k hd; rwa [pow_zero,one_mul]
  | succ n ih => rw [pow_succ]; exact ih.mul hT

omit [Algebra ℂ E] in
lemma Pure.kill (hu : Pure x y n U) (hd : Dead x y n W) : U*W = 0 :=
  hu (k := 0) (by rwa [zero_add])

variable {L : E}

/-- Reduction modulo L. The error is a multiple of L and so vanishes
once sufficiently many more letters have been applied. -/
structure Mode (x y : E) (s t : ℂ) (T L : E) : Prop where
  pure : Pure x y 1 T
  comm : L*T = T*L
  left : ∀ {W : E} {k : ℕ}, Dead x y k (L*W) → Dead x y k (x*W - s • (T*W))
  right : ∀ {W : E} {k : ℕ}, Dead x y k (L*W) → Dead x y k (y*W - t • (T*W))

variable {H : Mode x y s t T L} {a b : ℂ}

lemma Mode.shift (H : Mode x y s t T L) (hd : Dead x y (m+n) (L*W)) :
    Dead x y m (L*(T^n*W)) := by
  have he : L*T^n = T^n*L := Commute.pow_right H.comm _
  rw [← mul_assoc,he,mul_assoc]
  exact H.pure.pow n hd

lemma Mode.first (H : Mode x y s t T L) (hd : Dead x y (m+n-1) (L*W))
    (ht : Dead x y m (T^n*W)) : Dead x y (m+n) W := by
  induction n generalizing W with
  | zero => rwa [pow_zero,one_mul] at ht
  | succ n ih =>
    rw [pow_succ,mul_assoc] at ht
    rw [show m + (n+1) - 1 = m+n by omega] at hd
    have hw : Dead x y (m+n-1) (L*(T*W)) := by
      rw [← mul_assoc,H.comm,mul_assoc]
      exact H.pure (hd.later (by omega))
    have hg := ih hw ht
    rw [Nat.add_succ,Dead]
    have hu := (H.left hd).add (hg.smul s)
    have hv := (H.right hd).add (hg.smul t)
    rw [sub_add_cancel] at hu hv
    exact ⟨hu,hv⟩

lemma mode_of_factor (hc : x*y = y*x) {l : Lin} (hl : l.nz) :
    ∃ T : E, Mode x y (-l.b) l.a T (l.val x y) := by
  rcases hl with ha | hb
  · refine ⟨l.a⁻¹ • y,(Pure.right x y).smul _,?_,?_,?_⟩
    · rw [mul_smul_comm,smul_mul_assoc,l.commute_r hc]
    · intro W k hd
      have he : x*W - (-l.b) • ((l.a⁻¹ • y)*W) = l.a⁻¹ • (l.val x y * W) := by
        rw [Lin.val,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
          smul_add,inv_smul_smul₀ ha,neg_smul,sub_neg_eq_add,smul_comm l.b]
      rw [he]
      exact hd.smul _
    · intro W k _
      rw [smul_mul_assoc,smul_inv_smul₀ ha,sub_self]
      exact Dead.zero _ _ _
  · refine ⟨(-l.b)⁻¹ • x,(Pure.left x y).smul _,?_,?_,?_⟩
    · rw [mul_smul_comm,smul_mul_assoc,l.commute_l hc]
    · intro W k _
      rw [smul_mul_assoc,smul_inv_smul₀ (neg_ne_zero.mpr hb),sub_self]
      exact Dead.zero _ _ _
    · intro W k hd
      have he : y*W - l.a • (((-l.b)⁻¹ • x)*W) = l.b⁻¹ • (l.val x y * W) := by
        rw [Lin.val,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
          smul_add,inv_smul_smul₀ hb,inv_neg,neg_smul,smul_neg,sub_neg_eq_add,
          smul_comm l.a,add_comm]
      rw [he]
      exact hd.smul _

/-- A homogeneous value together with its degree-controlled remainder. -/
structure Value (_H : Mode x y s t T L) (n : ℕ) (U : E) (a : ℂ) : Prop where
  pure : Pure x y n U
  pos : 1 ≤ n
  rem : ∀ {W : E} {k : ℕ}, Dead x y (k+n-1) (L*W) →
    Dead x y k (U*W - a • (T^n*W))

lemma Mode.xval (H : Mode x y s t T L) : Value H 1 x s := by
  refine ⟨Pure.left _ _,le_rfl,?_⟩
  intro W k hd
  rw [pow_one]
  exact H.left hd

lemma Mode.yval (H : Mode x y s t T L) : Value H 1 y t := by
  refine ⟨Pure.right _ _,le_rfl,?_⟩
  intro W k hd
  rw [pow_one]
  exact H.right hd

lemma Value.add (hu : Value H n U a) (hv : Value H n V b) :
    Value H n (U+V) (a+b) := by
  refine ⟨hu.pure.add hv.pure,hu.pos,?_⟩
  intro W k hd
  rw [add_mul,add_smul,add_sub_add_comm]
  exact (hu.rem hd).add (hv.rem hd)

lemma Value.sub (hu : Value H n U a) (hv : Value H n V b) :
    Value H n (U-V) (a-b) := by
  refine ⟨hu.pure.sub hv.pure,hu.pos,?_⟩
  intro W k hd
  rw [sub_mul,sub_smul,sub_sub_sub_comm]
  exact (hu.rem hd).sub (hv.rem hd)

lemma Value.smul (hu : Value H n U a) (c : ℂ) : Value H n (c • U) (c*a) := by
  refine ⟨hu.pure.smul _,hu.pos,?_⟩
  intro W k hd
  rw [smul_mul_assoc,← smul_smul,← smul_sub]
  exact (hu.rem hd).smul _

lemma Value.mul (hu : Value H n U a) (hv : Value H m V b) :
    Value H (n+m) (U*V) (a*b) := by
  have hn := hu.pos
  refine ⟨hu.pure.mul hv.pure,by omega,?_⟩
  intro W k hd
  have h₁ := hu.pure (k := k) (hv.rem (W := W) (hd.later (by omega)))
  have h₂ := (hu.rem (k := k) (H.shift (n := m) (W := W) (hd.later (by omega)))).smul b
  have hh := h₁.add h₂
  rw [mul_sub,mul_smul_comm,smul_sub,smul_smul,mul_comm b a,sub_add_sub_cancel] at hh
  rw [mul_assoc,pow_add,mul_assoc]
  exact hh

lemma Value.kills (hu : Value H n U a) (he : U = 0) (ha : a ≠ 0)
    (hd : Dead x y (m+n-1) (L*W)) : Dead x y (m+n) W := by
  have hh := hu.rem (k := m) hd
  rw [he,zero_mul,zero_sub,← neg_smul] at hh
  exact H.first hd (hh.unscale (neg_ne_zero.mpr ha))

lemma Mode.linear (H : Mode x y s t T L) (l : Lin) :
    Value H 1 (l.val x y) (l.atPair s t) :=
  (H.xval.smul l.a).add (H.yval.smul l.b)

lemma Mode.quad (H : Mode x y s t T L) (p : Quad) :
    Value H 2 (p.val x y) (p.atPair s t) := by
  rw [Quad.atPair,sq,sq,mul_assoc p.b]
  exact (((H.xval.mul H.xval).smul p.a).add ((H.xval.mul H.yval).smul p.b)).add
    ((H.yval.mul H.yval).smul p.c)

lemma Mode.cubic (H : Mode x y s t T L) (p : Cub) :
    Value H 3 (p.val x y) (p.atPair s t) := by
  have he : p.atPair s t = p.a*(s*(s*s)) + p.b*(s*(s*t)) +
      p.c*(s*(t*t)) + p.d*(t*(t*t)) := by unfold Cub.atPair; ring
  rw [he]
  exact ((((H.xval.mul (H.xval.mul H.xval)).smul p.a).add
    ((H.xval.mul (H.xval.mul H.yval)).smul p.b)).add
    ((H.xval.mul (H.yval.mul H.yval)).smul p.c)).add
    ((H.yval.mul (H.yval.mul H.yval)).smul p.d)

/-- A root can be removed at total degree n or greater. -/
def Blocked (x y : E) (n : ℕ) (s t : ℂ) : Prop :=
  ∀ T L : E, Mode x y s t T L →
    ∀ {k : ℕ} {W : E}, n ≤ k → Dead x y (k-1) (L*W) → Dead x y k W

lemma Value.block (hu : Value H n U a) (he : U = 0) (ha : a ≠ 0)
    (hle : n ≤ m) (hd : Dead x y (m-1) (L*W)) : Dead x y m W := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+n := ⟨m-n,by omega⟩
  exact hu.kills he ha hd

lemma Blocked.cancel {l : Lin} (hb : Blocked x y n (-l.b) l.a) (hc : x*y = y*x)
    (hl : l.nz) (hle : n ≤ m) (hd : Dead x y (m-1) (l.val x y * W)) :
    Dead x y m W := by
  obtain ⟨T,hT⟩ := mode_of_factor hc hl
  exact hb T _ hT hle hd

theorem eliminate_three {l m r : Lin} (hc : x*y = y*x)
    (hl : l.nz) (hm : m.nz) (hr : r.nz)
    (he : l.val x y * (m.val x y * r.val x y) = 0)
    (hb : ∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) →
      l.atPair s t * (m.atPair s t * r.atPair s t) = 0 → Blocked x y n s t) :
    Dead x y (n+2) 1 := by
  have h₁ := hb _ _ (Lin.root_nz hl) (by unfold Lin.atPair; ring)
  have h₂ := hb _ _ (Lin.root_nz hm) (by unfold Lin.atPair; ring)
  have h₃ := hb _ _ (Lin.root_nz hr) (by unfold Lin.atPair; ring)
  apply h₃.cancel hc hr (by omega)
  rw [mul_one]
  apply h₂.cancel hc hm (by omega)
  apply h₁.cancel hc hl (by omega)
  rw [he]
  exact Dead.zero _ _ _

theorem binary_elimination {p : Cub} (hc : x*y = y*x)
    (hp : p.nz) (he : p.val x y = 0)
    (hb : ∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) → p.atPair s t = 0 → Blocked x y n s t) :
    Dead x y (n+2) 1 := by
  obtain ⟨l,q,hl,hq,rfl⟩ := p.factor hp
  obtain ⟨m,r,hm,hr,rfl⟩ := q.factor hq
  rw [Lin.byQuad_val hc,Lin.times_val hc] at he
  apply eliminate_three hc hl hm hr he
  intro s t hn hst
  exact hb s t hn (by rw [Lin.byQuad_pair,Lin.times_pair]; exact hst)

end
end QSkew
end PU2
