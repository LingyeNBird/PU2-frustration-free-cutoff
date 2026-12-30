module

public import PU2.QutritRank4BinaryElimination

@[expose] public section


/-!
# Normal words in the separated case

When zx and yz are binary, each word has a reduction into pure binary
words and xⁱ z yʲ. The proof is by induction on length with an arbitrary
right argument. It includes the square rule and does not use a choice of
reduction order or uniqueness of the output.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
noncomputable section

variable {E : Type*} [Ring E] {x y z U V W : E} {m n : ℕ}

def Exhaust (x y z : E) : ℕ → E → Prop
  | 0,w => w = 0
  | n+1,w => Exhaust x y z n (x*w) ∧ Exhaust x y z n (y*w) ∧ Exhaust x y z n (z*w)

inductive Word (x y z : E) : ℕ → E → Prop
  | start : Word x y z 0 1
  | xstep {n : ℕ} {W : E} : Word x y z n W → Word x y z (n+1) (W*x)
  | ystep {n : ℕ} {W : E} : Word x y z n W → Word x y z (n+1) (W*y)
  | zstep {n : ℕ} {W : E} : Word x y z n W → Word x y z (n+1) (W*z)

lemma Exhaust.word (hd : Exhaust x y z n W) (hw : Word x y z n U) : U*W = 0 := by
  induction hw generalizing W with
  | start => rw [one_mul]; exact hd
  | xstep _ ih => rw [mul_assoc]; rw [Exhaust] at hd; exact ih hd.1
  | ystep _ ih => rw [mul_assoc]; rw [Exhaust] at hd; exact ih hd.2.1
  | zstep _ ih => rw [mul_assoc]; rw [Exhaust] at hd; exact ih hd.2.2

variable {h : TwoQuditOp 3} {e : Frame}

abbrev FrameWord (h : TwoQuditOp 3) (e : Frame) :=
  Word (gen h e.a) (gen h e.b) (gen h e.c)

lemma words_zero (ψ : Series h) (hz : ∀ U, FrameWord h e n U → readAt ψ m U = 0) :
    ψ (m+n) = 0 := by
  induction n generalizing m with
  | zero => exact hz 1 .start
  | succ n ih =>
    rw [show m + (n+1) = m+1+n by omega]
    apply ih
    intro U hU
    apply read_gen_zero
    intro v
    obtain ⟨a,b,c,rfl⟩ := e.expansion v
    have hx := hz _ hU.xstep
    have hy := hz _ hU.ystep
    have hw := hz _ hU.zstep
    rw [read_append] at hx hy hw
    rw [cut_add,cut_add,cut_smul,cut_smul,cut_smul,hx,hy,hw,smul_zero,smul_zero,
      smul_zero,zero_add,zero_add]

theorem no_live_words
    (hd : Exhaust (gen h e.a) (gen h e.b) (gen h e.c) n 1) : ¬ IsFF1DOpenQ h n := by
  rintro ⟨φ,hφ,hg⟩
  let Φ : GS h n := ⟨φ,hg⟩
  have he (U : WAlg h) (hw : FrameWord h e n U) : U = 0 := by
    simpa only [mul_one] using hd.word hw
  have hh := words_zero (m := 0) (e := e) (n := n) (singleton h n Φ) (by
    intro U hw
    rw [he U hw,map_zero])
  rw [zero_add,singleton_at] at hh
  exact hφ (congrArg Subtype.val hh)

lemma Dead.of_power (hc : x*y = y*x)
    (hp : ∀ i j : ℕ, i+j = n → x^i * (y^j * W) = 0) : Dead x y n W := by
  induction n generalizing W with
  | zero =>
    have he := hp 0 0 rfl
    rwa [pow_zero,pow_zero,one_mul,one_mul] at he
  | succ n ih =>
    rw [Dead]
    constructor
    · apply ih
      intro i j hij
      have hh : x * y^j = y^j * x := Commute.pow_right hc j
      rw [← mul_assoc (y^j),← hh,mul_assoc x,← mul_assoc,← pow_succ]
      exact hp _ _ (by omega)
    · apply ih
      intro i j hij
      rw [← mul_assoc (y^j),← pow_succ]
      exact hp _ _ (by omega)

lemma Dead.left_power (hd : Dead x y (n+m) W) : Dead x y n (x^m*W) :=
  (Pure.left x y).pow m hd

lemma Dead.right_power (hd : Dead x y (n+m) W) : Dead x y n (y^m*W) :=
  (Pure.right x y).pow m hd

/-- Only these coefficients remain after the separated rules. -/
structure Strip (x y z : E) (n : ℕ) (W : E) : Prop where
  bin : Dead x y n W
  single : ∀ i j : ℕ, i+j+1 = n → x^i * (z * (y^j * W)) = 0

lemma Strip.right (hd : Strip x y z (n+1) W) : Strip x y z n (y*W) := by
  have hh := hd.bin
  rw [Dead] at hh
  refine ⟨hh.2,?_⟩
  intro i j he
  rw [← mul_assoc (y^j),← pow_succ]
  exact hd.single i (j+1) (by omega)

lemma Strip.left (hd : Strip x y z (n+1) W) (hc : x*y = y*x)
    (hp : Pure x y 2 (z*x)) : Strip x y z n (x*W) := by
  have hh := hd.bin
  rw [Dead] at hh
  refine ⟨hh.1,?_⟩
  intro i j he
  have ht : x * y^j = y^j * x := Commute.pow_right hc j
  rw [← mul_assoc (y^j),← ht,mul_assoc,← mul_assoc z]
  have hg := hp (k := i) ((Pure.right x y).pow j (W := W)
    (hd.bin.later (by omega)))
  simpa only [pow_zero,one_mul] using hg.power i 0 (by omega)

lemma Strip.add (hd : Strip x y z n U) (he : Strip x y z n V) : Strip x y z n (U+V) := by
  refine ⟨hd.bin.add he.bin,?_⟩
  intro i j hi
  simp only [mul_add,hd.single i j hi,he.single i j hi,add_zero]

variable [Algebra ℂ E] {p q r : Quad} {A B : ℂ}

lemma Strip.smul (hd : Strip x y z n U) (c : ℂ) : Strip x y z n (c • U) := by
  refine ⟨hd.bin.smul c,?_⟩
  intro i j hi
  simp only [mul_smul_comm,hd.single i j hi,smul_zero]

lemma Quad.pure (p : Quad) (x y : E) : Pure x y 2 (p.val x y) :=
  ((((Pure.left x y).mul (Pure.left x y)).smul p.a).add
    (((Pure.left x y).mul (Pure.right x y)).smul p.b)).add
    (((Pure.right x y).mul (Pure.right x y)).smul p.c)

lemma Cub.pure (p : Cub) (x y : E) : Pure x y 3 (p.val x y) := by
  have hu := Pure.left x y
  have hv := Pure.right x y
  exact ((((hu.mul (hu.mul hu)).smul p.a).add ((hu.mul (hu.mul hv)).smul p.b)).add
    ((hu.mul (hv.mul hv)).smul p.c)).add ((hv.mul (hv.mul hv)).smul p.d)

lemma Strip.quad (hd : Strip x y z (n+2) W) (hc : x*y = y*x)
    (hp : Pure x y 2 (z*x)) (q : Quad) : Strip x y z n (q.val x y * W) := by
  simp only [Quad.val,add_mul,smul_mul_assoc,mul_assoc]
  exact ((((hd.left hc hp).left hc hp).smul _).add
    ((hd.right.left hc hp).smul _)).add (hd.right.right.smul _)

omit [Algebra ℂ E] in
lemma Strip.after_z_bin (hd : Strip x y z (n+1) W) (hc : x*y = y*x)
    (hq : Pure x y 2 (y*z)) : Dead x y n (z*W) := by
  apply Dead.of_power hc
  intro i j he
  cases j with
  | zero => rw [pow_zero,one_mul]; simpa only [pow_zero,one_mul] using hd.single i 0 (by omega)
  | succ j =>
    rw [pow_succ,mul_assoc (y^j),← mul_assoc y]
    exact (hq (k := i+j) (hd.bin.later (by omega))).power i j le_rfl

lemma Strip.after_z_initial (hd : Strip x y z (n+2) W)
    (hl : Laws x y z x y p q r A B) : x^n * (z * (z*W)) = 0 := by
  have ht := (r.pure x y) (k := n) hd.bin
  have hh := ht.power n 0 (by omega)
  rw [pow_zero,one_mul] at hh
  have hu := hd.single (n+1) 0 (by omega)
  rw [pow_succ,mul_assoc,pow_zero,one_mul] at hu
  have hv := hd.single n 1 (by omega)
  rw [pow_one] at hv
  rw [← mul_assoc z,hl.zz]
  simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,mul_assoc,hh,hu,hv,
    smul_zero,add_zero]

lemma Strip.after_z (hd : Strip x y z (n+1) W)
    (hl : Laws x y z x y p q r A B) : Strip x y z n (z*W) := by
  have hp : Pure x y 2 (z*x) := hl.zx.symm ▸ p.pure x y
  have hq : Pure x y 2 (y*z) := hl.vz.symm ▸ q.pure x y
  refine ⟨hd.after_z_bin hl.comm hq,?_⟩
  intro i j he
  cases j with
  | zero =>
    rw [pow_zero,one_mul]
    subst n
    exact hd.after_z_initial hl
  | succ j =>
    subst n
    rw [pow_succ,mul_assoc (y^j),← mul_assoc y,hl.vz]
    exact (hd.quad hl.comm hp q).single i j (by omega)

theorem Strip.exhaust (hd : Strip x y z n W)
    (hl : Laws x y z x y p q r A B) : Exhaust x y z n W := by
  induction n generalizing W with
  | zero => exact hd.bin
  | succ n ih =>
    have hp : Pure x y 2 (z*x) := hl.zx.symm ▸ p.pure x y
    rw [Exhaust]
    exact ⟨ih (hd.left hl.comm hp),ih hd.right,ih (hd.after_z hl)⟩

omit [Algebra ℂ E] in
lemma Dead.mono_left {i j k : ℕ} (hd : Dead x y n 1) (hp : Pure x y k U)
    (he : n ≤ i+k+j) : x^i * (U * y^j) = 0 := by
  have hh := hp (k := i) ((Pure.right x y).pow j (W := 1) (hd.later he))
  rw [mul_one] at hh
  simpa only [pow_zero,one_mul] using hh.power i 0 (by omega)

omit [Algebra ℂ E] in
lemma mixed_left {i j k : ℕ} (hd : Dead x y n 1) (hp : Pure x y (k+1) (x^k*z))
    (hi : k ≤ i) (he : n ≤ i+j+1) : x^i * (z*y^j) = 0 := by
  obtain ⟨l,rfl⟩ : ∃ l, i = l+k := ⟨i-k,by omega⟩
  rw [pow_add,mul_assoc,← mul_assoc (x^k)]
  exact hd.mono_left hp (by omega)

omit [Algebra ℂ E] in
lemma mixed_right {i j k : ℕ} (hd : Dead x y n 1) (hp : Pure x y (k+1) (z*y^k))
    (hj : k ≤ j) (he : n ≤ i+j+1) : x^i * (z*y^j) = 0 := by
  obtain ⟨l,rfl⟩ : ∃ l, j = k+l := ⟨j-k,by omega⟩
  rw [pow_add,← mul_assoc z]
  exact hd.mono_left hp (by omega)

/-- In particular it suffices to reduce xᵃz and zyᵇ to binary words
if a+b is at most n. -/
theorem separate_bound {i j : ℕ} (hd : Dead x y n 1)
    (hl : Laws x y z x y p q r A B)
    (hp : Pure x y (i+1) (x^i*z)) (hq : Pure x y (j+1) (z*y^j))
    (he : i+j ≤ n) : Exhaust x y z n 1 := by
  apply Strip.exhaust _ hl
  refine ⟨hd,?_⟩
  intro a b hab
  rw [mul_one]
  by_cases hi : i ≤ a
  · exact mixed_left hd hp hi hab.ge
  · exact mixed_right hd hq (by omega) hab.ge


lemma Pure.unscale {c : ℂ} (hu : Pure x y m (c • U)) (hc : c ≠ 0) : Pure x y m U := by
  have hh := hu.smul c⁻¹
  rwa [inv_smul_smul₀ hc] at hh

omit [Algebra ℂ E] in
lemma Pure.trivial (x y : E) (m : ℕ) : Pure x y m 0 := by
  intro W k _
  rw [zero_mul]
  exact Dead.zero _ _ _

lemma Lin.pure (l : Lin) (x y : E) : Pure x y 1 (l.val x y) :=
  ((Pure.left x y).smul l.a).add ((Pure.right x y).smul l.b)

/-- The left overlap with the square when the two letters differ. -/
lemma Laws.xx_z (L : Laws x y z x y p q r A B) :
    q.a • (x^2*z) = y*r.val x y + (A-q.b) • (x*q.val x y) +
      (B-q.c) • (y*q.val x y) := by
  have he : q.val x y * z = y * (z*z) := by rw [← L.vz,mul_assoc]
  have hl : q.val x y * z = q.a • (x^2*z) + q.b • (x*q.val x y) +
      q.c • (y*q.val x y) := by
    conv_lhs => unfold Quad.val
    simp only [add_mul,smul_mul_assoc,mul_assoc,sq,L.vz]
  have hr : y * (z*z) = y*r.val x y + A • (x*q.val x y) + B • (y*q.val x y) := by
    rw [L.zz,mul_add,mul_add,mul_smul_comm,mul_smul_comm,move L.comm,L.vz,
      ← mul_assoc y z,L.vz,q.commute_r L.comm]
  rw [hl,hr] at he
  calc
    _ = q.a • (x^2*z) + q.b • (x*q.val x y) + q.c • (y*q.val x y) -
        q.b • (x*q.val x y) - q.c • (y*q.val x y) := by abel
    _ = _ := by rw [he]; module

lemma Laws.z_yy (L : Laws x y z x y p q r A B) :
    p.c • (z*y^2) = r.val x y*x + (A-p.a) • (x*p.val x y) +
      (B-p.b) • (y*p.val x y) := by
  have he : z * p.val x y = (z*z)*x := by rw [← L.zx,mul_assoc]
  have hl : z * p.val x y = p.a • (x*p.val x y) + p.b • (y*p.val x y) +
      p.c • (z*y^2) := by
    conv_lhs => unfold Quad.val
    simp only [mul_add,mul_smul_comm,← mul_assoc,L.zx,p.commute_l L.comm,
      p.commute_r L.comm,sq]
  have hr : z*z*x = r.val x y*x + A • (x*p.val x y) + B • (y*p.val x y) := by
    rw [L.zz,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc x z,L.zx,
      mul_assoc z y,← L.comm,← mul_assoc z x,L.zx,p.commute_r L.comm]
  rw [hl,hr] at he
  calc
    _ = p.a • (x*p.val x y) + p.b • (y*p.val x y) + p.c • (z*y^2) -
        p.a • (x*p.val x y) - p.b • (y*p.val x y) := by abel
    _ = _ := by rw [he]; module

lemma Laws.left_pure (L : Laws x y z x y p q r A B) (ha : q.a ≠ 0) :
    Pure x y 3 (x^2*z) := by
  apply Pure.unscale _ ha
  rw [L.xx_z]
  exact (((Pure.right x y).mul (r.pure x y)).add
    (((Pure.left x y).mul (q.pure x y)).smul _)).add
    (((Pure.right x y).mul (q.pure x y)).smul _)

lemma Laws.right_pure (L : Laws x y z x y p q r A B) (hc : p.c ≠ 0) :
    Pure x y 3 (z*y^2) := by
  apply Pure.unscale _ hc
  rw [L.z_yy]
  exact (((r.pure x y).mul (Pure.left x y)).add
    (((Pure.left x y).mul (p.pure x y)).smul _)).add
    (((Pure.right x y).mul (p.pure x y)).smul _)

end
end QSkew
end PU2
