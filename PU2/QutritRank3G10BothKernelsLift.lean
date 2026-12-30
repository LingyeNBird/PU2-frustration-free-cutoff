module

public import PU2.QutritRank3G10BothSecantLines
public import PU2.QutritRank3G10BothKernelsException

@[expose] public section


/-!
# Dual lifting for the two multiplication kernels

Represent a homogeneous element by a linear functional on the ground
space. The first bond in the x,y,z frame gives the three lift
coordinates simultaneously. In particular a lift modulo the z row
requires matching only the first two coordinates.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Twin
namespace Kernel
variable {E : Axes z} {b c p q r s i j a d l m₀ : ℂ}

abbrev A (h : TwoQuditOp 3) (n : ℕ) := Dual ℂ (GS h n)

def pre (x : V) : A h n →ₗ[ℂ] A h (n+1) where
  toFun f := f.comp (cut h n x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma apply_pre (x : V) (f : A h n) (Φ : GS h (n+1)) : pre x f Φ = f (cut h n x Φ) := rfl

lemma pre_add (x y : V) (f : A h n) : pre (x+y) f = pre x f + pre y f := by
  apply LinearMap.ext
  intro Φ
  rw [LinearMap.add_apply,apply_pre,apply_pre,apply_pre,cut_add,map_add]

lemma pre_sub (x y : V) (f : A h n) : pre (x-y) f = pre x f - pre y f := by
  apply LinearMap.ext
  intro Φ
  change f (headCut Φ (x-y)) = f (headCut Φ x) - f (headCut Φ y)
  rw [map_sub,map_sub]

lemma pre_scale (x : V) (a : ℂ) (f : A h n) : pre (a • x) f = a • pre x f := by
  apply LinearMap.ext
  intro Φ
  change f (headCut Φ (a • x)) = a • f (headCut Φ x)
  rw [map_smul,map_smul]

def P' (E : Axes z) (b p q : ℂ) := p • E.y + σ b p q • z
def P₀ (E : Axes z) (b p q : ℂ) := (p-1) • E.y + σ b p q • z
def C₀ (E : Axes z) (b c : ℂ) := (c-b) • E.x + b • E.y

lemma pre_P' (f : A h n) : pre (P' E b p q) f = p • pre E.y f + σ b p q • pre z f := by
  rw [P',pre_add,pre_scale,pre_scale]

lemma pre_P₀ (f : A h n) :
    pre (P₀ E b p q) f = (p-1) • pre E.y f + σ b p q • pre z f := by
  rw [P₀,pre_add,pre_scale,pre_scale]

lemma pre_C₀ (f : A h n) : pre (C₀ E b c) f = (c-b) • pre E.x f + b • pre E.y f := by
  rw [C₀,pre_add,pre_scale,pre_scale]

lemma pre_W (f : A h n) :
    pre (W E b) f = pre E.y f - pre E.x f - b • pre z f := by
  rw [W,pre_sub,pre_sub,pre_scale]

lemma pre_lam (f : A h n) :
    pre (lam E p q) f = p • pre E.x f + q • pre z f := by
  rw [lam,pre_add,pre_scale,pre_scale]

lemma split_P (f : A h n) : pre (P' E b p q) f = p • pre (W E b) f + pre (lam E p q) f := by
  rw [pre_P',pre_W,pre_lam,σ]
  module

abbrev Triple (h : TwoQuditOp 3) (n : ℕ) := GS h n × GS h n × GS h n

def putX (h : TwoQuditOp 3) (n : ℕ) : GS h n →ₗ[ℂ] Triple h n where
  toFun u := (u,0,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def putY (h : TwoQuditOp 3) (n : ℕ) : GS h n →ₗ[ℂ] Triple h n where
  toFun u := (0,u,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def putZ (h : TwoQuditOp 3) (n : ℕ) : GS h n →ₗ[ℂ] Triple h n where
  toFun u := (0,0,u)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def add₃ (I J K : A h n) : Dual ℂ (Triple h n) where
  toFun u := I u.1 + J u.2.1 + K u.2.2
  map_add' u v := by simp; abel
  map_smul' c u := by simp [mul_add]

lemma triplet (g : Dual ℂ (Triple h n)) (u v w : GS h n) :
    g (u,v,w) = (g.comp (putX h n)) u + (g.comp (putY h n)) v + (g.comp (putZ h n)) w := by
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,← map_add,← map_add]
  simp [putX,putY,putZ]

def defects (E : Axes z) (b c p q : ℂ) (n : ℕ) :
    Triple h (n+1) →ₗ[ℂ] Triple h n where
  toFun u :=
    (cut h n (W E b) u.1 - c • cut h n E.x u.2.2,
      cut h n E.y (u.2.1 - u.2.2 - p • u.1) - σ b p q • cut h n z u.1,
      cut h n z u.2.2)
  map_add' u v := by
    rw [Prod.ext_iff,Prod.ext_iff]
    simp only [Prod.fst_add,Prod.snd_add,map_add,map_sub,map_smul,smul_add]
    exact ⟨by abel,by abel,trivial⟩
  map_smul' k u := by
    rw [Prod.ext_iff,Prod.ext_iff]
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,map_sub,RingHom.id_apply]
    exact ⟨by module,by module,trivial⟩

lemma defect_zero {F G H : GS h (n+1)} :
    defects E b c p q n (F,G,H) = 0 ↔ Slots E b c p q F G H := by
  rw [Prod.ext_iff,Prod.ext_iff]
  change ((_ - _) = 0 ∧ (_ - _) = 0 ∧ _ = 0) ↔ _
  rw [sub_eq_zero,sub_eq_zero]
  exact ⟨fun he => ⟨he.2.2,he.1,he.2.1⟩,fun he => ⟨he.xw,he.wy,he.zz⟩⟩

variable (D : Chart h z E b c p q)
include D

lemma lift {I J K : A h (n+1)} (he : pre E.x I + pre E.y J + pre z K = 0) :
    ∃ U T S : A h n, I = pre (W E b) U - pre (P' E b p q) T ∧
      J = pre E.y T ∧ K = pre z S - c • pre E.x U - pre E.y T := by
  have hf : ∀ t, defects E b c p q n t = (0 : Triple h n) → add₃ I J K t = 0 := by
    rintro ⟨F,G,H⟩ hm
    obtain ⟨Φ,hx,hy,hz⟩ := D.produce (defect_zero.mp hm)
    have hh := LinearMap.congr_fun he Φ
    simp only [LinearMap.add_apply,apply_pre,hx,hy,hz,LinearMap.zero_apply] at hh
    exact hh
  obtain ⟨g,hg⟩ := Head.factor_linear _ _ hf
  refine ⟨g.comp (putX h n),g.comp (putY h n),g.comp (putZ h n),?_,?_,?_⟩
  · rw [pre_P']
    apply LinearMap.ext
    intro F
    have hh := hg (F,0,0)
    simp only [add₃,defects,LinearMap.coe_mk,AddHom.coe_mk,map_zero,add_zero,smul_zero,sub_zero,
      zero_sub,triplet g,map_sub,map_neg,map_smul,smul_eq_mul] at hh
    rw [LinearMap.sub_apply,apply_pre,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,apply_pre,apply_pre]
    simp only [smul_eq_mul]
    linear_combination hh
  · apply LinearMap.ext
    intro G
    have hh := hg (0,G,0)
    simp only [add₃,defects,LinearMap.coe_mk,AddHom.coe_mk,map_zero,add_zero,zero_add,smul_zero,
      sub_zero,triplet g] at hh
    exact hh
  apply LinearMap.ext
  intro H
  have hh := hg (0,0,H)
  simp only [add₃,defects,LinearMap.coe_mk,AddHom.coe_mk,map_zero,zero_add,smul_zero,sub_zero,
    zero_sub,triplet g,map_neg,map_smul,smul_eq_mul] at hh
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,apply_pre,smul_eq_mul]
  linear_combination hh


omit D in
def ModZ (z : V) (L : A h (n+1)) : Prop := L ∈ LinearMap.range (pre z : A h n →ₗ[ℂ] _)

omit D in
lemma mod_iff {L : A h (n+1)} : ModZ z L ↔ ∃ K, L = pre z K := by
  constructor
  · rintro ⟨K,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨K,rfl⟩
  exact ⟨_,rfl⟩

omit D in
lemma ModZ.add {I J : A h (n+1)} (hi : ModZ z I) (hj : ModZ z J) : ModZ z (I+J) :=
  (LinearMap.range (pre z)).add_mem hi hj

omit D in
lemma ModZ.sub {I J : A h (n+1)} (hi : ModZ z I) (hj : ModZ z J) : ModZ z (I-J) :=
  (LinearMap.range (pre z)).sub_mem hi hj

omit D in
lemma ModZ.smul {I : A h (n+1)} (hi : ModZ z I) (a : ℂ) : ModZ z (a • I) :=
  (LinearMap.range (pre z)).smul_mem a hi

omit D in
lemma ModZ.unscale {I : A h (n+1)} (hi : ModZ z (a • I)) (ha : a ≠ 0) : ModZ z I :=
  (Submodule.smul_mem_iff _ ha).mp hi

omit D in
lemma mod_pre (z : V) (I : A h n) : ModZ z (pre z I) := ⟨I,rfl⟩

lemma mod_lift {I J : A h (n+1)} (he : ModZ z (pre E.x I + pre E.y J)) :
    ∃ U T : A h n, I = pre (W E b) U - pre (P' E b p q) T ∧ J = pre E.y T := by
  obtain ⟨K,hK⟩ := mod_iff.mp he
  obtain ⟨U,T,_,hu,ht,_⟩ := lift D (I := I) (J := J) (K := -K)
    (by rw [hK,map_neg,add_neg_cancel])
  exact ⟨U,T,hu,ht⟩

lemma independent_one {F G : A h 1} (he : pre (W E b) F + pre (P' E b p q) G = 0) :
    F = 0 ∧ G = 0 := by
  rw [split_P] at he
  have hh (U V : GS h 1) : F U + (p * G U + G V) = 0 := by
    obtain ⟨Φ,hΦ⟩ := D.at_pair.2 (U,V)
    have h₁ : cut h 1 (W E b) Φ = U := congrArg Prod.fst hΦ
    have h₂ : cut h 1 (lam E p q) Φ = V := congrArg Prod.snd hΦ
    have ht := LinearMap.congr_fun he Φ
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,apply_pre,
      smul_eq_mul,h₁,h₂] at ht
    exact ht
  have hg : G = 0 := by
    apply LinearMap.ext
    intro u
    simpa using hh 0 u
  exact ⟨LinearMap.ext fun u => by simpa [hg] using hh u 0,hg⟩

omit D in
lemma single_word (E : Axes z) (F G H : GS h 0) :
    ∃ Φ : GS h 1, cut h 0 E.x Φ = F ∧ cut h 0 E.y Φ = G ∧ cut h 0 z Φ = H := by
  have hh : Head.join (bundle E F G H) ∈ GroundSpace1DOpenQ h 1 := fun i he => by omega
  let Φ : GS h 1 := ⟨_,hh⟩
  have ht : Head.pieces h 0 Φ = bundle E F G H := Head.pieces_join _ hh
  exact ⟨Φ,by rw [← Head.read_pieces,ht,bundle_x],by rw [← Head.read_pieces,ht,bundle_y],
    by rw [← Head.read_pieces,ht,bundle_z]⟩

omit D in
lemma letters {F G H : A h 0} (he : pre E.x F + pre E.y G + pre z H = 0) :
    F = 0 ∧ G = 0 ∧ H = 0 := by
  have hh (x y z' : GS h 0) : F x + G y + H z' = 0 := by
    obtain ⟨Φ,hx,hy,hz⟩ := single_word E x y z'
    have ht := LinearMap.congr_fun he Φ
    simp only [LinearMap.add_apply,LinearMap.zero_apply,apply_pre,hx,hy,hz] at ht
    exact ht
  exact ⟨LinearMap.ext fun x => by simpa using hh x 0 0,
    LinearMap.ext fun y => by simpa using hh 0 y 0,
    LinearMap.ext fun u => by simpa using hh 0 0 u⟩

omit D in
lemma mod_letters {F G : A h 0} (he : ModZ z (pre E.x F + pre E.y G)) :
    F = 0 ∧ G = 0 := by
  obtain ⟨H,hH⟩ := mod_iff.mp he
  obtain ⟨ha,hb,_⟩ := letters (E := E) (F := F) (G := G) (H := -H)
    (by rw [hH,map_neg,add_neg_cancel])
  exact ⟨ha,hb⟩

lemma independent_zero {F G H : A h 0}
    (he : pre (W E b) F + pre (P' E b p q) G + pre E.y H = 0) :
    F = 0 ∧ G = 0 ∧ H = 0 := by
  have ht : pre E.x (-F) + pre E.y (F+p • G+H) + pre z (-b • F + σ b p q • G) = 0 := by
    simp only [map_neg,map_add,map_smul]
    rw [pre_W,pre_P'] at he
    linear_combination (norm := module) he
  obtain ⟨hf,hg,hh⟩ := letters ht
  rw [neg_eq_zero] at hf
  rw [hf,smul_zero,zero_add] at hh
  have hn := (smul_eq_zero.mp hh).resolve_left D.sig
  rw [hf,hn,smul_zero,zero_add,zero_add] at hg
  exact ⟨hf,hn,hg⟩

lemma independent (hn : n ≤ 1) {F G : A h n}
    (he : pre (W E b) F + pre (P' E b p q) G = 0) : F = 0 ∧ G = 0 := by
  interval_cases n
  · obtain ⟨hh,hg,_⟩ := independent_zero D (F := F) (G := G) (H := 0)
      (by rw [he,map_zero,add_zero])
    exact ⟨hh,hg⟩
  exact independent_one D he

lemma span_one (F : A h 1) :
    ∃ U V T : A h 0, F = pre (W E b) U + pre (P' E b p q) V + pre E.y T := by
  let g : (A h 0 × A h 0 × A h 0) →ₗ[ℂ] A h 1 :=
    { toFun t := pre (W E b) t.1 + pre (P' E b p q) t.2.1 + pre E.y t.2.2
      map_add' := by
        intro u v
        simp only [Prod.fst_add,Prod.snd_add,map_add]
        abel
      map_smul' := by
        intro c u
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add] }
  have hi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨U,V,T⟩ he
    obtain ⟨h₁,h₂,h₃⟩ := independent_zero D (F := U) (G := V) (H := T) he
    rw [h₁,h₂,h₃]
    rfl
  have ht : finrank ℂ (A h 0 × A h 0 × A h 0) = finrank ℂ (A h 1) := by
    simp only [A,Module.finrank_prod,Subspace.dual_finrank_eq,QCert.degree_zero,QCert.degree_one]
  have hs : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ht).mp hi
  obtain ⟨⟨U,V,T⟩,he⟩ := hs F
  exact ⟨U,V,T,he.symm⟩

lemma span_two (F : A h 2) : ∃ U V : A h 1, F = pre (W E b) U + pre (P' E b p q) V := by
  let g := (pre (W E b) : A h 1 →ₗ[ℂ] _).coprod (pre (P' E b p q))
  have hi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨U,V⟩ he
    obtain ⟨h₁,h₂⟩ := independent_one D (F := U) (G := V) he
    rw [h₁,h₂]
    rfl
  have ht : finrank ℂ (A h 1 × A h 1) = finrank ℂ (A h 2) := by
    simp only [A,Module.finrank_prod,Subspace.dual_finrank_eq,QCert.degree_one]
    exact D.sq.g2.symm
  have hs : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ht).mp hi
  obtain ⟨⟨U,V⟩,he⟩ := hs F
  exact ⟨U,V,he.symm⟩

end Kernel
end Twin


namespace Twin.Kernel
variable {E : Axes z} {b c p q : ℂ}

lemma split_P₀ (F : A h n) : pre (P' E b p q) F = pre (P₀ E b p q) F + pre E.y F := by
  rw [pre_P',pre_P₀]
  module

lemma basis_cancel (D : Chart h z E b c p q) {F G H : A h 0}
    (he : pre (W E b) F + pre (P₀ E b p q) G + pre E.y H = 0) :
    F = 0 ∧ G = 0 ∧ H = 0 := by
  obtain ⟨ha,hb,hc⟩ := independent_zero D (F := F) (G := G) (H := H-G) (by
    rw [split_P₀,map_sub]
    linear_combination (norm := module) he)
  rw [hb,sub_zero] at hc
  exact ⟨ha,hb,hc⟩

lemma basis_exists (D : Chart h z E b c p q) (F : A h 1) :
    ∃ U V T : A h 0, F = pre (W E b) U + pre (P₀ E b p q) V + pre E.y T := by
  obtain ⟨U,V,T,hf⟩ := span_one D F
  exact ⟨U,V,V+T,by rw [hf,split_P₀,map_add]; abel⟩

lemma z_mod_y (D : Chart h z E b c p q) (hn : n ≤ 1) {F : A h (n+1)}
    (he : ModZ z (pre E.y F)) : F = 0 := by
  have hh : ModZ z (pre E.x (0 : A h (n+1)) + pre E.y F) := by rw [map_zero,zero_add]; exact he
  obtain ⟨U,T,ha,hb⟩ := mod_lift D hh
  obtain ⟨_,ht⟩ := independent D hn (F := U) (G := -T)
    (by rw [map_neg,← sub_eq_add_neg,← ha])
  rw [neg_eq_zero] at ht
  rw [hb,ht,map_zero]

end Twin.Kernel

end
end G10
end QR3
end PU2
