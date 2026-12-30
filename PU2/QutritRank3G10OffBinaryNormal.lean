module

public import PU2.QutritRank3G10ExtraProd

@[expose] public section


/-!
# Binary coordinates for a branching point outside the plane

For u,v on the binary plane write uv + wo for a legal pair.
The output w is unique on that plane. A singular pair supplies
the initial binary basis. If the two diagonal outputs are independent,
a shear gives two singular sources. Otherwise one obtains the
repeated-root normal form. No choice of a matrix square root is needed.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Mixed
variable {E : Axes z} {a b c d e f o : V} {i j k l p q r s : ℂ}

lemma physical_axes (hu : ev z u = 0) (hv : ev z v = 0) (ho : ev z o = 1)
    (hi : LinearIndependent ℂ ![u,v]) : ∃ E : Axes z, E.b = u ∧ E.a = v ∧ E.d = o := by
  have ht := third_outside (S := binary z) hi (mem_binary.mpr hu) (mem_binary.mpr hv)
    (show o ∉ binary z from fun hh => one_ne_zero (ho.symm.trans (mem_binary.mp hh)))
  let F : Frame := ⟨u,v,o,ht⟩
  obtain ⟨x,hx,hy,hz⟩ := F.values 1 0 0
  obtain ⟨y,hx',hy',hz'⟩ := F.values 0 1 0
  exact ⟨⟨u,v,o,x,y,(ev_comm _ _).trans hx,(ev_comm _ _).trans hx',(ev_comm _ _).trans hu,
    (ev_comm _ _).trans hy,(ev_comm _ _).trans hy',(ev_comm _ _).trans hv,
    (ev_comm _ _).trans hz,(ev_comm _ _).trans hz',(ev_comm _ _).trans ho⟩,rfl,rfl,rfl⟩

lemma singular_columns {a b c d : ℂ} (he : a*d-b*c = 0) :
    ∃ i j : ℂ, (i ≠ 0 ∨ j ≠ 0) ∧ i*a+j*b = 0 ∧ i*c+j*d = 0 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst a b
      by_cases hc : c = 0
      · exact ⟨1,0,Or.inl one_ne_zero,by ring,by rw [hc]; ring⟩
      exact ⟨d,-c,Or.inr (neg_ne_zero.mpr hc),by ring,by ring⟩
    have hc : c = 0 := by
      rw [ha,zero_mul,zero_sub,neg_eq_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hb
    exact ⟨1,0,Or.inl one_ne_zero,by rw [ha]; ring,by rw [hc]; ring⟩
  exact ⟨-b,a,Or.inr ha,by ring,by linear_combination he⟩

lemma singular_affine (a b c d e f g k : ℂ) :
    ∃ u v i j : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      i*(a*u+b*v)+j*(c*u+d*v) = 0 ∧ i*(e*u+f*v)+j*(g*u+k*v) = 0 := by
  obtain ⟨u,v,hu,he⟩ := exists_quad_root_c2 (a*g-c*e) (a*k+b*g-c*f-d*e) (b*k-d*f)
  have ht : (a*u+b*v)*(g*u+k*v)-(c*u+d*v)*(e*u+f*v) = 0 := by
    linear_combination he
  obtain ⟨i,j,hi,h₁,h₂⟩ := singular_columns ht
  exact ⟨u,v,i,j,hu,hi,h₁,h₂⟩

def row (R : Pair) (x y : V) := QSkew.val₂ R x y
lemma row_mix (R : Pair) (a b : V) (u v i j : ℂ) :
    row R (u • a + v • b) (i • a + j • b) =
      i*(row R a a*u+row R b a*v) + j*(row R a b*u+row R b b*v) := by
  simp only [row,QSkew.val₂_add_left,QSkew.val₂_add_right,QSkew.val₂_smul_left,
    QSkew.val₂_smul_right]
  ring

lemma binary_edge (A : Square h z) : ∃ u v, ev z u = 0 ∧ ev z v = 0 ∧
    LinearIndependent ℂ ![u,v] ∧ tensorVecQ u v ∈ opKerQ h := by
  obtain ⟨a,b,ha,hb,hi⟩ := two_of_rank A.rank.ge
  obtain ⟨R,S,T⟩ := A.table
  obtain ⟨p,q,r,s,h₁,h₂,h₃,h₄⟩ := singular_affine
    (row R a a) (row R b a) (row R a b) (row R b b)
    (row S a a) (row S b a) (row S a b) (row S b b)
  have nz (x y : ℂ) (hh : x ≠ 0 ∨ y ≠ 0) : x • a + y • b ≠ 0 := by
    intro he
    obtain ⟨hx,hy⟩ := LinearIndependent.pair_iff.mp hi _ _ he
    exact hh.elim (· hx) (· hy)
  have hu := nz _ _ h₁
  have hv := nz _ _ h₂
  have hz (x y : ℂ) : ev z (x • a+y • b) = 0 := by
    rw [map_add,map_smul,map_smul,mem_binary.mp ha,mem_binary.mp hb,smul_zero,smul_zero,add_zero]
  have he : tensorVecQ (p • a+q • b) (r • a+s • b) ∈ opKerQ h :=
    (T.edge _ _).mpr ⟨by rw [hz,zero_mul],(row_mix R a b p q r s).trans h₃,
      (row_mix S a b p q r s).trans h₄⟩
  exact ⟨_,_,hz _ _,hz _ _,edge_li A.base.finite hu hv he,he⟩

/-- The product of the two binary inputs has binary output w. -/
structure Entry (h : TwoQuditOp 3) (z o u v w : V) : Prop where
  binary : ev z w = 0
  legal : tensorVecQ u v + tensorVecQ w o ∈ opKerQ h

namespace Entry

lemma pure (he : tensorVecQ u v ∈ opKerQ h) : Entry h z o u v 0 :=
  ⟨map_zero _,by rw [tensor_zero_l,add_zero]; exact he⟩

lemma add_left (H : Entry h z o u v a) (J : Entry h z o w v b) :
    Entry h z o (u+w) v (a+b) := by
  refine ⟨by rw [map_add,H.binary,J.binary,add_zero],?_⟩
  rw [tensor_add_left,tensor_add_left,add_add_add_comm]
  exact Submodule.add_mem _ H.legal J.legal

lemma add_right (H : Entry h z o u v a) (J : Entry h z o u w b) :
    Entry h z o u (v+w) (a+b) := by
  refine ⟨by rw [map_add,H.binary,J.binary,add_zero],?_⟩
  rw [tensor_add_right,tensor_add_left,add_add_add_comm]
  exact Submodule.add_mem _ H.legal J.legal

lemma scale_left (H : Entry h z o u v a) (k : ℂ) :
    Entry h z o (k • u) v (k • a) := by
  refine ⟨by rw [map_smul,H.binary,smul_zero],?_⟩
  rw [tensor_scale_left,tensor_scale_left,← smul_add]
  exact Submodule.smul_mem _ _ H.legal

lemma scale_right (H : Entry h z o u v a) (k : ℂ) :
    Entry h z o u (k • v) (k • a) := by
  refine ⟨by rw [map_smul,H.binary,smul_zero],?_⟩
  rw [tensor_scale_right,tensor_scale_left,← smul_add]
  exact Submodule.smul_mem _ _ H.legal

lemma diag (H : Entry h z o u u a) (A : Square h z) (hu : u ≠ 0) : a ≠ 0 := by
  intro he
  have hh := H.legal
  rw [he,tensor_zero_l,add_zero] at hh
  exact no_loop A.base.finite hu hh

lemma proportional (H : Entry h z o u v (k • u)) : tensorVecQ u (v+k • o) ∈ opKerQ h := by
  rw [tensor_add_right,tensor_scale_right,← tensor_scale_left]
  exact H.legal

end Entry

lemma entry_exists (A : Square h z) (hn : ev z o = 1) (ho : succ h o = binary z)
    (hu : ev z u = 0) (v : V) : ∃ w, Entry h z o u v w := by
  have hi : FreeIn h z o := by
    intro w hw he
    by_contra ht
    apply no_two_cycle A.base.finite (show o ≠ 0 from fun he => one_ne_zero
      (by rw [← hn,he,map_zero])) ht _ he
    exact (mem_succ _ _ _).mp (by rw [ho]; exact mem_binary.mpr hw)
  obtain ⟨R,S,T⟩ := A.table
  obtain ⟨w,hw,h₁,h₂⟩ := T.binary_lift hi (-(R ⬝ᵥ tensorVecQ u v)) (-(S ⬝ᵥ tensorVecQ u v))
  refine ⟨w,hw,?_⟩
  rw [T.pair,dotProduct_add,dotProduct_add,dotProduct_add,product_eval,product_eval,hu,hw,h₁,h₂]
  simp

structure Raw (h : TwoQuditOp 3) (z : V) (E : Axes z) (c d e : V) : Prop where
  sq : Square h z
  unique : SimpleOut h z
  off : succ h E.d = binary z
  pair : tensorVecQ E.b E.a ∈ opKerQ h
  bb : Entry h z E.d E.b E.b c
  ab : Entry h z E.d E.a E.b d
  aa : Entry h z E.d E.a E.a e

lemma raw_exists (A : Square h z) (hs : SimpleOut h z) (hn : ev z o = 1)
    (ho : succ h o = binary z) : ∃ (E : Axes z) (c d e : V), Raw h z E c d e := by
  obtain ⟨u,v,hu,hv,hi,he⟩ := binary_edge A
  obtain ⟨E,h₁,h₂,h₃⟩ := physical_axes hu hv hn hi
  rw [← h₃] at ho
  obtain ⟨c,hc⟩ := entry_exists A E.zd ho E.zb E.b
  obtain ⟨d,hd⟩ := entry_exists A E.zd ho E.za E.b
  obtain ⟨e,he'⟩ := entry_exists A E.zd ho E.za E.a
  exact ⟨E,c,d,e,A,hs,ho,by rw [h₁,h₂]; exact he,hc,hd,he'⟩

structure Distinct (h : TwoQuditOp 3) (z : V) (E : Axes z) (c e : V) (i j : ℂ) : Prop where
  sq : Square h z
  unique : SimpleOut h z
  off : succ h E.d = binary z
  ind : LinearIndependent ℂ ![c,e]
  det : 1-i*j ≠ 0
  bb : Entry h z E.d E.b E.b c
  ba : Entry h z E.d E.b E.a (i • c)
  ab : Entry h z E.d E.a E.b (j • e)
  aa : Entry h z E.d E.a E.a e

structure Repeated (h : TwoQuditOp 3) (z : V) (E : Axes z) (c d : V) (l : ℂ) : Prop where
  raw : Raw h z E c d (l • c)
  nl : l ≠ 0
  ind : LinearIndependent ℂ ![c,d]
  dx : ev E.x d ≠ 0


namespace Raw
variable (D : Raw h z E c d e)
include D

lemma dx : ev E.x d ≠ 0 := by
  intro he
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp
    (two_cuts_line E.na E.xa E.za E.forms.ac he D.ab.binary)
  have h₁ := D.ab
  rw [← hm] at h₁
  have h₂ : tensorVecQ E.d E.a ∈ opKerQ h :=
    (mem_succ _ _ _).mp (by rw [D.off]; exact mem_binary.mpr E.za)
  have h₃ : tensorVecQ (E.b + m • E.d) E.a ∈ opKerQ h := by
    rw [tensor_add_left,tensor_scale_left]
    exact Submodule.add_mem _ D.pair (Submodule.smul_mem _ _ h₂)
  have hn : E.b + m • E.d ≠ 0 := by
    intro hn
    have ht := congrArg (ev E.x) hn
    simp [E.xb,E.xd] at ht
  exact no_two_cycle D.sq.base.finite E.na hn h₁.proportional h₃

lemma repeated (he : e = l • c) : Repeated h z E c d l := by
  have hl : l ≠ 0 := by
    intro hl
    exact D.aa.diag D.sq E.na (by rw [he,hl,zero_smul])
  refine ⟨he ▸ D,hl,pair_of_outside (D.bb.diag D.sq E.nb) ?_,D.dx⟩
  intro hm
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨u,v,hn,hh⟩ := exists_quad_root_c2 1 k l
  have hu : u • E.b + v • E.a ≠ 0 := E.phys.scaled _ _ hn
  have h₀ : Entry h z E.d E.b E.a 0 := Entry.pure D.pair
  have hb := ((D.bb.scale_left u).add_left (D.ab.scale_left v)).scale_right u
  have ha := ((h₀.scale_left u).add_left (D.aa.scale_left v)).scale_right v
  apply (hb.add_right ha).diag D.sq hu
  rw [he,← hk]
  have ht := congrArg (fun t : ℂ => t • c) hh
  linear_combination (norm := module) ht

lemma shear (he : d = p • c + q • e) :
    Entry h z E.d E.b (E.a + (-p) • E.b) ((-p) • c) ∧
    Entry h z E.d (E.a + (-p) • E.b) E.b (q • e) ∧
    Entry h z E.d (E.a + (-p) • E.b) (E.a + (-p) • E.b) ((1-p*q) • e) := by
  have h₀ : Entry h z E.d E.b E.a 0 := Entry.pure D.pair
  have h₁ := h₀.add_right (D.bb.scale_right (-p))
  rw [zero_add] at h₁
  have h₂ := D.ab.add_left (D.bb.scale_left (-p))
  rw [he,show p • c + q • e + -p • c = q • e by module] at h₂
  have h₃ := (D.aa.add_left (h₀.scale_left (-p))).add_right (h₂.scale_right (-p))
  rw [show e + -p • (0 : V) + -p • q • e = (1-p*q) • e by module] at h₃
  exact ⟨h₁,h₂,h₃⟩

lemma distinct (hi : LinearIndependent ℂ ![c,e]) :
    ∃ (F : Axes z) (c e : V) (i j : ℂ), Distinct h z F c e i j := by
  obtain ⟨p,q,hp⟩ := mix_of_mem hi D.sq.rank (mem_binary.mpr D.bb.binary)
    (mem_binary.mpr D.aa.binary) (mem_binary.mpr D.ab.binary)
  have hl : LinearIndependent ℂ ![E.b,E.a + -p • E.b] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b he
    have hy := congrArg (ev E.y) he
    have hx := congrArg (ev E.x) he
    simp only [map_add,map_smul,E.yb,E.ya,smul_eq_mul,mul_zero,add_zero,zero_add,
      mul_one,map_zero] at hy
    simp only [hy,map_add,map_smul,E.xb,smul_eq_mul,add_zero,mul_one,
      zero_mul,map_zero] at hx
    exact ⟨hx,hy⟩
  obtain ⟨F,hb,ha,hd⟩ := physical_axes E.zb
    (by rw [map_add,E.za,map_smul,E.zb,smul_zero,add_zero]) E.zd hl
  obtain ⟨h₁,h₂,h₃⟩ := D.shear hp
  have hm : 1-p*q ≠ 0 := fun he => h₃.diag D.sq (pairLI_right_ne hl) (by rw [he,zero_smul])
  have h₄ : LinearIndependent ℂ ![c,(1-p*q) • e] := by
    apply LinearIndependent.pair_iff.mpr
    intro i j he
    rw [smul_smul] at he
    obtain ⟨hu,hv⟩ := LinearIndependent.pair_iff.mp hi _ _ he
    exact ⟨hu,(mul_eq_zero.mp hv).resolve_right hm⟩
  refine ⟨F,c,(1-p*q) • e,-p,q/(1-p*q),D.sq,D.unique,by rw [hd,D.off],h₄,?_,
    by rw [hd,hb]; exact D.bb,by rw [hd,hb,ha]; exact h₁,?_,by rw [hd,ha]; exact h₃⟩
  · intro hh
    have hh' := congrArg (· * (1-p*q)) hh
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hm,zero_mul] at hh'
    exact one_ne_zero (by linear_combination hh' : (1 : ℂ) = 0)
  rw [hd,ha,hb,smul_smul,div_mul_cancel₀ _ hm]
  exact h₂

end Raw

namespace Distinct
variable (C : Distinct h z E c e i j)
include C

lemma reverseAxes : Distinct h z (Additional.turnAxes E) e c j i := by
  exact ⟨C.sq,C.unique,C.off,pairLI_flip C.ind,by rw [mul_comm]; exact C.det,C.aa,C.ab,C.ba,C.bb⟩

lemma bin_edge : tensorVecQ E.b (E.a + (-i) • E.b) ∈ opKerQ h := by
  have hh := (C.ba.add_right (C.bb.scale_right (-i))).legal
  rw [neg_smul i c,add_neg_cancel,tensor_zero_l,add_zero] at hh
  exact hh

lemma cy : ev E.y c ≠ 0 := by
  intro he
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp
    (two_cuts_line E.nb E.yb E.zb E.forms.bc he C.bb.binary)
  have h₁ := C.bb
  rw [← hm] at h₁
  have h₂ : ev E.y (E.a + (-i) • E.b) = 1 := by rw [map_add,map_smul,E.yb,E.ya,smul_zero,add_zero]
  have h₃ : E.a + (-i) • E.b ≠ 0 := by
    intro hh
    rw [hh,map_zero] at h₂
    exact zero_ne_one h₂
  have h₄ : E.b + m • E.d ≠ 0 := by
    intro hn
    have ht := congrArg (ev E.x) hn
    simp [E.xb,E.xd] at ht
  obtain ⟨k,hk⟩ := scalar_of_ray (C.unique.unique E.nb E.zb h₄ h₃ h₁.proportional C.bin_edge)
  rw [← hk,map_smul,map_add,map_smul,E.yb,E.yd,smul_zero,zero_add,smul_zero] at h₂
  exact zero_ne_one h₂

lemma ex : ev E.x e ≠ 0 := C.reverseAxes.cy

end Distinct

theorem classify (A : Square h z) (hs : SimpleOut h z) (hn : ev z o = 1)
    (ho : succ h o = binary z) :
    (∃ (E : Axes z) (c e : V) (i j : ℂ), Distinct h z E c e i j) ∨
      (∃ (E : Axes z) (c d : V) (l : ℂ), Repeated h z E c d l) := by
  obtain ⟨E,c,d,e,D⟩ := raw_exists A hs hn ho
  by_cases he : e ∈ ray c
  · obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp he
    exact Or.inr ⟨E,c,d,l,D.repeated hl.symm⟩
  exact Or.inl (D.distinct (pair_of_outside (D.bb.diag A E.nb) he))

end Mixed


namespace Mixed
variable {E : Axes z} {c d : V}

lemma frame_det (E : Axes z) (hc : ev z c = 0) (hd : ev z d = 0)
    (hi : LinearIndependent ℂ ![c,d]) :
    ev E.x c * ev E.y d - ev E.x d * ev E.y c ≠ 0 := by
  intro he
  have hh : ev E.y d • c + (-ev E.y c) • d = 0 := by
    apply physical_eq E <;> rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul]
    · linear_combination he
    · ring
    rw [hc,hd]; ring
  obtain ⟨h₁,h₂⟩ := LinearIndependent.pair_iff.mp hi _ _ hh
  have hy := neg_eq_zero.mp h₂
  have hl : c ∈ ray E.b := two_cuts_line E.nb E.yb E.zb E.forms.bc hy hc
  have hr : d ∈ ray E.b := two_cuts_line E.nb E.yb E.zb E.forms.bc h₁ hd
  exact ne_ray_of_li hi ((ray_of_mem (pairLI_left_ne hi) hl).trans (ray_of_mem (pairLI_right_ne hi) hr).symm)

lemma Distinct.nonsingular {i j : ℂ} (C : Distinct h z E c d i j) :
    ev E.x c * ev E.y d - ev E.x d * ev E.y c ≠ 0 :=
  frame_det E C.bb.binary C.aa.binary C.ind

lemma Repeated.nonsingular {l : ℂ} (C : Repeated h z E c d l) :
    ev E.x c * ev E.y d - ev E.x d * ev E.y c ≠ 0 :=
  frame_det E C.raw.bb.binary C.raw.ab.binary C.ind

end Mixed

end
end G10
end QR3
end PU2
