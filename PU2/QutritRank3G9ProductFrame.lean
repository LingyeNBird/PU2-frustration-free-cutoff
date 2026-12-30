module

public import PU2.QutritRank3G9ShortHeight

@[expose] public section


/-!
# Adapted coordinates at a height-four binary product

Write p, q, r, s for the four predecessors from nearest to farthest.
The covectors can be scaled so that xy vanishes, yw is x², and x and
y agree at q. In these coordinates w agrees with x at p and kills q
and r. No normalization of the path itself is needed.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

namespace Chain
variable (C : Chain h a t 4)

abbrev p := C.point 0 (by decide)
abbrev q := C.point 1 (by decide)
abbrev r := C.point 2 (by decide)
abbrev s := C.point 3 (by decide)

lemma qp : tensorVecQ C.q C.p ∈ opKerQ h := C.edge (i := 0) (by decide)
lemma rq : tensorVecQ C.r C.q ∈ opKerQ h := C.edge (i := 1) (by decide)
lemma sr : tensorVecQ C.s C.r ∈ opKerQ h := C.edge (i := 2) (by decide)

lemma positions (D : Duo a x y) (P : Factor h x y) (F : Nine h) :
    ev y C.p = 0 ∧ ev x C.q ≠ 0 ∧ ev y C.q ≠ 0 ∧ ev x C.r = 0 ∧ ev x C.s = 0 := by
  have hq : ev y C.q ≠ 0 := C.fan.rank_one_second D P F (n := 2) (p := C.path) C.start
  have hr := (P.edge C.rq).resolve_right hq
  have hs := (P.edge C.sr).resolve_right
    (D.other (C.nz _) (C.away _) hr)
  have hx : ev x C.q ≠ 0 := by
    intro he
    exact C.apart (by decide : 2 < 4) (by decide : 1 < 4) (by decide)
      (exit_coincide C.fan D.nx D.first (C.nz _) (C.nz _) (C.nz _) (C.away _) (C.away _)
        hs hr he C.sr C.rq)
  exact ⟨(P.edge C.qp).resolve_left hx,hx,hq,hr,hs⟩

end Chain

structure Aligned (C : Chain h a t 4) (x y w : V) : Prop where
  duo : Duo a x y
  factor : Factor h x y
  wa : ev w a ≠ 0
  rule : symb h y * symb h w = symb h x ^ 2
  yp : ev y C.p = 0
  xq : ev x C.q ≠ 0
  yq : ev y C.q = ev x C.q
  xr : ev x C.r = 0
  xs : ev x C.s = 0

lemma Chain.align (C : Chain h a t 4) (D : Duo a x y) (P : Factor h x y) (F : Nine h) :
    ∃ v w, Aligned C x v w := by
  obtain ⟨hp,hx,hy,hr,hs⟩ := C.positions D P F
  have hl : symb h y * symb h t ∈ S h a 2 := C.rule_at_first (by decide) hp
  obtain ⟨u,hu,c,hc,he⟩ := rank_one_rule D P F C.at_zero hl
  let b := ev x C.q / ev y C.q
  have hb : b ≠ 0 := div_ne_zero hx hy
  let w := (b*c)⁻¹ • u
  have hw : ev w a ≠ 0 := by
    dsimp only [w]
    rw [ev_comm,map_smul,ev_comm,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero hb hc)) hu
  have hv : b • y ≠ 0 := smul_ne_zero hb D.ny
  have hv' : ev (b • y) a = 0 := by rw [ev_comm,map_smul,ev_comm,D.second,smul_zero]
  have hi := li_of_ne_ray D.nx hv (by rw [ray_scale hb]; exact ne_ray_of_li D.indep)
  have hvp : ev (b • y) C.p = 0 := by rw [ev_comm,map_smul,ev_comm,hp,smul_zero]
  have hvq : ev (b • y) C.q = ev x C.q := by
    rw [ev_comm,map_smul,ev_comm,smul_eq_mul]
    exact div_mul_cancel₀ _ hy
  have H : Factor h x (b • y) :=
    ⟨P.finite,D.nx,hv,by rw [tensor_scale_right]; exact Submodule.smul_mem _ b P.row⟩
  refine ⟨_,w,⟨D.na,D.first,hv',hi⟩,H,hw,?_,hvp,hx,hvq,hr,hs⟩
  dsimp only [w]
  rw [map_smul,map_smul,mul_smul_comm,smul_mul_assoc,he,smul_smul b c,
    inv_smul_smul₀ (mul_ne_zero hb hc)]

variable {C : Chain h a t 4}
namespace Aligned

variable (A : Aligned C x y w)
include A

lemma xp : ev x C.p ≠ 0 := A.duo.flip.other (C.nz _) (C.away _) A.yp
lemma yr : ev y C.r ≠ 0 := A.duo.other (C.nz _) (C.away _) A.xr
lemma ys : ev y C.s ≠ 0 := A.duo.other (C.nz _) (C.away _) A.xs

lemma value (he : tensorVecQ u v ∈ opKerQ h) :
    ev y u * ev w v = ev x u * ev x v := by
  obtain ⟨φ,hφ⟩ := pair_test he
  have hh := congrArg φ A.rule
  rwa [pow_two,hφ,hφ,val₂_tensor,val₂_tensor] at hh

lemma wp : ev w C.p = ev x C.p := by
  have he := A.value C.qp
  rw [A.yq] at he
  exact mul_left_cancel₀ A.xq he

lemma wq : ev w C.q = 0 := by
  have he := A.value C.rq
  rw [A.xr,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left A.yr

lemma wr : ev w C.r = 0 := by
  have he := A.value C.sr
  rw [A.xs,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left A.ys

/-- Choose the scale of the original equation at a to match w. -/
lemma third : ∃ z, ev z C.q ≠ 0 ∧ ev z a = ev w a ∧
    symb h w * symb h z - symb h x * symb h w ∈ S h a 2 := by
  let d := ev w a / ev t a
  have hd : d ≠ 0 := div_ne_zero A.wa C.at_zero
  have he : ev (d • t) a = ev w a := by
    rw [ev_comm,map_smul,ev_comm,smul_eq_mul]
    exact div_mul_cancel₀ _ C.at_zero
  refine ⟨d • t,?_,he,?_⟩
  · rw [ev_comm,map_smul,ev_comm,smul_eq_mul]
    exact mul_ne_zero hd (C.outside 2)
  have hh : ev (w-x) C.p = 0 := by rw [ev_comm,map_sub,ev_comm _ w,ev_comm _ x,A.wp,sub_self]
  have hu : symb h (w-x) * symb h t ∈ S h a 2 := C.rule_at_first (by decide) hh
  have hv : ev (d • t - w) a = 0 := by rw [ev_comm,map_sub,ev_comm _ (d • t),ev_comm _ w,he,sub_self]
  have hb : symb h x * symb h (d • t - w) ∈ S h a 2 := by
    rw [S_head,S_one]
    exact Submodule.mul_mem_mul (mem_letters h A.duo.first) (mem_letters h hv)
  have ht := Submodule.add_mem _ (Submodule.smul_mem _ d hu) hb
  rw [map_sub,map_sub,map_smul,sub_mul,mul_sub,mul_smul_comm,smul_sub,sub_add_sub_cancel] at ht
  rwa [map_smul,mul_smul_comm]

lemma last_terms {z : V} (hz : ev z a = ev w a) (hn : ev z C.q ≠ 0) :
    ∃ c d : ℂ, z = w + c • x + d • y ∧ c + d ≠ 0 := by
  have hh : ev (z-w) a = 0 := by rw [ev_comm,map_sub,ev_comm _ z,ev_comm _ w,hz,sub_self]
  obtain ⟨c,d,he⟩ := A.duo.expand hh
  have ht : z = w + c • x + d • y := by rw [sub_eq_iff_eq_add] at he; rw [he]; abel
  refine ⟨c,d,ht,?_⟩
  intro hc
  apply hn
  rw [ht,ev_comm,map_add,map_add,map_smul,map_smul,ev_comm _ w,ev_comm _ x,ev_comm _ y,
    A.wq,A.yq,zero_add,← add_smul,hc,zero_smul]

end Aligned

end
end PU2.QR3.G9
