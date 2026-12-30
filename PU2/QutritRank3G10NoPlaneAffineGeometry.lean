module

public import PU2.QutritRank3G10NoPlaneAffineSource
public import PU2.QutritRank3G10NoPlaneAffinePencil

@[expose] public section


/-!
# Affine incidences and product cycles

The four parameters P₁, P₂, Q₁, Q₂ lie on the hyperbola XY = 1.
The map move is affine in the physical chart z = 1. Its images of
the Q's are the two target continuations. A bridge from a Q to a P
has a literal three-edge realization. We rule out the two diagonal
bridges and the pair of crossed bridges by finite death.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

lemma no_six_cycle {u v w x y z : V} (hn : ¬ ∀ n, IsFF1DOpenQ h n)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (huv : tensorVecQ u v ∈ opKerQ h) (hvw : tensorVecQ v w ∈ opKerQ h)
    (hwx : tensorVecQ w x ∈ opKerQ h) (hxy : tensorVecQ x y ∈ opKerQ h)
    (hyz : tensorVecQ y z ∈ opKerQ h) (hzu : tensorVecQ z u ∈ opKerQ h) : False := by
  apply hn
  apply ff_of_closed_vertices {u,v,w,x,y,z} ⟨u,by simp⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro a (rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro a (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨v,by simp,huv⟩
    · exact ⟨w,by simp,hvw⟩
    · exact ⟨x,by simp,hwx⟩
    · exact ⟨y,by simp,hxy⟩
    · exact ⟨z,by simp,hyz⟩
    · exact ⟨u,by simp,hzu⟩

namespace Split
variable (A : Split h z)

def conic (v : Bi) := v.1*v.2 = 1

lemma conic_fst {u : Bi} (hu : conic u) : u.1 ≠ 0 := left_ne_zero_of_mul_eq_one hu
lemma conic_snd {u : Bi} (hu : conic u) : u.2 ≠ 0 := right_ne_zero_of_mul_eq_one hu

lemma point_ext {u v : Bi} (hu : conic u) (hv : conic v) (he : u.1 = v.1) : u = v := by
  refine Prod.ext he (mul_left_cancel₀ (conic_fst hu) ?_)
  rw [show u.1*u.2 = 1 from hu,he]
  exact hv.symm

lemma point_ext' {u v : Bi} (hu : conic u) (hv : conic v) (he : u.2 = v.2) : u = v := by
  refine Prod.ext (mul_right_cancel₀ (conic_snd hu) ?_) he
  rw [show u.1*u.2 = 1 from hu,he]
  exact hv.symm

lemma conic_pair {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : conic (x/y,y/x) := by
  dsimp only [conic]
  field_simp

lemma conicP₁ (hb : A.b ≠ 0) : conic A.P₁ := by
  have ha := A.a0
  dsimp only [conic,P₁,onP]
  field_simp

lemma conicP₂ (hc : A.c ≠ 0) : conic A.P₂ := by
  have hd := A.d0
  dsimp only [conic,P₂,onP]
  field_simp

lemma conicQ₁ (hc : A.c ≠ 0) : conic A.Q₁ :=
  conic_pair (mul_ne_zero A.B0 hc) (mul_ne_zero A.D0 A.a0)
lemma conicQ₂ (hb : A.b ≠ 0) : conic A.Q₂ :=
  conic_pair (mul_ne_zero A.B0 A.d0) (mul_ne_zero A.D0 hb)

lemma Q_ne (hb : A.b ≠ 0) : A.Q₁ ≠ A.Q₂ := by
  intro he
  have hh : A.B*A.c/(A.D*A.a) = A.B*A.d/(A.D*A.b) := congrArg Prod.fst he
  rw [div_eq_div_iff (mul_ne_zero A.D0 A.a0) (mul_ne_zero A.D0 hb)] at hh
  apply A.delta0
  apply (mul_eq_zero.mp (show (A.B*A.D)*A.delta = 0 from ?_)).resolve_left
    (mul_ne_zero A.B0 A.D0)
  unfold delta
  linear_combination -hh

lemma bad_iff {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) :
    A.disc r s = 0 ↔ conic (A.Xc r s/(r*s), A.Yc r s/(r*s)) := by
  dsimp only [disc,conic]
  rw [div_mul_div_comm,div_eq_iff (mul_ne_zero (mul_ne_zero hr hs) (mul_ne_zero hr hs)),
    one_mul,← pow_two,sub_eq_zero]

lemma good₁_iff (hc : A.c ≠ 0) : A.good₁ ↔ ¬ conic (A.move A.Q₁) := by
  rw [A.move_Q₁ hc,good₁,ne_eq,A.bad_iff A.a0 hc]
  rfl

lemma good₂_iff (hb : A.b ≠ 0) : A.good₂ ↔ ¬ conic (A.move A.Q₂) := by
  rw [A.move_Q₂ hb,good₂,ne_eq,A.bad_iff hb A.d0]
  rfl

lemma bad₁ (hc : A.c ≠ 0) (hn : ¬ A.good₁) : conic A.next₁ :=
  (A.bad_iff A.a0 hc).mp (not_not.mp hn)

lemma bad₂ (hb : A.b ≠ 0) (hn : ¬ A.good₂) : conic A.next₂ :=
  (A.bad_iff hb A.d0).mp (not_not.mp hn)

lemma mirror_conic (w : Bi) : conic (A.mirror w) ↔ conic w := by
  have hB := A.B0
  have hD := A.D0
  have he : (A.mirror w).1*(A.mirror w).2 = w.1*w.2 := by
    dsimp only [mirror]
    field_simp
  exact iff_of_eq (congrArg (fun x : ℂ => x = 1) he)

lemma meet_P₁ (hb : A.b ≠ 0) {x : Bi} (hx : conic x) (he : A.move x = A.P₁) :
    ¬ A.reverse.good₂ := by
  rw [A.reverse.good₂_iff (A.reverse_b0 hb),A.reverse_Q₂ hb,
    (A.rev_iff _ _).mpr he,A.mirror_conic]
  exact not_not.mpr hx

lemma meet_P₂ (hc : A.c ≠ 0) {x : Bi} (hx : conic x) (he : A.move x = A.P₂) :
    ¬ A.reverse.good₁ := by
  rw [A.reverse.good₁_iff (A.reverse_c0 hc),A.reverse_Q₁ hc,
    (A.rev_iff _ _).mpr he,A.mirror_conic]
  exact not_not.mpr hx

def point (v : Bi) := A.f.point v.1 v.2 1

lemma point_ne (v : Bi) : A.point v ≠ 0 := A.f.point_ne (Or.inr (Or.inr one_ne_zero))

lemma p₁_edge (hb : A.b ≠ 0) :
    tensorVecQ (A.point A.P₁) (A.model.bin A.src₁) ∈ opKerQ h := by
  have ha := A.a0
  rw [A.incoming,point,ev_comm _ A.f.x,ev_comm _ A.f.y,ev_comm _ z,
    A.f.point_x,A.f.point_y,A.f.point_z]
  dsimp only [P₁,onP,src₁]
  constructor <;> field_simp

lemma p₂_edge (hc : A.c ≠ 0) :
    tensorVecQ (A.point A.P₂) (A.model.bin A.src₂) ∈ opKerQ h := by
  have hd := A.d0
  rw [A.incoming,point,ev_comm _ A.f.x,ev_comm _ A.f.y,ev_comm _ z,
    A.f.point_x,A.f.point_y,A.f.point_z]
  dsimp only [P₂,onP,src₂]
  constructor <;> field_simp

lemma point_scale {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) :
    A.succAt r s = (r*s) • A.point (A.Xc r s/(r*s),A.Yc r s/(r*s)) := by
  have h₀ := mul_ne_zero hr hs
  apply QSkew.frame_eq A.f.forms
  · change ev A.f.x _ = ev A.f.x _
    rw [map_smul,ev_comm,A.X_succAt,point,A.f.point_x,smul_eq_mul]
    exact (mul_div_cancel₀ _ h₀).symm
  · change ev A.f.y _ = ev A.f.y _
    rw [map_smul,ev_comm,A.Y_succAt,point,A.f.point_y,smul_eq_mul]
    exact (mul_div_cancel₀ _ h₀).symm
  · change ev z _ = ev z _
    rw [map_smul,point,A.f.point_z,succAt,A.e.point_z,smul_eq_mul,mul_one]

lemma q₁_edge (hc : A.c ≠ 0) :
    tensorVecQ A.e.b (A.point (A.move A.Q₁)) ∈ opKerQ h := by
  have he := A.unit₁
  rw [A.point_scale A.a0 hc,tensor_scale_right,(opKerQ h).smul_mem_iff
    (mul_ne_zero A.a0 hc)] at he
  rw [A.move_Q₁ hc]
  exact he

lemma q₂_edge (hb : A.b ≠ 0) :
    tensorVecQ A.e.a (A.point (A.move A.Q₂)) ∈ opKerQ h := by
  have he := A.unit₂
  rw [A.point_scale hb A.d0,tensor_scale_right,(opKerQ h).smul_mem_iff
    (mul_ne_zero hb A.d0)] at he
  rw [A.move_Q₂ hb]
  exact he

lemma src₁_ne : A.model.bin A.src₁ ≠ 0 :=
  A.model.e.point_ne (Or.inr (Or.inl A.a0))
lemma src₂_ne : A.model.bin A.src₂ ≠ 0 :=
  A.model.e.point_ne (Or.inl A.d0)

lemma no_loop₁ (hc : A.c ≠ 0) (hb : A.b ≠ 0) : A.move A.Q₁ ≠ A.P₁ := by
  intro he
  have hx := A.q₁_edge hc
  rw [he] at hx
  exact no_three_cycle A.tab.sq.base.finite A.src₁_ne A.e.nb (A.point_ne _)
    A.binary₁ hx (A.p₁_edge hb)

lemma no_loop₂ (hb : A.b ≠ 0) (hc : A.c ≠ 0) : A.move A.Q₂ ≠ A.P₂ := by
  intro he
  have hx := A.q₂_edge hb
  rw [he] at hx
  exact no_three_cycle A.tab.sq.base.finite A.src₂_ne A.e.na (A.point_ne _)
    A.binary₂ hx (A.p₂_edge hc)

lemma no_bridges (hb : A.b ≠ 0) (hc : A.c ≠ 0)
    (h₁ : A.move A.Q₁ = A.P₂) (h₂ : A.move A.Q₂ = A.P₁) : False := by
  have hq := A.q₁_edge hc
  have hq' := A.q₂_edge hb
  rw [h₁] at hq
  rw [h₂] at hq'
  exact no_six_cycle A.tab.sq.base.finite A.src₁_ne A.e.nb (A.point_ne A.P₂)
    A.src₂_ne A.e.na (A.point_ne A.P₁) A.binary₁ hq (A.p₂_edge hc) A.binary₂ hq' (A.p₁_edge hb)

/-- A fixed binary parameter gives a two-cycle when its successor
equals its predecessor. -/
lemma no_fixed (s : ℂ) (hs : s ≠ 0) (he : A.move (s,1/s) = (s,1/s))
    (ht : A.B*(A.c+A.d*s) = s*(A.D*(A.a+A.b*s))) : False := by
  have hy : A.c+A.d*s ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at ht
    have hz := (mul_eq_zero.mp (ht.symm : s*(A.D*(A.a+A.b*s)) = 0)).resolve_left hs
    have hx := (mul_eq_zero.mp hz).resolve_left A.D0
    exact A.delta0 (by unfold delta; linear_combination A.d * hx - A.b * hh)
  have hx : A.a+A.b*s ≠ 0 := by
    intro hh
    rw [hh,mul_zero,mul_zero] at ht
    exact mul_ne_zero A.B0 hy ht
  have hc := A.aff_succ hx hy
  have h₁ : A.B*(A.c+A.d*s)/(A.D*(A.a+A.b*s)) = s := (div_eq_iff
    (mul_ne_zero A.D0 hx)).mpr ht
  have h₂ : A.D*(A.a+A.b*s)/(A.B*(A.c+A.d*s)) = 1/s := by
    rw [div_eq_div_iff (mul_ne_zero A.B0 hy) hs,ht]
    ring
  rw [h₁,h₂] at hc
  have hm : A.succAt (A.a+A.b*s) (A.c+A.d*s) =
      ((A.a+A.b*s)*(A.c+A.d*s)) • A.point (s,1/s) := by
    rw [A.point_scale hx hy,← hc]
    exact congrArg (fun v => ((A.a+A.b*s)*(A.c+A.d*s)) • A.point v) he
  have hn : tensorVecQ (A.model.bin (1,s)) (A.point (s,1/s)) ∈ opKerQ h := by
    have hv := A.successor (1,s)
    simp only [iX,iY,mul_one,hm,tensor_scale_right,
      (opKerQ h).smul_mem_iff (mul_ne_zero hx hy)] at hv
    exact hv
  have hw : tensorVecQ (A.point (s,1/s)) (A.model.bin (1,s)) ∈ opKerQ h := by
    rw [A.incoming,point,ev_comm _ A.f.x,ev_comm _ A.f.y,ev_comm _ z,
      A.f.point_x,A.f.point_y,A.f.point_z]
    dsimp only
    constructor <;> field_simp
  exact no_two_cycle A.tab.sq.base.finite (A.model.e.point_ne (Or.inl one_ne_zero))
    (A.point_ne _) hn hw


/-- Chords with one fixed endpoint in the affine plane. -/
def along (r s : ℂ) (x y : Bi) : Prop := r*(x.2-y.2) = s*(x.1-y.1)

lemma along_eq {r s t u : ℂ} {x y : Bi} (hd : r*u-s*t ≠ 0)
    (h₁ : along r s x y) (h₂ : along t u x y) : x = y := by
  unfold along at h₁ h₂
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (r*u-s*t)*(x.1-y.1) = 0 from ?_)).resolve_left hd
    linear_combination t * h₁ - r * h₂
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (r*u-s*t)*(x.2-y.2) = 0 from ?_)).resolve_left hd
    linear_combination u * h₁ - s * h₂

lemma along₁ {j : Bi} (hj : j.1*j.2 ≠ 0) (hb : A.b ≠ 0) {r s : ℂ}
    (he : (A.quad (r,s) (A.col j)).2.2 = 0) :
    along (A.iX (r,s)) (A.iY (r,s)) (A.W j) A.P₁ := by
  have ha := A.a0
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hj
  dsimp only [quad,col] at he
  dsimp only [along,W,P₁,onP]
  field_simp
  linear_combination he

lemma along₂ {j : Bi} (hj : j.1*j.2 ≠ 0) (hc : A.c ≠ 0) {r s : ℂ}
    (he : (A.quad (r,s) (A.col j)).1 = 0) :
    along (A.iX (r,s)) (A.iY (r,s)) (A.W j) A.P₂ := by
  have hd := A.d0
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hj
  dsimp only [quad,col] at he
  dsimp only [along,W,P₂,onP]
  field_simp
  linear_combination he

lemma at_e₁₁ {j : Bi} (hj : j.1*j.2 ≠ 0) (hb : A.b ≠ 0)
    (he : (A.pencil₁ j).2.2 = 0) : along A.a A.c (A.W j) A.P₁ := by
  have hh : (A.quad e₁ (A.col j)).2.2 = 0 := by
    rw [A.target_quad₁,Prod.smul_snd,Prod.smul_snd,he,smul_zero]
  simpa [iX,iY] using (A.along₁ hj hb (r := 1) (s := 0) hh)

lemma at_e₁₂ {j : Bi} (hj : j.1*j.2 ≠ 0) (hc : A.c ≠ 0)
    (he : (A.pencil₁ j).1 = 0) : along A.a A.c (A.W j) A.P₂ := by
  have hh : (A.quad e₁ (A.col j)).1 = 0 := by
    rw [A.target_quad₁,Prod.smul_fst,he,smul_zero]
  simpa [iX,iY] using (A.along₂ hj hc (r := 1) (s := 0) hh)

lemma at_e₂₁ {j : Bi} (hj : j.1*j.2 ≠ 0) (hb : A.b ≠ 0)
    (he : (A.pencil₂ j).2.2 = 0) : along A.b A.d (A.W j) A.P₁ := by
  have hh : (A.quad e₂ (A.col j)).2.2 = 0 := by
    rw [A.target_quad₂,Prod.smul_snd,Prod.smul_snd,he,smul_zero]
  simpa [iX,iY] using (A.along₁ hj hb (r := 0) (s := 1) hh)

lemma at_e₂₂ {j : Bi} (hj : j.1*j.2 ≠ 0) (hc : A.c ≠ 0)
    (he : (A.pencil₂ j).1 = 0) : along A.b A.d (A.W j) A.P₂ := by
  have hh : (A.quad e₂ (A.col j)).1 = 0 := by
    rw [A.target_quad₂,Prod.smul_fst,he,smul_zero]
  simpa [iX,iY] using (A.along₂ hj hc (r := 0) (s := 1) hh)

lemma swap_along {r s : ℂ} {x y : Bi} : along r s x y ↔ along s r (x.2,x.1) (y.2,y.1) :=
  eq_comm

lemma no_horizontal {r : ℂ} (hr : r ≠ 0) {x y : Bi} (hx : conic x) (hy : conic y)
    (he : along r 0 x y) : x = y := by
  unfold along at he
  rw [zero_mul] at he
  exact point_ext' hx hy (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hr))

lemma no_vertical {s : ℂ} (hs : s ≠ 0) {x y : Bi} (hx : conic x) (hy : conic y)
    (he : along 0 s x y) : x = y := by
  unfold along at he
  rw [zero_mul] at he
  exact point_ext hx hy (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hs))

lemma next_ne (hb : A.b ≠ 0) (hc : A.c ≠ 0) : A.next₁ ≠ A.next₂ := by
  rw [← A.move_Q₁ hc,← A.move_Q₂ hb]
  exact (A.move_inj.ne (A.Q_ne hb))

lemma next₁_ne_P₁ (hb : A.b ≠ 0) (hc : A.c ≠ 0) : A.next₁ ≠ A.P₁ := by
  rw [← A.move_Q₁ hc]
  exact A.no_loop₁ hc hb

lemma next₂_ne_P₂ (hb : A.b ≠ 0) (hc : A.c ≠ 0) : A.next₂ ≠ A.P₂ := by
  rw [← A.move_Q₂ hb]
  exact A.no_loop₂ hb hc

lemma direct_P₁ {x : Bi} (hb : A.b ≠ 0) (hx : conic x) :
    A.a + x.1*A.b = 0 ↔ x = A.P₁ := by
  rw [add_comm,mul_comm]
  constructor
  · intro he
    apply point_ext hx (A.conicP₁ hb)
    exact (eq_div_iff hb).mpr (by rw [mul_comm];exact eq_neg_of_add_eq_zero_left he)
  · rintro rfl
    dsimp only [P₁,onP]
    rw [mul_div_cancel₀ _ hb,neg_add_cancel]

lemma direct_P₂ {x : Bi} (hc : A.c ≠ 0) (hx : conic x) :
    A.c + x.1*A.d = 0 ↔ x = A.P₂ := by
  constructor
  · intro he
    apply point_ext hx (A.conicP₂ hc)
    exact (eq_div_iff A.d0).mpr (eq_neg_of_add_eq_zero_right he)
  · rintro rfl
    dsimp only [P₂,onP]
    rw [div_mul_cancel₀ _ A.d0,add_neg_cancel]

end Split

end
end PU2.QR3.G10NoPlane
