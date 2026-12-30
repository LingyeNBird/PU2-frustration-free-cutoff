module

public import PU2.QutritRank3G10NoPlaneModels

@[expose] public section


/-!
# Choosing the binary edge and separating the two pencils

A root of the binary evaluation determinant gives an edge. In the
physical basis consisting of its source and target, both binary rows
have zero upper right entry. The two diagonal columns are either
independent, in which case the rows split as two products on the
binary plane, or proportional. In the latter case the determinant has
a double root. This construction also records the nonzero off-plane
coefficients supplied by the absence of branching in either direction.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

open QSkew

variable {u v x y : V} {R S : Pair} {e : Axes z}

lemma axes_of_pair (hz : z ≠ 0) (hu : ev z u = 0) (hv : ev z v = 0)
    (hi : LinearIndependent ℂ ![u,v]) : ∃ e : Axes z, e.b = u ∧ e.a = v := by
  obtain ⟨w,hw⟩ := complete_pair hi
  let F := Frame.mk _ _ _ hw
  obtain ⟨x,h₁,h₂,_⟩ := F.values 1 0 0
  obtain ⟨y,h₃,h₄,_⟩ := F.values 0 1 0
  obtain ⟨e,he,hf,_,_⟩ := Axes.of_dual (b := u) (a := v) (x := x) (y := y) hz
    ((ev_comm _ _).trans h₁) ((ev_comm _ _).trans h₃) ((ev_comm _ _).trans hu)
    ((ev_comm _ _).trans h₂) ((ev_comm _ _).trans h₄) ((ev_comm _ _).trans hv)
  exact ⟨e,he,hf⟩

lemma kernel_two {a b c d : ℂ} (hd : a*d - b*c = 0) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ a*x + b*y = 0 ∧ c*x + d*y = 0 := by
  by_cases h : a ≠ 0 ∨ b ≠ 0
  · exact ⟨-b,a,h.symm.imp neg_ne_zero.mpr id,by ring,by linear_combination hd⟩
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  by_cases hc : c ≠ 0 ∨ d ≠ 0
  · exact ⟨-d,c,hc.symm.imp neg_ne_zero.mpr id,by ring,by ring⟩
  push Not at hc
  obtain ⟨rfl,rfl⟩ := hc
  exact ⟨1,0,Or.inl one_ne_zero,by ring,by ring⟩

lemma binary_edge (A : Square h z) :
    ∃ e : Axes z, tensorVecQ e.b e.a ∈ opKerQ h := by
  obtain ⟨R,S,T⟩ := A.table
  obtain ⟨a,b,ha,hb,hi⟩ := two_of_rank A.rank.ge
  have ha' := mem_binary.mp ha
  have hb' := mem_binary.mp hb
  obtain ⟨p,q,hn,he⟩ := exists_quad_root_c2
    (val₂ R a a * val₂ S a b - val₂ R a b * val₂ S a a)
    (val₂ R a a * val₂ S b b + val₂ R b a * val₂ S a b -
      val₂ R a b * val₂ S b a - val₂ R b b * val₂ S a a)
    (val₂ R b a * val₂ S b b - val₂ R b b * val₂ S b a)
  let u := p • a + q • b
  have hu : u ≠ 0 := mixed_ne hi hn
  have hz : ev z u = 0 := by simp [u,ha',hb']
  have hd : val₂ R u a * val₂ S u b - val₂ R u b * val₂ S u a = 0 := by
    simp only [u,val₂_add_left,val₂_smul_left]
    linear_combination he
  obtain ⟨r,s,hm,hR,hS⟩ := kernel_two hd
  let v := r • a + s • b
  have hv : v ≠ 0 := mixed_ne hi hm
  have hw : ev z v = 0 := by simp [v,ha',hb']
  have hg : tensorVecQ u v ∈ opKerQ h := by
    rw [T.edge,hz,zero_mul]
    change 0 = 0 ∧ val₂ R u v = 0 ∧ val₂ S u v = 0
    simp only [v,val₂_add_right,val₂_smul_right]
    exact ⟨trivial,by linear_combination hR,by linear_combination hS⟩
  have hi' : LinearIndependent ℂ ![u,v] := by
    apply li_of_ne_ray hu hv
    intro h₀
    exact no_loop A.base.finite hu (ray_edge hg rfl h₀.symm)
  obtain ⟨e,hx,hy⟩ := axes_of_pair A.nz hz hw hi'
  exact ⟨e,by rwa [hx,hy]⟩

def value (u v : V) : Pair →ₗ[ℂ] ℂ := (ev v).comp (firstEval u)

lemma value_apply (u v : V) (R : Pair) : value u v R = ev v (firstEval u R) := rfl

lemma value_rev (u v : V) (R : Pair) : value u v R = ev u (lastEval v R) :=
  (ev_swap_pair _ _ _).symm

lemma vanish_row (hr : R ∈ rowSpaceQ h) (he : tensorVecQ u v ∈ opKerQ h) :
    value u v R = 0 :=
  (Table.dot_first R u v).symm.trans ((mem_opKerQ_iff_forall_rowSpaceQ _ _).mp he R hr)

lemma nonzero_diag (T : Table h z R S) (hu : u ≠ 0) (hz : ev z u = 0) :
    value u u R ≠ 0 ∨ value u u S ≠ 0 := by
  by_contra! he
  exact no_loop T.sq.base.finite hu ((T.edge u u).mpr ⟨by rw [hz,zero_mul],he⟩)

lemma pivot (T : Table h z R S) (hu : value u u R ≠ 0) :
    ∃ R' S', Table h z R' S' ∧ value u u R' = 1 ∧ value u u S' = 0 := by
  let R' := (value u u R)⁻¹ • R
  have ht : Table h z R' S := by
    simpa only [one_smul] using OnlySquare.scale T (inv_ne_zero hu) one_ne_zero
  have he : value u u R' = 1 := by
    rw [show R' = (value u u R)⁻¹ • R from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  refine ⟨R',_,ht.shear (value u u S) one_ne_zero,he,?_⟩
  rw [one_smul,map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]

lemma start_table (A : Square h z) (e : Axes z) :
    ∃ R S, Table h z R S ∧ value e.b e.b R = 1 ∧ value e.b e.b S = 0 := by
  obtain ⟨R,S,T⟩ := A.table
  rcases nonzero_diag T e.nb e.zb with hr | hs
  · exact pivot T hr
  · exact pivot T.swap hs

lemma leftover (T : Table h z R S)
    (h₀ : value e.b e.b S = 0) (h₁ : value e.b e.a S = 0)
    (h₂ : value e.a e.a S = 0) : value e.a e.b S ≠ 0 := by
  intro h₃
  have hm : S ∈ silent h z := by
    refine ⟨T.snd,?_⟩
    intro u hu
    obtain ⟨r,s,rfl⟩ := mix_of_mem e.phys.ab T.sq.rank (mem_binary.mpr e.zb)
      (mem_binary.mpr e.za) (mem_binary.mpr hu)
    change val₂ S e.b e.b = 0 at h₀
    change val₂ S e.b e.a = 0 at h₁
    change val₂ S e.a e.a = 0 at h₂
    change val₂ S e.a e.b = 0 at h₃
    rw [Table.dot_first]
    change val₂ S (r • e.b + s • e.a) (r • e.b + s • e.a) = 0
    simp [val₂_add_left,val₂_add_right,val₂_smul_left,val₂_smul_right,h₀,h₁,h₂,h₃]
  obtain ⟨k,hk⟩ := T.sq.base.proportional T.sq.nz (silent_left T.sq.row)
    T.sq.factor.nz hm
  exact one_ne_zero (T.cancel (-k) 0 1
    (by rw [neg_smul,zero_smul,add_zero,one_smul,hk,neg_add_cancel])).2.2

/-- Simple roots. The factors on the two sites need not be in the same basis. -/
structure SplitSeed (h : TwoQuditOp 3) (z : V) where
  e : Axes z
  R : Pair
  S : Pair
  tab : Table h z R S
  r₀ : value e.b e.b R = 1
  r₁ : value e.b e.a R = 0
  r₂ : value e.a e.a R = 0
  s₀ : value e.b e.b S = 0
  s₁ : value e.b e.a S = 0
  s₂ : value e.a e.a S = 1

/-- The tangent case. In the binary basis the rows are r xx + yy and yx. -/
structure DoubleSeed (h : TwoQuditOp 3) (z : V) where
  e : Axes z
  R : Pair
  S : Pair
  tab : Table h z R S
  r : ℂ
  rn : r ≠ 0
  r₀ : value e.b e.b R = r
  r₁ : value e.b e.a R = 0
  r₂ : value e.a e.a R = 1
  r₃ : value e.a e.b R = 0
  s₀ : value e.b e.b S = 0
  s₁ : value e.b e.a S = 0
  s₂ : value e.a e.a S = 0
  s₃ : value e.a e.b S = 1

theorem seeds (A : Square h z) : Nonempty (SplitSeed h z) ∨ Nonempty (DoubleSeed h z) := by
  obtain ⟨e,he⟩ := binary_edge A
  obtain ⟨R,S,T,hr,hs⟩ := start_table A e
  by_cases hd : value e.a e.a S = 0
  · have hu := (nonzero_diag T e.na e.za).resolve_right (not_not.mpr hd)
    have hv := leftover T hs (vanish_row T.snd he) hd
    let a := (value e.a e.a R)⁻¹
    let b := (value e.a e.b S)⁻¹
    have ha : a ≠ 0 := inv_ne_zero hu
    have hb : b ≠ 0 := inv_ne_zero hv
    let U := OnlySquare.scale T ha hb
    have ht : value e.a e.b (b • S) = 1 := by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
    have hk : value e.a e.a (b • S) = 0 := by rw [map_smul,hd,smul_zero]
    let V' := (U.swap.shear (value e.a e.b (a • R)) one_ne_zero).swap
    refine Or.inr ⟨⟨e,_,_,V',a,ha,?_,vanish_row V'.fst he,?_,?_,?_,vanish_row V'.snd he,
      hk,ht⟩⟩
    · simp only [one_smul,map_sub,map_smul,smul_eq_mul,hr,hs,mul_zero,mul_one,sub_zero]
    · rw [one_smul,map_sub,map_smul _ _ (b • S),hk,smul_zero,sub_zero,
        map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
    · rw [one_smul,map_sub,map_smul _ _ (b • S),ht,smul_eq_mul,mul_one,sub_self]
    · rw [map_smul,hs,smul_zero]
  have hh := OnlySquare.scale T one_ne_zero (inv_ne_zero hd)
  let S' := (value e.a e.a S)⁻¹ • S
  have U : Table h z R S' := by simpa only [one_smul] using hh
  have ht : value e.a e.a S' = 1 := by rw [show S' = (value e.a e.a S)⁻¹ • S from rfl,
    map_smul,smul_eq_mul,inv_mul_cancel₀ hd]
  have hk : value e.b e.b S' = 0 := by simp [S',hs]
  let W := (U.swap.shear (value e.a e.a R) one_ne_zero).swap
  refine Or.inl ⟨⟨e,_,_,W,?_,vanish_row W.fst he,?_,hk,vanish_row W.snd he,ht⟩⟩
  · rw [one_smul,map_sub,map_smul,hk,smul_zero,sub_zero,hr]
  · rw [one_smul,map_sub,map_smul,ht,smul_eq_mul,mul_one,sub_self]


/-- Two independent frames on the two sites of a split binary pencil.
The diagonal entries are one. -/
structure Rectangle (h : TwoQuditOp 3) (z : V) where
  f : Axes z
  e : Axes z
  R : Pair
  S : Pair
  tab : Table h z R S
  r₀ : value f.b e.b R = 1
  r₁ : value f.b e.a R = 0
  r₂ : value f.a e.a R = 0
  r₃ : value f.a e.b R = 0
  s₀ : value f.b e.b S = 0
  s₁ : value f.b e.a S = 0
  s₂ : value f.a e.a S = 1
  s₃ : value f.a e.b S = 0

lemma shift_indep {u v : V} (hi : LinearIndependent ℂ ![u,v]) (k : ℂ) :
    LinearIndependent ℂ ![u,v - k • u] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  have hf : (a-b*k) • u + b • v = 0 := by linear_combination (norm := module) he
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp hi _ _ hf
  rw [hb,zero_mul,sub_zero] at ha
  exact ⟨ha,hb⟩

lemma shift_indep' {u v : V} (hi : LinearIndependent ℂ ![u,v]) (k : ℂ) :
    LinearIndependent ℂ ![u - k • v,v] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  have hf : a • u + (b-a*k) • v = 0 := by linear_combination (norm := module) he
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp hi _ _ hf
  rw [ha,zero_mul,sub_zero] at hb
  exact ⟨ha,hb⟩

lemma value_shift_left (u v w : V) (k : ℂ) (R : Pair) :
    value (u - k • v) w R = value u w R - k * value v w R := by
  simp only [value_apply,← rows_apply,map_sub,map_smul,smul_eq_mul]

lemma value_shift_right (u v w : V) (k : ℂ) (R : Pair) :
    value u (v - k • w) R = value u v R - k * value u w R := by
  rw [value_apply,value_apply,value_apply,ev_comm (v - _),map_sub,map_smul,smul_eq_mul,
    ev_comm _ v,ev_comm _ w]

lemma SplitSeed.rectangle (D : SplitSeed h z) : Nonempty (Rectangle h z) := by
  let k := value D.e.a D.e.b D.R
  let l := value D.e.a D.e.b D.S
  have h₁ : ev z (D.e.a - k • D.e.b) = 0 := by simp [D.e.za,D.e.zb]
  have h₂ : ev z (D.e.b - l • D.e.a) = 0 := by simp [D.e.za,D.e.zb]
  obtain ⟨f,hb,ha⟩ := axes_of_pair D.e.nz D.e.zb h₁ (shift_indep D.e.phys.ab k)
  obtain ⟨e,hx,hy⟩ := axes_of_pair D.e.nz h₂ D.e.za (shift_indep' D.e.phys.ab l)
  refine ⟨⟨f,e,D.R,D.S,D.tab,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;>
    simp only [hb,ha,hx,hy,value_shift_left,value_shift_right,
      D.r₀,D.r₁,D.r₂,D.s₀,D.s₁,D.s₂,k,l] <;> ring

lemma out_unit (T : Table h z R S) (hs : NoSucc h) (e : Axes z)
    (hu : u ≠ 0) (hz : ev z u = 0) (hb : value u e.b S = 0)
    (ha : value u e.a S = 0) : value u e.d S ≠ 0 := by
  intro hd
  have hf : firstEval u S = 0 := e.zero hb ha hd
  exact pairLI_right_ne (T.out_indep hu hz (hs u hu)) hf

lemma in_unit (T : Table h z R S) (hp : NoPred h) (e : Axes z)
    (hu : u ≠ 0) (hz : ev z u = 0) (hb : value e.b u S = 0)
    (ha : value e.a u S = 0) : value e.d u S ≠ 0 := by
  intro hd
  rw [value_rev] at hb ha hd
  have hf : lastEval u S = 0 := e.zero hb ha hd
  exact pairLI_right_ne (T.in_indep hu hz (hp u hu)) hf

/-- Removing the last square coefficient of either row does not
change a table or its cancellation test. -/
lemma subtract_square (T : Table h z R S) (a b : ℂ) :
    Table h z (R - a • tensorVecQ z z) (S - b • tensorVecQ z z) := by
  refine ⟨T.sq,Submodule.sub_mem _ T.fst (Submodule.smul_mem _ _ T.sq.row),
    Submodule.sub_mem _ T.snd (Submodule.smul_mem _ _ T.sq.row),?_⟩
  intro r s t he
  have ht : (r - s*a - t*b) • tensorVecQ z z + s • R + t • S = 0 := by
    linear_combination (norm := module) he
  obtain ⟨h₁,h₂,h₃⟩ := T.cancel _ _ _ ht
  simp only [h₂,h₃,zero_mul,sub_zero] at h₁
  exact ⟨h₁,h₂,h₃⟩

lemma pair_by_entries (f e : Axes z) {R S : Pair}
    (hb : ∀ v, v = e.b ∨ v = e.a ∨ v = e.d → value f.b v R = value f.b v S)
    (ha : ∀ v, v = e.b ∨ v = e.a ∨ v = e.d → value f.a v R = value f.a v S)
    (hd : ∀ v, v = e.b ∨ v = e.a ∨ v = e.d → value f.d v R = value f.d v S) : R = S := by
  apply f.pair_eq
  · exact e.eq (hb _ (.inl rfl)) (hb _ (.inr (.inl rfl))) (hb _ (.inr (.inr rfl)))
  · exact e.eq (ha _ (.inl rfl)) (ha _ (.inr (.inl rfl))) (ha _ (.inr (.inr rfl)))
  · exact e.eq (hd _ (.inl rfl)) (hd _ (.inr (.inl rfl))) (hd _ (.inr (.inr rfl)))

namespace Rectangle
variable (D : Rectangle h z)

lemma outR (hs : NoSucc h) : value D.f.a D.e.d D.R ≠ 0 :=
  out_unit D.tab.swap hs D.e D.f.na D.f.za D.r₃ D.r₂

lemma outS (hs : NoSucc h) : value D.f.b D.e.d D.S ≠ 0 :=
  out_unit D.tab hs D.e D.f.nb D.f.zb D.s₀ D.s₁

lemma inR (hp : NoPred h) : value D.f.d D.e.a D.R ≠ 0 :=
  in_unit D.tab.swap hp D.f D.e.na D.e.za D.r₁ D.r₂

lemma inS (hp : NoPred h) : value D.f.d D.e.b D.S ≠ 0 :=
  in_unit D.tab hp D.f D.e.nb D.e.zb D.s₀ D.s₃

lemma edge₁ : tensorVecQ D.f.a D.e.b ∈ opKerQ h :=
  (D.tab.edge _ _).mpr ⟨by rw [D.f.za,zero_mul],D.r₃,D.s₃⟩

lemma edge₂ : tensorVecQ D.f.b D.e.a ∈ opKerQ h :=
  (D.tab.edge _ _).mpr ⟨by rw [D.f.zb,zero_mul],D.r₁,D.s₁⟩

lemma distinct₁ : ray D.f.a ≠ ray D.e.b := by
  intro he
  exact no_loop D.tab.sq.base.finite D.e.nb (ray_edge D.edge₁ he rfl)

lemma distinct₂ : ray D.f.b ≠ ray D.e.a := by
  intro he
  exact no_loop D.tab.sq.base.finite D.e.na (ray_edge D.edge₂ he rfl)

lemma distinct_either : ray D.f.b ≠ ray D.e.b ∨ ray D.f.a ≠ ray D.e.a := by
  by_contra! he
  exact no_two_cycle D.tab.sq.base.finite D.e.nb D.e.na
    (ray_edge D.edge₂ he.1 rfl) (ray_edge D.edge₁ he.2 rfl)

end Rectangle

namespace DoubleSeed
variable (D : DoubleSeed h z)

lemma outS (hs : NoSucc h) : value D.e.b D.e.d D.S ≠ 0 :=
  out_unit D.tab hs D.e D.e.nb D.e.zb D.s₀ D.s₁

lemma inS (hp : NoPred h) : value D.e.d D.e.a D.S ≠ 0 :=
  in_unit D.tab hp D.e D.e.na D.e.za D.s₁ D.s₂

lemma det_eval (r s : ℂ) :
    let v := D.e.point r s 0
    value v D.e.b D.R * value v D.e.a D.S - value v D.e.a D.R * value v D.e.b D.S =
      -s^2 := by
  have lin (u : V) (R : Pair) : value (D.e.point r s 0) u R =
      r * value D.e.b u R + s * value D.e.a u R := by
    simp only [value_apply,D.e.point_first,zero_smul,add_zero,map_add,map_smul,smul_eq_mul]
  dsimp only
  simp only [lin,D.r₀,D.r₁,D.r₂,D.r₃,D.s₀,D.s₁,D.s₂,D.s₃]
  ring

end DoubleSeed

theorem binary_cases (A : Square h z) : Nonempty (Rectangle h z) ∨ Nonempty (DoubleSeed h z) := by
  rcases seeds A with H | H
  · exact Or.inl H.some.rectangle
  · exact Or.inr H

end
end PU2.QR3.G10NoPlane
