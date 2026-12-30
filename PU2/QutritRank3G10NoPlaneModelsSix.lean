module

public import PU2.QutritRank3G10NoPlaneModelsSplit
public import PU2.QutritRank3G10NoPlaneModelsRank

@[expose] public section


/-!
# Six coordinates on the initial triple for a split pencil

Write a triple as four last-site vectors U = Xz, V = Yz, P = Yx
and Q = Xy. The other two binary pairs are B V and D U. The final
bond puts U and V in the binary plane and determines the evaluations
of P at the first target and of Q at the second target. We use the
opposite evaluations for the two remaining free coordinates.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

abbrev Six := Bi × Bi × Bi

def readOne (e : Axes z) (h : TwoQuditOp 3) : GS h 1 →ₗ[ℂ] Bi :=
  ((scalar h).comp (cut h 0 e.x)).prod ((scalar h).comp (cut h 0 e.y))

def after (h : TwoQuditOp 3) (x y : V) : GS h 3 →ₗ[ℂ] GS h 1 :=
  (cut h 1 y).comp (cut h 2 x)

lemma scalar_injective (h : TwoQuditOp 3) : Function.Injective (scalar h) := by
  intro x y he
  apply Subtype.ext
  funext t
  rw [Subsingleton.elim t Fin.elim0]
  exact he

lemma letter_zero (e : Axes z) {T : GS h 1} (ht : readOne e h T = 0)
    (hz : cut h 0 z T = 0) : T = 0 := by
  apply cut_frame e.forms _ _ hz
  · apply scalar_injective h
    rw [map_zero]
    exact congrArg Prod.fst ht
  · apply scalar_injective h
    rw [map_zero]
    exact congrArg Prod.snd ht

lemma pair_zero (e : Axes z) {T : GS h 2} (hx : cut h 1 e.x T = 0)
    (hy : cut h 1 e.y T = 0) (hz : cut h 1 z T = 0) : T = 0 :=
  cut_frame e.forms hx hy hz


namespace Split

variable (A : Split h z)

def out (v : V) : GS h 1 →ₗ[ℂ] Bi :=
  ((scalar h).prodMap (scalar h)).comp (A.model.act 0 v)

lemma out_eval (u : V) (T : GS h 1) :
    let x := (readOne A.e h T).1
    let y := (readOne A.e h T).2
    let t := scalar h (cut h 0 z T)
    A.out u T =
    (ev u A.f.x*x - ev u z*y - A.B*ev u A.f.y*t,
     ev u A.f.y*y - ev u z*x - A.D*ev u A.f.x*t) := by
  dsimp only
  apply Prod.ext
  · change scalar h ((A.model.act 0 u T).1) = _
    rw [Model.act_fst]
    simp only [model,map_add,map_smul,map_neg,smul_eq_mul,readOne,
      LinearMap.prod_apply,LinearMap.comp_apply,Function.prod]
    ring
  · change scalar h ((A.model.act 0 u T).2) = _
    rw [Model.act_snd]
    simp only [model,map_add,map_smul,map_neg,smul_eq_mul,readOne,
      LinearMap.prod_apply,LinearMap.comp_apply,Function.prod]
    ring

def E (w : Bi) : Bi := (A.a*w.1,A.c*w.2)
def F (w : Bi) : Bi := (A.b*w.1,A.d*w.2)
def G (w : Bi) : Bi := (A.p*w.1 - w.2,A.q*w.2 - w.1)

lemma out_b (T : GS h 1) :
    A.out A.e.b T = (A.a*(readOne A.e h T).1 - A.B*A.c*scalar h (cut h 0 z T),
      A.c*(readOne A.e h T).2 - A.D*A.a*scalar h (cut h 0 z T)) := by
  rw [out_eval]
  simp only [A.e.bz,zero_mul,sub_zero,a,c]

lemma out_a (T : GS h 1) :
    A.out A.e.a T = (A.b*(readOne A.e h T).1 - A.B*A.d*scalar h (cut h 0 z T),
      A.d*(readOne A.e h T).2 - A.D*A.b*scalar h (cut h 0 z T)) := by
  rw [out_eval]
  simp only [A.e.az,zero_mul,sub_zero,b,d]

lemma out_E {T : GS h 1} (ht : cut h 0 z T = 0) :
    A.out A.e.b T = A.E (readOne A.e h T) := by
  rw [out_b,ht,map_zero,mul_zero,mul_zero,sub_zero,sub_zero]
  rfl

lemma out_F {T : GS h 1} (ht : cut h 0 z T = 0) :
    A.out A.e.a T = A.F (readOne A.e h T) := by
  rw [out_a,ht,map_zero,mul_zero,mul_zero,sub_zero,sub_zero]
  rfl

lemma out_G {T : GS h 1} (ht : cut h 0 z T = 0) :
    A.out A.e.d T = A.G (readOne A.e h T) := by
  rw [out_eval]
  simp only [ht,map_zero,mul_zero,sub_zero,A.e.dz,one_mul,G,p,q]

lemma relation (T : GS h 2) :
    A.out A.e.b (cut h 1 A.e.x T) + A.out A.e.a (cut h 1 A.e.y T) +
      A.out A.e.d (cut h 1 z T) = 0 := by
  have hb := congrArg ((scalar h).prodMap (scalar h)) (A.model.bond T)
  rw [map_add,map_add,map_zero] at hb
  exact hb

def U := after h A.f.x z
def Vv := after h A.f.y z
def P := after h A.f.y A.e.x
def Q := after h A.f.x A.e.y

lemma U_z (Z : GS h 3) : cut h 0 z (A.U Z) = 0 :=
  A.model.square_cut (cut h 2 A.f.x Z)

lemma V_z (Z : GS h 3) : cut h 0 z (A.Vv Z) = 0 :=
  A.model.square_cut (cut h 2 A.f.y Z)

lemma diagX {Z : GS h 3} (hz : cut h 2 z Z = 0) :
    cut h 1 A.e.x (cut h 2 A.f.x Z) = A.B • A.Vv Z := by
  have he := row_cut A.tab.fst Z
  have hn : cut h 2 (-z) Z = 0 := by
    simpa only [neg_one_smul,hz,smul_zero] using QSkew.cut_smul Z (-1) z
  have hn' : cut h 2 (-(A.B • A.f.y)) Z = -(A.B • cut h 2 A.f.y Z) := by
    rw [← QSkew.cut_smul]
    apply Subtype.ext
    funext t
    simp [cut_apply,Finset.sum_neg_distrib]
  rw [hn,map_zero,add_zero,hn',map_neg,map_smul,← sub_eq_add_neg,sub_eq_zero] at he
  exact he

lemma diagY {Z : GS h 3} (hz : cut h 2 z Z = 0) :
    cut h 1 A.e.y (cut h 2 A.f.y Z) = A.D • A.U Z := by
  have he := row_cut A.tab.snd Z
  have hn : cut h 2 (-z) Z = 0 := by
    simpa only [neg_one_smul,hz,smul_zero] using QSkew.cut_smul Z (-1) z
  have hn' : cut h 2 (-(A.D • A.f.x)) Z = -(A.D • cut h 2 A.f.x Z) := by
    rw [← QSkew.cut_smul]
    apply Subtype.ext
    funext t
    simp [cut_apply,Finset.sum_neg_distrib]
  rw [hn,map_zero,zero_add,hn',map_neg,map_smul,← sub_eq_add_neg,sub_eq_zero] at he
  exact he

def Uv (Z : GS h 3) := readOne A.e h (A.U Z)
def Vb (Z : GS h 3) := readOne A.e h (A.Vv Z)

def L (u v : Bi) := -(A.D • A.F u) - A.G v
def R (u v : Bi) := -(A.B • A.E v) - A.G u

lemma left_P {Z : GS h 3} (hz : cut h 2 z Z = 0) :
    A.out A.e.b (A.P Z) = A.L (A.Uv Z) (A.Vb Z) := by
  have he := A.relation (cut h 2 A.f.y Z)
  rw [A.diagY hz,map_smul,A.out_F (A.U_z Z)] at he
  change A.out A.e.b (A.P Z) + A.D • A.F (A.Uv Z) + A.out A.e.d (A.Vv Z) = 0 at he
  rw [A.out_G (A.V_z Z)] at he
  unfold L Vb
  linear_combination (norm := module) he

lemma right_Q {Z : GS h 3} (hz : cut h 2 z Z = 0) :
    A.out A.e.a (A.Q Z) = A.R (A.Uv Z) (A.Vb Z) := by
  have he := A.relation (cut h 2 A.f.x Z)
  rw [A.diagX hz,map_smul,A.out_E (A.V_z Z)] at he
  change A.B • A.E (A.Vb Z) + A.out A.e.a (A.Q Z) + A.out A.e.d (A.U Z) = 0 at he
  rw [A.out_G (A.U_z Z)] at he
  unfold R Uv
  linear_combination (norm := module) he


/-- The two coordinates of the kernel of middle contraction. -/
def twoModes : GS h 3 →ₗ[ℂ] Bi :=
  ((LinearMap.snd ℂ ℂ ℂ).comp ((A.out A.e.a).comp A.P)).prod
    ((LinearMap.fst ℂ ℂ ℂ).comp ((A.out A.e.b).comp A.Q))

def six : QBoundary.D h 3 z →ₗ[ℂ] Six :=
  (((readOne A.e h).comp A.U).prod
    (((readOne A.e h).comp A.Vv).prod A.twoModes)).comp (QBoundary.D h 3 z).subtype

lemma six_apply (Z : QBoundary.D h 3 z) :
    A.six Z = (A.Uv Z.val,A.Vb Z.val,
      (A.out A.e.a (A.P Z.val)).2,(A.out A.e.b (A.Q Z.val)).1) := by
  rw [six,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.prod_apply]
  rfl

/-- Covectors of the two independent output lines. -/
def l₁ : Bi := (A.D*A.a,A.B*A.c)
def l₂ : Bi := (A.D*A.b,A.B*A.d)

def dir₁ : Bi := (A.B*A.c,-(A.D*A.a))
def dir₂ : Bi := (A.B*A.d,-(A.D*A.b))

lemma det_dir : wedge A.dir₁ A.dir₂ = A.B*A.D*A.delta := by
  unfold wedge dir₁ dir₂ delta
  dsimp
  ring

lemma independent : wedge A.dir₁ A.dir₂ ≠ 0 := by
  rw [A.det_dir]
  exact mul_ne_zero (mul_ne_zero A.B0 A.D0) A.delta0

lemma balance (T : GS h 1) :
    dot A.l₁ (A.out A.e.a T) = dot A.l₂ (A.out A.e.b T) := by
  rw [A.out_a,A.out_b]
  simp only [dot,l₁,l₂]
  ring

lemma out_zero {T : GS h 1} (he : A.out A.e.b T = 0) (hf : A.out A.e.a T = 0) :
    T = 0 := by
  rw [A.out_b] at he
  rw [A.out_a] at hf
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.fst hf
  have h₃ := congrArg Prod.snd hf
  dsimp only [Prod.fst_zero,Prod.snd_zero] at h₁ h₂ h₃
  have h₀ : scalar h (cut h 0 z T) = 0 := by
    apply (mul_eq_zero.mp (show (A.B*A.delta)*scalar h (cut h 0 z T) = 0 from ?_)).resolve_left
      (mul_ne_zero A.B0 A.delta0)
    unfold delta
    linear_combination A.b * h₁ - A.a * h₂
  rw [h₀,mul_zero,sub_zero] at h₁ h₃
  exact letter_zero A.e (Prod.ext ((mul_eq_zero.mp h₁).resolve_left A.a0)
    ((mul_eq_zero.mp h₃).resolve_left A.d0)) (scalar_injective h (h₀.trans (map_zero _).symm))

lemma first_left {x y : Bi} (hs : x.2 = y.2) (ht : dot A.l₁ x = dot A.l₁ y) : x = y := by
  unfold dot l₁ at ht
  dsimp only at ht
  rw [hs] at ht
  exact Prod.ext (mul_left_cancel₀ (mul_ne_zero A.D0 A.a0) (add_right_cancel ht)) hs

lemma first_right {x y : Bi} (hs : x.1 = y.1) (ht : dot A.l₂ x = dot A.l₂ y) : x = y := by
  unfold dot l₂ at ht
  dsimp only at ht
  rw [hs] at ht
  exact Prod.ext hs (mul_left_cancel₀ (mul_ne_zero A.B0 A.d0) (add_left_cancel ht))

lemma six_inj : Function.Injective A.six := by
  rw [injective_iff_map_eq_zero]
  intro Z he
  rw [A.six_apply] at he
  have hz : cut h 2 z Z.val = 0 := LinearMap.mem_ker.mp Z.property
  have hu : A.Uv Z.val = 0 := congrArg Prod.fst he
  have hv : A.Vb Z.val = 0 := congrArg Prod.fst (congrArg Prod.snd he)
  have ht := congrArg Prod.snd (congrArg Prod.snd he)
  have hx := letter_zero (T := A.U Z.val) A.e hu (A.U_z Z.val)
  have hy := letter_zero (T := A.Vv Z.val) A.e hv (A.V_z Z.val)
  have hp := A.left_P hz
  have hq := A.right_Q hz
  rw [hu,hv,show A.L 0 0 = 0 by simp [L,F,G]] at hp
  rw [hu,hv,show A.R 0 0 = 0 by simp [R,E,G]] at hq
  have hP : A.P Z.val = 0 := by
    apply A.out_zero hp
    apply A.first_left (congrArg Prod.fst ht)
    rw [A.balance,hp,dot_zero,dot_zero]
  have hQ : A.Q Z.val = 0 := by
    refine A.out_zero (A.first_right (congrArg Prod.snd ht) ?_) hq
    rw [← A.balance,hq,dot_zero,dot_zero]
  apply Subtype.ext
  refine cut_frame A.f.forms ?_ ?_ hz
  · exact pair_zero A.e ((A.diagX hz).trans (by rw [hy,smul_zero])) hQ hx
  · exact pair_zero A.e hP ((A.diagY hz).trans (by rw [hx,smul_zero])) hy

lemma onto_six {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (f : S →ₗ[ℂ] Six) (hi : Function.Injective f)
    (hd : Module.finrank ℂ S = 6) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hi,hd]
  simp only [Six,Bi,Module.finrank_prod,Module.finrank_self]

lemma six_surj : Function.Surjective A.six :=
  onto_six (E := GS h 3) (QBoundary.D h 3 z) A.six A.six_inj A.tab.sq.D3

/-- Equivalent coordinates, retaining two constrained pairs instead of
choosing an affine section of each lost mode. -/
structure Input (A : Split h z) where
  u : Bi
  v : Bi
  m : Bi
  n : Bi
  left : dot A.l₁ m = dot A.l₂ (A.L u v)
  right : dot A.l₂ n = dot A.l₁ (A.R u v)

def data (Z : QBoundary.D h 3 z) : A.Input where
  u := A.Uv Z.val
  v := A.Vb Z.val
  m := A.out A.e.a (A.P Z.val)
  n := A.out A.e.b (A.Q Z.val)
  left := by rw [A.balance,A.left_P (LinearMap.mem_ker.mp Z.property)]
  right := by rw [← A.balance,A.right_Q (LinearMap.mem_ker.mp Z.property)]

lemma input_ext {i j : A.Input} (hu : i.u = j.u) (hv : i.v = j.v)
    (hm : i.m.2 = j.m.2) (hn : i.n.1 = j.n.1) : i = j := by
  have h₁ : i.m = j.m := A.first_left hm (by rw [i.left,hu,hv,j.left])
  have h₂ : i.n = j.n := A.first_right hn (by rw [i.right,hu,hv,j.right])
  cases i
  cases j
  simp only [Input.mk.injEq]
  exact ⟨hu,hv,h₁,h₂⟩

lemma realize (i : A.Input) : ∃ Z, A.data Z = i := by
  obtain ⟨Z,hZ⟩ := A.six_surj (i.u,i.v,i.m.2,i.n.1)
  rw [A.six_apply] at hZ
  obtain ⟨hu,hv,hm,hn⟩ := (show A.Uv Z.val = i.u ∧ A.Vb Z.val = i.v ∧
      (A.out A.e.a (A.P Z.val)).2 = i.m.2 ∧ (A.out A.e.b (A.Q Z.val)).1 = i.n.1 by
    simpa only [Prod.mk.injEq] using hZ)
  exact ⟨Z,A.input_ext hu hv hm hn⟩

/-- Free middle contractions, with two lifts along the binary modes. -/
lemma lift_uv (u v : Bi) : ∃ i : A.Input, i.u = u ∧ i.v = v := by
  obtain ⟨Z,hZ⟩ := A.six_surj (u,v,0)
  rw [A.six_apply] at hZ
  exact ⟨A.data Z,congrArg Prod.fst hZ,congrArg Prod.fst (congrArg Prod.snd hZ)⟩

def mode₁ : A.Input := ⟨0,0,A.dir₁,0,by simp [dot,dir₁,l₁,L,F,G]; ring,
  by simp [dot,R,E,G]⟩

def mode₂ : A.Input := ⟨0,0,0,A.dir₂,by simp [dot,L,F,G],
  by simp [dot,dir₂,l₂,R,E,G]; ring⟩

/-- If c(s) continues to a binary letter w, the corresponding
input is a pure tensor. This works on and off the binary plane. -/
def product (r s : ℂ) (w : Bi)
    (h₁ : A.Xc r s * w.1 = r*s * w.2)
    (h₂ : A.Yc r s * w.2 = r*s * w.1) : A.Input where
  u := (r^2*s) • w
  v := (r*s^2) • w
  m := (A.B*s^3) • A.F w
  n := (A.D*r^3) • A.E w
  left := by
    unfold Xc at h₁
    unfold Yc at h₂
    simp only [dot,l₁,l₂,L,F,G,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_neg,Prod.snd_neg,smul_eq_mul]
    linear_combination A.D*A.b*s * h₁ + A.B*A.d*s * h₂
  right := by
    unfold Xc at h₁
    unfold Yc at h₂
    simp only [dot,l₁,l₂,R,E,G,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_neg,Prod.snd_neg,smul_eq_mul]
    linear_combination A.D*A.a*r * h₁ + A.B*A.c*r * h₂

end Split

end
end PU2.QR3.G10NoPlane
