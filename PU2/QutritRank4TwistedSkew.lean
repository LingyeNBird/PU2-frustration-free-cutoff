module

public import PU2.QutritRank4RowNormalForm

@[expose] public section


/-!
# A common twist for all product-free pencils

A normalized prolongation gives four explicit pairs. Three independent
differences are the alternating tensors after a change G on the second
factor. In the absence of predecessor planes the twist G is unique up
to scalar. This is a direct eigenvector calculation.
-/

namespace PU2
namespace QBranch
open QBoundary QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Frame

def reflected (e : Frame) : Frame :=
  ⟨e.c,-e.b,e.a,by
    apply triple_of_cancel
    intro x y z he
    have ht : z • e.a + (-y) • e.b + x • e.c = 0 := by
      rw [neg_smul]
      rw [smul_neg] at he
      exact (show z • e.a + -(y • e.b) + x • e.c =
        x • e.c + -(y • e.b) + z • e.a by abel).trans he
    obtain ⟨hz,hy,hx⟩ := triple_cancel e.li ht
    exact ⟨hx,neg_eq_zero.mp hy,hz⟩⟩

def change (e f : Frame) : V ≃ₗ[ℂ] V := e.basis.equiv f.basis (Equiv.refl _)

lemma change_vec (e f : Frame) (i : Fin 3) : e.change f (e.vector i) = f.vector i := by
  rw [← e.basis_eq,← f.basis_eq]
  simp [change]

lemma change_a (e f : Frame) : e.change f e.a = f.a := change_vec e f 0
lemma change_b (e f : Frame) : e.change f e.b = f.b := change_vec e f 1
lemma change_c (e f : Frame) : e.change f e.c = f.c := change_vec e f 2

def mapped (e : Frame) (G : V ≃ₗ[ℂ] V) : Frame :=
  ⟨G e.a,G e.b,G e.c,by
    apply triple_of_cancel
    intro x y z he
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add] at he
    exact triple_cancel e.li (G.map_eq_zero_iff.mp he)⟩

end Frame

/-- Four kernel pairs from a prolonged pencil, and the original
generators which give their common first basis. -/
structure Grid (h : TwoQuditOp 3) (z : V) where
  x : V
  y : V
  xy : LinearIndependent ℂ ![x,y]
  zx : ev z x = 0
  zy : ev z y = 0
  e : Frame
  f : Frame
  left : tensorVecQ x e.a + tensorVecQ y e.b ∈ pencil h z
  right : tensorVecQ x e.b + tensorVecQ y e.c ∈ pencil h z
  aa : tensorVecQ e.a f.a + tensorVecQ e.b f.b ∈ opKerQ h
  ab : tensorVecQ e.a f.b + tensorVecQ e.b f.c ∈ opKerQ h
  ba : tensorVecQ e.b f.a + tensorVecQ e.c f.b ∈ opKerQ h
  bb : tensorVecQ e.b f.b + tensorVecQ e.c f.c ∈ opKerQ h

theorem grid_of_empty (hp : NoPred h) (hd : 2 ≤ dim h 3)
    (hz : z ≠ 0) (hr : Module.finrank ℂ (pencil h z) = 2) (he : EmptyPencil h z) :
    Nonempty (Grid h z) := by
  obtain ⟨x,y,hx,hy,hli⟩ := two_of_rank (plane_dim hz).ge
  have hx' := LinearMap.mem_ker.mp hx
  have hy' := LinearMap.mem_ker.mp hy
  have h₂ := (row_pencil_rank (h := h) hz hli hx' hy').trans hr
  obtain ⟨e,hm,hn⟩ := (rows_of_empty he hli).normal_basis h₂.ge
  have hm' : tensorVecQ x e.a + tensorVecQ y e.b ∈ pencil h z := hm
  have hn' : tensorVecQ x e.b + tensorVecQ y e.c ∈ pencil h z := hn
  have hs := hd.trans (prolong_le hr hli hm' hn' (frame_placed_li hli e))
  obtain ⟨f,hf,hg⟩ := (row_pair_one e hp).normal_basis hs
  exact ⟨⟨x,y,hli,hx',hy',e,f,hm',hn',
    (mem_sol.mp hf).1,(mem_sol.mp hg).1,(mem_sol.mp hf).2,(mem_sol.mp hg).2⟩⟩

theorem grid_with (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hd : 2 ≤ dim h 3)
    {A : V → Prop} (ha : Good A) :
    ∃ z, A z ∧ Module.finrank ℂ (pencil h z) = 2 ∧ Nonempty (Grid h z) := by
  obtain ⟨z,hz,hne,hr,he⟩ := bad_third_pencil hp hk hn hd ha
  exact ⟨z,hz,hr,grid_of_empty hp hd hne hr he⟩

def alt (G : V ≃ₗ[ℂ] V) (x y : V) : Pair :=
  tensorVecQ x (G y) - tensorVecQ y (G x)

def conePair (G : V ≃ₗ[ℂ] V) (e : Frame) : Pair :=
  tensorVecQ e.a (G e.c) - tensorVecQ e.b (G e.b)

def Twist (h : TwoQuditOp 3) (G : V ≃ₗ[ℂ] V) : Prop :=
  ∀ x y : V, alt G x y ∈ opKerQ h

lemma alt_neg (G : V ≃ₗ[ℂ] V) (x y : V) : alt G y x = -alt G x y := by
  simp [alt]

lemma alt_self (G : V ≃ₗ[ℂ] V) (x : V) : alt G x x = 0 := sub_self _

def altMap (G : V ≃ₗ[ℂ] V) (x : V) : V →ₗ[ℂ] Pair where
  toFun := alt G x
  map_add' _ _ := by
    simp only [alt,map_add,tensor_add_left,tensor_add_right]
    abel
  map_smul' _ _ := by simp [alt,map_smul,tensor_scale_left,tensor_scale_right,smul_sub]

lemma alt_on_frame {G : V ≃ₗ[ℂ] V} {e : Frame} {x : V}
    (ha : alt G x e.a ∈ opKerQ h) (hb : alt G x e.b ∈ opKerQ h)
    (hc : alt G x e.c ∈ opKerQ h) (v : V) : alt G x v ∈ opKerQ h := by
  obtain ⟨a,b,c,rfl⟩ := e.expansion v
  change altMap G x _ ∈ _
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ha)
    (Submodule.smul_mem _ _ hb)) (Submodule.smul_mem _ _ hc)

lemma alt_flip {G : V ≃ₗ[ℂ] V} {x y : V} (he : alt G x y ∈ opKerQ h) :
    alt G y x ∈ opKerQ h := by
  rw [alt_neg]
  exact Submodule.neg_mem _ he

theorem twist_of_frame {G : V ≃ₗ[ℂ] V} (e : Frame)
    (hab : alt G e.a e.b ∈ opKerQ h) (hbc : alt G e.b e.c ∈ opKerQ h)
    (hac : alt G e.a e.c ∈ opKerQ h) : Twist h G := by
  have hz (v : V) : alt G v v ∈ opKerQ h := by rw [alt_self]; exact Submodule.zero_mem _
  intro x y
  apply alt_on_frame (e := e)
  · exact alt_flip (alt_on_frame (e := e) (hz _) hab hac x)
  · exact alt_flip (alt_on_frame (e := e) (alt_flip hab) (hz _) hbc x)
  · exact alt_flip (alt_on_frame (e := e) (alt_flip hac) (alt_flip hbc) (hz _) x)

lemma tensor_neg_right (x y : V) : tensorVecQ x (-y) = -tensorVecQ x y := by
  ext p
  simp [tensorVecQ]

namespace Grid

def G (H : Grid h z) := H.e.change H.f.reflected

lemma G_a (H : Grid h z) : H.G H.e.a = H.f.c := Frame.change_a _ _
lemma G_b (H : Grid h z) : H.G H.e.b = -H.f.b := Frame.change_b _ _
lemma G_c (H : Grid h z) : H.G H.e.c = H.f.a := Frame.change_c _ _

lemma skew_ab (H : Grid h z) : alt H.G H.e.a H.e.b ∈ opKerQ h := by
  rw [alt,H.G_a,H.G_b,tensor_neg_right,sub_eq_add_neg,← neg_add]
  exact Submodule.neg_mem _ H.ab

lemma skew_bc (H : Grid h z) : alt H.G H.e.b H.e.c ∈ opKerQ h := by
  rw [alt,H.G_b,H.G_c,tensor_neg_right,sub_neg_eq_add]
  exact H.ba

lemma skew_ac (H : Grid h z) : alt H.G H.e.a H.e.c ∈ opKerQ h := by
  rw [alt,H.G_a,H.G_c]
  have hh := (opKerQ h).sub_mem H.aa H.bb
  rw [add_comm (tensorVecQ H.e.b H.f.b),add_sub_add_right_eq_sub] at hh
  exact hh

lemma twist (H : Grid h z) : Twist h H.G :=
  twist_of_frame H.e H.skew_ab H.skew_bc H.skew_ac

lemma cone (H : Grid h z) : conePair H.G H.e ∈ opKerQ h := by
  rw [conePair,H.G_c,H.G_b,tensor_neg_right,sub_neg_eq_add]
  exact H.aa

lemma left_mem (H : Grid h z) : tensorVecQ H.x H.e.a + tensorVecQ H.y H.e.b ∈ opKerQ h :=
  ((pencil_iff _ _ _).mp H.left).1

lemma right_mem (H : Grid h z) : tensorVecQ H.x H.e.b + tensorVecQ H.y H.e.c ∈ opKerQ h :=
  ((pencil_iff _ _ _).mp H.right).1

lemma independent (H : Grid h z) : LinearIndependent ℂ ![
    tensorVecQ H.x H.e.a + tensorVecQ H.y H.e.b,
    tensorVecQ H.x H.e.b + tensorVecQ H.y H.e.c] :=
  frame_placed_li H.xy H.e

end Grid

namespace Twist

variable {G F : V ≃ₗ[ℂ] V}

lemma swap (hg : Twist h G) {x y : V}
    (he : tensorVecQ x (G y) ∈ opKerQ h) : tensorVecQ y (G x) ∈ opKerQ h := by
  have hh := Submodule.sub_mem _ he (hg x y)
  rwa [alt,sub_sub_cancel] at hh

lemma swap' (hg : Twist h G) {x y : V}
    (he : tensorVecQ x y ∈ opKerQ h) : tensorVecQ (G.symm y) (G x) ∈ opKerQ h :=
  hg.swap (by rwa [G.apply_symm_apply])

lemma noSucc (hg : Twist h G) (hp : NoPred h) : NoSucc h := by
  intro v hv
  let S := (succ h v).map G.symm.toLinearMap
  have hle : S ≤ pred h (G v) := by
    rintro _ ⟨u,hu,rfl⟩
    exact hg.swap' ((mem_succ _ _ _).mp hu)
  have he := ((succ h v).equivMapOfInjective G.symm.toLinearMap G.symm.injective).finrank_eq
  exact he.le.trans ((Submodule.finrank_mono hle).trans (hp _ (G.map_ne_zero_iff.mpr hv)))

lemma subtract (hg : Twist h G) (hf : Twist h F) (c : ℂ) {x : V} (hx : F x = c • G x)
    (y : V) : tensorVecQ x (F y - c • G y) ∈ opKerQ h := by
  have he := (opKerQ h).sub_mem (hf x y) ((opKerQ h).smul_mem c (hg x y))
  rw [alt,alt,hx,tensor_scale_right,smul_sub,sub_sub_sub_cancel_right] at he
  rw [tensor_sub_right,tensor_scale_right]
  exact he

/-- The eigenvalue of the relative twist makes the difference singular.
One nonzero kernel vector forces the image into a line of successors.
The resulting two-dimensional kernel then forces the image to vanish. -/
theorem unique (hg : Twist h G) (hf : Twist h F) (hp : NoPred h) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, F x = c • G x := by
  let A := G.symm.toLinearMap.comp F.toLinearMap
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue A
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  have he : G.symm (F x) = c • x := Module.End.mem_eigenspace_iff.mp hx
  have he' := congrArg G he
  rw [G.apply_symm_apply,map_smul] at he'
  let L := F.toLinearMap - c • G.toLinearMap
  have hs : LinearMap.range L ≤ succ h x := by
    rintro _ ⟨y,rfl⟩
    exact hg.subtract hf c he' y
  have hr := (Submodule.finrank_mono hs).trans (hg.noSucc hp x hne)
  have h₀ := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fin_fun] at h₀
  have h₂ : 2 ≤ Module.finrank ℂ (LinearMap.ker L) := by omega
  refine ⟨c,?_,?_⟩
  · intro hz
    rw [hz,zero_smul] at he'
    exact hne (F.map_eq_zero_iff.mp he')
  · intro y
    apply sub_eq_zero.mp
    change L y = 0
    by_contra hn
    have hk : LinearMap.ker L ≤ pred h (L y) := by
      intro v hv
      have he : F v = c • G v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      exact hg.subtract hf c he y
    exact (by decide : ¬ 2 ≤ 1) (h₂.trans ((Submodule.finrank_mono hk).trans (hp _ hn)))

lemma same_cone (hg : Twist h G) (hp : NoPred h) (H : Grid h z) :
    conePair G H.e ∈ opKerQ h := by
  obtain ⟨c,hc,he⟩ := hg.unique H.twist hp
  have hh := H.cone
  rw [conePair,he,he,tensor_scale_right,tensor_scale_right,← smul_sub] at hh
  exact ((opKerQ h).smul_mem_iff hc).mp hh

end Twist

/-- The standard basis for explicit tensor transformations. -/
def unitV (i : Fin 3) : V := Pi.single i 1

lemma unit_exp (v : V) : ∑ i : Fin 3, v i • unitV i = v := by
  ext j
  simp [unitV,Finset.sum_apply,Pi.single_apply]

/-- Coefficients representing a linear form under the bilinear pairing. -/
def represent (f : V →ₗ[ℂ] ℂ) : V := fun i => f (unitV i)

lemma ev_represent (f : V →ₗ[ℂ] ℂ) (v : V) : ev (represent f) v = f v := by
  calc
    _ = ∑ i : Fin 3, f (v i • unitV i) := by
      rw [ev_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
    _ = _ := by rw [← map_sum,unit_exp]

namespace Frame

/-- The dual coordinate in the three-entry frame. -/
def dual (e : Frame) (i : Fin 3) : V := represent (e.basis.coord i)

lemma dual_vector (e : Frame) (i j : Fin 3) :
    ev (e.dual i) (e.vector j) = if j = i then 1 else 0 := by
  rw [dual,ev_represent,← e.basis_eq]
  simp [eq_comm,Finsupp.single_apply]

lemma dual_a (e : Frame) (i : Fin 3) :
    ev (e.dual i) e.a = if (0 : Fin 3) = i then 1 else 0 := e.dual_vector i 0

lemma dual_b (e : Frame) (i : Fin 3) :
    ev (e.dual i) e.b = if (1 : Fin 3) = i then 1 else 0 := e.dual_vector i 1

lemma dual_c (e : Frame) (i : Fin 3) :
    ev (e.dual i) e.c = if (2 : Fin 3) = i then 1 else 0 := e.dual_vector i 2

lemma values (e : Frame) (a b c : ℂ) :
    ∃ z : V, ev z e.a = a ∧ ev z e.b = b ∧ ev z e.c = c := by
  let f := e.basis.constr ℂ (![a,b,c] : Fin 3 → ℂ)
  have he (i : Fin 3) : ev (represent f) (e.vector i) = (![a,b,c] : Fin 3 → ℂ) i := by
    rw [ev_represent,← e.basis_eq]
    simp [f]
  exact ⟨represent f,he 0,he 1,he 2⟩

end Frame
end
end QBranch
end PU2
