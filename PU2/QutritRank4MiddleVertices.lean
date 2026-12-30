module

public import PU2.QutritRank4FiniteDirections

@[expose] public section


/-!
# Finitely many intermediate vertices at a branching source

Suppose x → a → Y and no target has two independent predecessors.
Project the kernel off the first plane X spanned by a and x. The image
has dimension at most two, since the kernel contains the three known
products. In rank two the only sources on X are a and x. In smaller
rank there are only finitely many sources off X. Each case leaves
only finitely many possible directions for the middle vertex of a
two-edge path. This argument requires no description of the entire
product locus.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix
open Matrix QBoundary

noncomputable section
variable {h : TwoQuditOp 3}

lemma first_eval_image {u v z : V} {K : Submodule ℂ Pair}
    (he : tensorVecQ u v ∈ K) (hu : ev z u ≠ 0) :
    v ∈ K.map (firstEval z) := by
  apply (Submodule.smul_mem_iff _ hu).mp
  exact ⟨_,he,firstEval_tensor _ _ _⟩

lemma last_eval_image {u v z : V} {K : Submodule ℂ Pair}
    (he : tensorVecQ u v ∈ K) (hv : ev z v ≠ 0) :
    u ∈ K.map (lastEval z) := by
  apply (Submodule.smul_mem_iff _ hv).mp
  exact ⟨_,he,lastEval_tensor _ _ _⟩

lemma first_eval_zero {u v z : V} (hu : ev z u = 0) :
    tensorVecQ u v ∈ LinearMap.ker (firstEval z) := by
  rw [LinearMap.mem_ker, firstEval_tensor, hu, zero_smul]

lemma last_eval_zero {u v z : V} (hv : ev z v = 0) :
    tensorVecQ u v ∈ LinearMap.ker (lastEval z) := by
  rw [LinearMap.mem_ker, lastEval_tensor, hv, zero_smul]

lemma first_rank_bound {T : Submodule ℂ Pair} {u : V} {Y : Plane}
    (hu : u ≠ 0) (hT : ∀ y ∈ Y.space, tensorVecQ u y ∈ T) :
    2 ≤ Module.finrank ℂ T := by
  have hle : Y.space.map (makeRight u) ≤ T := by
    rintro _ ⟨y,hy,rfl⟩
    exact hT y hy
  have hh := (Y.space.equivMapOfInjective _ (makeRight_inj hu)).finrank_eq
  exact Y.rank.ge.trans (hh.le.trans (Submodule.finrank_mono hle))

lemma fork_rank_bound {T : Submodule ℂ Pair} {a x v : V} {Y : Plane}
    (ha : LinearIndependent ℂ ![a,x]) (hv : v ≠ 0)
    (hT : ∀ y ∈ Y.space, tensorVecQ a y ∈ T)
    (hx : tensorVecQ x v ∈ T) : 3 ≤ Module.finrank ℂ T := by
  obtain ⟨_,_,_,hy,_,hz,hli⟩ := Few.exists_two Y.not_few
  exact rank_of_triple (triple_products ha ha hli hv) (hT _ hy) (hT _ hz) hx

namespace Fork

def X (P : Fork h) : Plane := Plane.through P.ax_li

lemma x_X (P : Fork h) : P.x ∈ P.X.space := Plane.through_right P.ax_li
lemma a_X (P : Fork h) : P.a ∈ P.X.space := Plane.through_left P.ax_li

lemma X_rank (P : Fork h) {z : V} (hz : P.X.space = LinearMap.ker (ev z)) :
    3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ LinearMap.ker (firstEval z)) := by
  have ha := LinearMap.mem_ker.mp (hz ▸ P.a_X)
  have hx := LinearMap.mem_ker.mp (hz ▸ P.x_X)
  exact fork_rank_bound (Y := P.Y) P.ax_li P.na
    (fun _ hy => ⟨P.edge_Y.mp hy,first_eval_zero ha⟩) ⟨P.xa,first_eval_zero hx⟩

lemma image_X (P : Fork h) {z : V} (hz : P.X.space = LinearMap.ker (ev z))
    (hr : 2 ≤ Module.finrank ℂ ((opKerQ h).map (firstEval z))) :
    Module.finrank ℂ ((opKerQ h).map (firstEval z)) = 2 ∧
      Module.finrank ℂ ↥(opKerQ h ⊓ LinearMap.ker (firstEval z)) = 3 := by
  have hk := Path.projection_rank (opKerQ h) (firstEval z)
  rw [P.hk] at hk
  have hl := P.X_rank hz
  exact (show ∀ a b : ℕ, a + b = 5 → 3 ≤ b → 2 ≤ a → a = 2 ∧ b = 3 by omega) _ _ hk hl hr

lemma internal_X_line (P : Fork h) {z : V} (hz : P.X.space = LinearMap.ker (ev z))
    (hr : 2 ≤ Module.finrank ℂ ((opKerQ h).map (firstEval z))) :
    (opKerQ h ⊓ LinearMap.ker (firstEval z)).map (lastEval P.ell) = ray P.x := by
  let S := opKerQ h ⊓ LinearMap.ker (firstEval z)
  have ha := LinearMap.mem_ker.mp (hz ▸ P.a_X)
  have hx := LinearMap.mem_ker.mp (hz ▸ P.x_X)
  have h₁ : 2 ≤ Module.finrank ℂ ↥(S ⊓ LinearMap.ker (lastEval P.ell)) :=
    first_rank_bound (Y := P.Y) P.na (fun y hy =>
      ⟨⟨P.edge_Y.mp hy,first_eval_zero ha⟩,last_eval_zero ((P.ell_zero y).mpr hy)⟩)
  have h₂ := Path.projection_rank S (lastEval P.ell)
  have h₃ : Module.finrank ℂ S = 3 := (P.image_X hz hr).2
  have hl : Module.finrank ℂ (S.map (lastEval P.ell)) ≤ 1 := (show ∀ a b c : ℕ, 2 ≤ b → a+b = c → c = 3 → a ≤ 1 by omega) _ _ _ h₁ h₂ h₃
  apply eq_line_of_rank_le_one hl P.nx
  exact last_eval_image (K := S) ⟨P.xa,first_eval_zero hx⟩ P.ell_a

lemma only_two_X (P : Fork h) {z : V} (hz : P.X.space = LinearMap.ker (ev z))
    (hr : 2 ≤ Module.finrank ℂ ((opKerQ h).map (firstEval z))) {u : V}
    (hu : u ≠ 0) (hm : u ∈ P.X.space) (hs : HasSucc h u) :
    ray u = ray P.a ∨ ray u = ray P.x := by
  by_cases he : ray u = ray P.a
  · exact Or.inl he
  obtain ⟨v,hv,hed⟩ := hs
  have ho := P.edge_out hu hv hed he
  right
  apply ray_of_mem hu
  rw [← P.internal_X_line hz hr]
  exact last_eval_image (v := v)
    ⟨hed,first_eval_zero (LinearMap.mem_ker.mp (hz ▸ hm))⟩ (mt (P.ell_zero v).mp ho)

lemma every_target (P : Fork h) {z : V} (hz : P.X.space = LinearMap.ker (ev z))
    (hr : 2 ≤ Module.finrank ℂ ((opKerQ h).map (firstEval z))) {v : V}
    (hv : v ≠ 0) (hp : HasPred h v) (hy : v ∉ P.Y.space) (ha : ray v ≠ ray P.a) :
    v ∈ (opKerQ h).map (firstEval z) := by
  obtain ⟨u,hu,he⟩ := hp
  by_cases hm : u ∈ P.X.space
  · rcases P.only_two_X hz hr hu hm ⟨v,hv,he⟩ with h₁|h₂
    · exact (P.distinct_source he hy h₁).elim
    · have hn : ray P.x ≠ ray P.a := Ne.symm (ne_ray_of_li P.ax_li)
      exact (ha (P.succ_ray P.nx hn hv P.na (ray_edge he h₂ rfl) P.xa)).elim
  · rw [hz,LinearMap.mem_ker] at hm
    exact first_eval_image he hm

theorem few_middle (P : Fork h) : Few fun v => HasPred h v ∧ HasSucc h v := by
  obtain ⟨z,_,hz⟩ := P.X.equation
  by_cases hr : 2 ≤ Module.finrank ℂ ((opKerQ h).map (firstEval z))
  · let J : Plane := ⟨_,(P.image_X hz hr).1⟩
    apply (P.few_on_Y.union ((Few.point P.a).union ((Few.point P.x).union
      (few_in_plane P.hp P.hn J)))).mono
    rintro u hu ⟨hp,⟨v,hv,he⟩⟩
    by_cases hy : u ∈ P.Y.space
    · exact Or.inl ⟨hy,v,hv,he⟩
    right
    by_cases ha : ray u = ray P.a
    · exact Or.inl ha
    right
    by_cases hx : ray u = ray P.x
    · exact Or.inl hx
    right
    have hm : u ∉ P.X.space := fun he' =>
      (P.only_two_X hz hr hu he' ⟨v,hv,he⟩).elim ha hx
    rw [hz,LinearMap.mem_ker] at hm
    exact ⟨P.every_target hz hr hu hp hy ha,v,hv,first_eval_image he hm,he⟩
  · exact P.few_middle_of_rank P.X z hz (by omega)

/-- Targets off Y that are endpoints of two consecutive edges. -/
def TwoSteps (P : Fork h) (v : V) : Prop :=
  v ∉ P.Y.space ∧ ∃ u, u ≠ 0 ∧ HasPred h u ∧ tensorVecQ u v ∈ opKerQ h

theorem few_two_steps (P : Fork h) : Few P.TwoSteps := by
  have hf : Few fun u => (HasPred h u ∧ HasSucc h u) ∧ ray u ≠ ray P.a :=
    P.few_middle.mono (fun _ _ he => he.1)
  apply (hf.from_sources (h := h) (fun _ hu he => P.only hu he.2)).mono
  rintro v hv ⟨hy,u,hu,hp,he⟩
  exact ⟨u,hu,⟨⟨hp,v,hv,he⟩,P.distinct_source he hy⟩,he⟩

/-- The known aY block in the kernel. -/
def block (P : Fork h) := P.Y.space.map (makeRight P.a)

lemma block_rank (P : Fork h) : Module.finrank ℂ P.block = 2 :=
  (P.Y.space.equivMapOfInjective _ (makeRight_inj P.na)).finrank_eq.symm.trans P.Y.rank

lemma block_mem (P : Fork h) (M : Pair) :
    M ∈ P.block ↔ ∃ y ∈ P.Y.space, tensorVecQ P.a y = M := Iff.rfl

lemma block_le (P : Fork h) : P.block ≤ opKerQ h := by
  rintro _ ⟨y,hy,rfl⟩
  exact P.edge_Y.mp hy

lemma block_zero (P : Fork h) {M : Pair} (hm : M ∈ P.block) : lastEval P.ell M = 0 := by
  obtain ⟨y,hy,rfl⟩ := (P.block_mem M).mp hm
  rw [lastEval_tensor,(P.ell_zero y).mpr hy,zero_smul]

lemma block_test (P : Fork h) {M : Pair} (hm : M ∈ opKerQ h)
    (he : ∀ i : Fin 3, (fun j => M (j,i)) ∈ ray P.a) :
    M ∈ P.block := by
  have hh (i : Fin 3) : ∃ c : ℂ, c • P.a = fun j => M (j,i) :=
    Submodule.mem_span_singleton.mp (he i)
  choose y hy using hh
  have ht : tensorVecQ P.a y = M := by
    funext p
    change P.a p.1 * y p.2 = _
    rw [mul_comm]
    exact congrFun (hy p.2) p.1
  exact (P.block_mem _).mpr ⟨y,P.edge_Y.mpr (ht.symm ▸ hm),ht⟩

/-- Remove the a-component from every column using an explicit retraction. -/
def remove (P : Fork h) : V →ₗ[ℂ] V where
  toFun v := v - (ev P.ell v / ev P.ell P.a) • P.a
  map_add' _ _ := by rw [map_add,add_div,add_smul]; abel
  map_smul' t v := by
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul]
    rw [mul_div_assoc]

lemma remove_a (P : Fork h) : P.remove P.a = 0 := by
  change P.a - (ev P.ell P.a / ev P.ell P.a) • P.a = 0
  rw [div_self P.ell_a,one_smul,sub_self]

lemma remove_iff (P : Fork h) (v : V) : P.remove v = 0 ↔ v ∈ ray P.a := by
  constructor
  · intro he
    exact Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp he).symm⟩
  · intro hm
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
    rw [map_smul,P.remove_a,smul_zero]

lemma remove_mem (P : Fork h) (v : V) : P.remove v ∈ P.Y.space := by
  apply (P.ell_zero _).mp
  change ev P.ell (v - (ev P.ell v / ev P.ell P.a) • P.a) = 0
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ P.ell_a,sub_self]

def reduced (P : Fork h) : Pair →ₗ[ℂ] Pair where
  toFun M p := P.remove (fun j => M (j,p.2)) p.1
  map_add' x y := by
    funext p
    exact congrFun (map_add P.remove (fun j => x (j,p.2)) (fun j => y (j,p.2))) _
  map_smul' a x := by
    funext p
    exact congrFun (map_smul P.remove a (fun j => x (j,p.2))) _

lemma reduced_tensor (P : Fork h) (x y : V) :
    P.reduced (tensorVecQ x y) = tensorVecQ (P.remove x) y := by
  funext p
  have he : (fun j => tensorVecQ x y (j,p.2)) = y p.2 • x := by
    ext i
    exact mul_comm _ _
  change P.remove (fun j => tensorVecQ x y (j,p.2)) p.1 = P.remove x p.1 * y p.2
  rw [he,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma reduced_zero (P : Fork h) {M : Pair} (hm : M ∈ opKerQ h) :
    P.reduced M = 0 ↔ M ∈ P.block := by
  constructor
  · intro he
    apply P.block_test hm
    intro i
    apply (P.remove_iff _).mp
    exact funext (fun j => congrFun he (j,i))
  · intro hb
    obtain ⟨y,_,rfl⟩ := (P.block_mem M).mp hb
    rw [P.reduced_tensor,P.remove_a]
    ext p
    simp [tensorVecQ]

lemma reduced_eval (P : Fork h) (M : Pair) (z : V) :
    lastEval z (P.reduced M) = P.remove (lastEval z M) := by
  have hs (N : Pair) :
      lastEval z N = ∑ i : Fin 3, z i • (fun j => N (j,i)) := by
    ext i
    simp [lastEval,Finset.sum_apply]
  rw [hs,hs M,map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul P.remove (z i) (fun j => M (j,i))).symm

lemma reduced_lift (P : Fork h) {M : Pair} (hm : M ∈ opKerQ h) {c y : V}
    (he : P.reduced M = tensorVecQ c y) :
    tensorVecQ (lastEval P.ell M) y ∈ opKerQ h := by
  let d := lastEval P.ell M
  have hc : P.remove d = ev P.ell y • c := by
    rw [show P.remove d = lastEval P.ell (P.reduced M) from (P.reduced_eval M P.ell).symm,
      he,lastEval_tensor]
  let N := ev P.ell y • M - tensorVecQ d y
  have hr : P.reduced N = 0 := by
    simp only [N,map_sub,map_smul,he,P.reduced_tensor,hc,tensor_scale_left,sub_self]
  have hz : lastEval P.ell N = 0 := by
    simp only [N,map_sub,map_smul,lastEval_tensor,d,sub_self]
  have hh (i : Fin 3) : ∃ k : ℂ, k • P.a = fun j => N (j,i) := by
    apply Submodule.mem_span_singleton.mp
    apply (P.remove_iff _).mp
    exact funext fun j => congrFun hr (j,i)
  choose u hu using hh
  have hd : tensorVecQ P.a u = N := by
    funext p
    change P.a p.1 * u p.2 = _
    rw [mul_comm]
    exact congrFun (hu p.2) p.1
  rw [← hd,lastEval_tensor] at hz
  have hmem := P.edge_Y.mp ((P.ell_zero u).mp ((smul_eq_zero.mp hz).resolve_right P.na))
  rw [hd] at hmem
  have hk := (opKerQ h).sub_mem ((opKerQ h).smul_mem (ev P.ell y) hm) hmem
  simpa only [N,d,sub_sub_cancel] using hk


lemma eval_nonzero_of_reduced_tensor (P : Fork h) {M : Pair}
    {c y : V} (he : P.reduced M = tensorVecQ c y) (hy : ev P.ell y ≠ 0) (hc : c ≠ 0) :
    lastEval P.ell M ≠ 0 := by
  intro hz
  have hh := P.reduced_eval M P.ell
  rw [he,lastEval_tensor,hz,map_zero] at hh
  exact (smul_ne_zero hy hc) hh

lemma two_steps_of_reduced_tensor (P : Fork h) {M : Pair} (hm : M ∈ opKerQ h)
    {c y : V} (he : P.reduced M = tensorVecQ c y) (hy : ev P.ell y ≠ 0) (hc : c ≠ 0)
    (hp : HasPred h (lastEval P.ell M)) : P.TwoSteps y := by
  exact ⟨mt (P.ell_zero y).mpr hy,_,P.eval_nonzero_of_reduced_tensor he hy hc,
    hp,P.reduced_lift hm he⟩

end Fork
end
end QBranch
end PU2
