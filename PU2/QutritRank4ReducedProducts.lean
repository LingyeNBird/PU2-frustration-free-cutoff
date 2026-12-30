module

public import PU2.QutritRank4GenericCuts

@[expose] public section


/-!
# Products in the projected kernel

Reduce first factors modulo a by projecting onto the successor plane.
The three-dimensional image contains very few products whose second
factor lies on that plane. Indeed a lift of such a product must have
nonzero contraction against the plane equation. Two lifts with the
same reduced first direction would allow those contractions to cancel.
-/

namespace PU2
namespace QBranch
open QPoly QBoundary
open scoped BigOperators Matrix

noncomputable section

lemma rank_map_ker {E F : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (S : Submodule ℂ E) (T : E →ₗ[ℂ] F) :
    Module.finrank ℂ (S.map T) + Module.finrank ℂ ↥(S ⊓ LinearMap.ker T) =
      Module.finrank ℂ S := by
  let f := T.comp S.subtype
  have h₁ : LinearMap.range f = S.map T := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.2,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  have h₂ : (LinearMap.ker f).map S.subtype = S ⊓ LinearMap.ker T := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2,hu⟩
    · rintro ⟨hu,hx⟩
      exact ⟨⟨x,hu⟩,hx,rfl⟩
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have he := (Submodule.equivMapOfInjective S.subtype Subtype.val_injective
    (LinearMap.ker f)).finrank_eq
  rwa [h₁,he,h₂] at hf

lemma tensor_sub_left (u v w : V) :
    tensorVecQ (u - v) w = tensorVecQ u w - tensorVecQ v w := by
  ext p
  simp [tensorVecQ,sub_mul]

lemma tensor_sub_right (u v w : V) :
    tensorVecQ u (v - w) = tensorVecQ u v - tensorVecQ u w := by
  ext p
  simp [tensorVecQ,mul_sub]

namespace Fork
variable {h : TwoQuditOp 3}

def C (P : Fork h) := (opKerQ h).map P.reduced

lemma C_rank (P : Fork h) : Module.finrank ℂ P.C = 3 := by
  have he : opKerQ h ⊓ LinearMap.ker P.reduced = P.block := by
    apply le_antisymm
    · exact fun M hm => (P.reduced_zero hm.1).mp (LinearMap.mem_ker.mp hm.2)
    · exact fun M hm => ⟨P.block_le hm,LinearMap.mem_ker.mpr
        ((P.reduced_zero (P.block_le hm)).mpr hm)⟩
  have hr := rank_map_ker (opKerQ h) P.reduced
  rw [P.hk,he,P.block_rank] at hr
  exact (show ∀ m : ℕ, m+2 = 5 → m = 3 by omega) _ hr

lemma remove_x_ne (P : Fork h) : P.remove P.x ≠ 0 := by
  rw [Ne,P.remove_iff]
  exact fun he => ne_ray_of_li P.ax_li (ray_of_mem P.nx he).symm

lemma remove_Y (P : Fork h) {u : V} (hu : u ∈ P.Y.space) : P.remove u = u := by
  change u - (ev P.ell u / ev P.ell P.a) • P.a = u
  rw [(P.ell_zero _).mpr hu, zero_div, zero_smul,sub_zero]

lemma remove_remove (P : Fork h) (u : V) : P.remove (P.remove u) = P.remove u :=
  P.remove_Y (P.remove_mem u)

lemma reduced_reduced (P : Fork h) (M : Pair) : P.reduced (P.reduced M) = P.reduced M := by
  funext p
  exact congrFun (P.remove_remove (fun i => M (i,p.2))) p.1

lemma C_on_Y (P : Fork h) :
    Module.finrank ℂ ↥(P.C ⊓ LinearMap.ker (lastEval P.ell)) ≤ 2 := by
  have hn : P.C.map (lastEval P.ell) ≠ ⊥ := by
    intro he
    have hm : P.remove P.x ∈ P.C.map (lastEval P.ell) :=
      last_eval_image (v := P.a) ⟨_,P.xa,P.reduced_tensor _ _⟩ P.ell_a
    rw [he,Submodule.mem_bot] at hm
    exact P.remove_x_ne hm
  have hp := Submodule.one_le_finrank_iff.mpr hn
  have hh := Path.projection_rank P.C (lastEval P.ell)
  rw [P.C_rank] at hh
  exact (show ∀ a b : ℕ, 1 ≤ a → a + b = 3 → b ≤ 2 by omega) _ _ hp hh

lemma reduced_lies_Y (P : Fork h) {c y : V} {M : Pair}
    (he : P.reduced M = tensorVecQ c y) (hy : y ≠ 0) : c ∈ P.Y.space := by
  have hh := P.reduced_reduced M
  rw [he,P.reduced_tensor] at hh
  have he' : P.remove c = c := makeLeft_inj hy hh
  exact he' ▸ P.remove_mem c

/-- A two-site tensor with zero reduction and vanishing last contraction
already lies in the known block, without assuming it is permitted. -/
lemma in_block_of_zero (P : Fork h) {N : Pair}
    (hr : P.reduced N = 0) (hz : lastEval P.ell N = 0) : N ∈ P.block := by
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
  exact (P.block_mem _).mpr ⟨u,(P.ell_zero _).mp
    ((smul_eq_zero.mp hz).resolve_right P.na),hd⟩

lemma nonzero_lift (P : Fork h) {c y : V} {M : Pair}
    (hm : M ∈ opKerQ h) (he : P.reduced M = tensorVecQ c y)
    (hc : c ≠ 0) (hy : y ≠ 0) (hy' : y ∈ P.Y.space) : lastEval P.ell M ≠ 0 := by
  intro hz
  have hm' := P.reduced_lies_Y he hy
  have hb : M - tensorVecQ c y ∈ P.block := by
    apply P.in_block_of_zero
    · rw [map_sub,he,P.reduced_tensor,P.remove_Y hm',sub_self]
    · rw [map_sub,hz,lastEval_tensor,(P.ell_zero _).mpr hy',zero_smul,sub_self]
  have hk := (opKerQ h).sub_mem hm (P.block_le hb)
  rw [sub_sub_cancel] at hk
  exact P.a_out (ray_transfer (ray_pred P.hp hc hy P.na hk (P.edge_Y.mp hy')) hm')

lemma lift_line (P : Fork h) {c y : V} {M : Pair}
    (he : P.reduced M = tensorVecQ c y) (hy : y ∈ P.Y.space) :
    lastEval P.ell M ∈ ray P.a := by
  rw [← P.remove_iff,← P.reduced_eval,he,lastEval_tensor,
    (P.ell_zero _).mpr hy,zero_smul]

lemma projected_independent (P : Fork h) {c d y w : V} {M N : Pair}
    (hm : M ∈ opKerQ h) (he : P.reduced M = tensorVecQ c y)
    (hn : N ∈ opKerQ h) (hf : P.reduced N = tensorVecQ d w)
    (hc : c ≠ 0) (hd : d ≠ 0) (hy : y ∈ P.Y.space) (hw : w ∈ P.Y.space)
    (hli : LinearIndependent ℂ ![y,w]) : LinearIndependent ℂ ![c,d] := by
  apply li_of_ne_ray hc hd
  intro hcd
  have hne := P.nonzero_lift hn hf hd (pairLI_right_ne hli) hw
  have hr := ray_of_mem hne (P.lift_line hf hw)
  have hs : lastEval P.ell M ∈ ray (lastEval P.ell N) := by rw [hr]; exact P.lift_line he hy
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hs
  obtain ⟨t,rfl⟩ := scalar_of_ray hcd
  have hl : P.reduced (M - k • N) = tensorVecQ c (y - (k*t) • w) := by
    rw [map_sub,map_smul,he,hf,tensor_scale_left,smul_smul,tensor_sub_right,tensor_scale_right]
  have hny : y - (k*t) • w ≠ 0 :=
    fun h0 => pairLI_smul (pairLI_flip hli) (sub_eq_zero.mp h0).symm
  apply P.nonzero_lift ((opKerQ h).sub_mem hm ((opKerQ h).smul_mem k hn)) hl hc hny
    (P.Y.space.sub_mem hy (P.Y.space.smul_mem _ hw))
  rw [map_sub,map_smul,hk,sub_self]

def Exceptional (P : Fork h) (y : V) : Prop :=
  y ∈ P.Y.space ∧ ∃ c : V, c ≠ 0 ∧ tensorVecQ c y ∈ P.C

lemma few_exceptional (P : Fork h) : Few P.Exceptional := by
  by_contra hn
  obtain ⟨y,w,v,_,⟨hy,c,hc,⟨M,hm,he⟩⟩,_,⟨hw,d,hd,⟨N,hn,hf⟩⟩,hv,
    ⟨hv',e,hne,⟨L,hl,hg⟩⟩,hyw,hyv,hwv⟩ := Few.exists_three hn
  have hce := P.projected_independent hm he hl hg hc hne hy hv' hyv
  have hde := P.projected_independent hn hf hl hg hd hne hw hv' hwv
  let S := P.C ⊓ LinearMap.ker (lastEval P.ell)
  have h₁ : tensorVecQ c y ∈ S := ⟨⟨M,hm,he⟩,last_eval_zero ((P.ell_zero _).mpr hy)⟩
  have h₂ : tensorVecQ d w ∈ S := ⟨⟨N,hn,hf⟩,last_eval_zero ((P.ell_zero _).mpr hw)⟩
  have h₃ : tensorVecQ e v ∈ S := ⟨⟨L,hl,hg⟩,last_eval_zero ((P.ell_zero _).mpr hv')⟩
  have ht := rank_of_triple (triple_products hce hde hyw hv) h₁ h₂ h₃
  exact (by decide : ¬ 3 ≤ 2) (ht.trans P.C_on_Y)

/-- An independent direction in the last pencil exists even before
eliminating the exceptional products. -/
lemma choose_matrix (P : Fork h) {z : V}
    (hs : Function.Surjective (onLast (opKerQ h) z))
    (hy : ∃ y ∈ P.Y.space, ev z y ≠ 0) :
    ∃ M ∈ opKerQ h, lastEval z M = 0 ∧ P.reduced M ≠ 0 := by
  by_contra! hbad
  have hle : opKerQ h ⊓ LinearMap.ker (lastEval z) ≤ P.block := by
    intro M hm
    exact (P.reduced_zero hm.1).mp (hbad M hm.1 (LinearMap.mem_ker.mp hm.2))
  have he := Submodule.eq_of_le_of_finrank_eq hle ((onLast_dim P.hk hs).trans P.block_rank.symm)
  obtain ⟨y,hy,hn⟩ := hy
  have hm : tensorVecQ P.a y ∈ P.block := (P.block_mem _).mpr ⟨y,hy,rfl⟩
  rw [← he] at hm
  have hh := LinearMap.mem_ker.mp hm.2
  rw [lastEval_tensor] at hh
  exact smul_ne_zero hn P.na hh

def GoodLast (P : Fork h) (z : V) : Prop :=
  Function.Surjective (onLast (opKerQ h) z) ∧ ∃ y ∈ P.Y.space, ev z y ≠ 0

lemma goodLast_stable (P : Fork h) : Good P.GoodLast := good_branch_last P

lemma goodLast_scale (P : Fork h) {z : V} (hg : P.GoodLast z)
    {c : ℂ} (hc : c ≠ 0) : P.GoodLast (c • z) := by
  obtain ⟨hs,y,hy,hn⟩ := hg
  constructor
  · intro v
    obtain ⟨M,hm⟩ := hs (c⁻¹ • v)
    refine ⟨M,?_⟩
    have he : onLast (opKerQ h) (c • z) M = c • onLast (opKerQ h) z M := by
      ext i
      simp [onLast_apply,lastEval,Finset.mul_sum,mul_assoc]
    rw [he,hm,smul_inv_smul₀ hc]
  · refine ⟨y,hy,?_⟩
    change (c • z) ⬝ᵥ y ≠ 0
    rw [smul_dotProduct]
    exact smul_ne_zero hc hn

lemma goodLast_ne (P : Fork h) {z : V} (hg : P.GoodLast z) : z ≠ 0 := by
  obtain ⟨y,_,hy⟩ := hg.2
  intro he
  simp [he, ev_apply] at hy

/-- In the remaining case a projected matrix of the pencil cannot
be a product. -/
lemma product_test (P : Fork h) {z : V}
    (ha : Avoid (fun y => P.TwoSteps y ∨ P.Exceptional y) z)
    {M : Pair} (hm : M ∈ opKerQ h) (hz : lastEval z M = 0)
    (hn : P.reduced M ≠ 0) (hp : HasPred h (lastEval P.ell M)) :
    ¬ ∃ c y : V, P.reduced M = tensorVecQ c y := by
  rintro ⟨c,y,he⟩
  have hc : c ≠ 0 := by intro h0; apply hn; rw [he,h0]; ext p; simp [tensorVecQ]
  have hy : y ≠ 0 := by intro h0; apply hn; rw [he,h0]; ext p; simp [tensorVecQ]
  have hu := P.reduced_eval M z
  rw [he,lastEval_tensor,hz,map_zero] at hu
  apply ha _ hy _ ((smul_eq_zero.mp hu).resolve_right hc)
  by_cases h₁ : ev P.ell y = 0
  · exact Or.inr ⟨(P.ell_zero _).mp h₁,c,hc,⟨M,hm,he⟩⟩
  · exact Or.inl (P.two_steps_of_reduced_tensor hm he h₁ hc hp)

lemma good_matrix (P : Fork h) :
    ∃ (z : V) (M : Pair), P.GoodLast z ∧ M ∈ opKerQ h ∧ lastEval z M = 0 ∧
      P.reduced M ≠ 0 ∧ (HasPred h (lastEval P.ell M) →
        ¬ ∃ c y : V, P.reduced M = tensorVecQ c y) := by
  obtain ⟨z,ha,hg⟩ := (good_avoid (P.few_two_steps.union P.few_exceptional)).meet
    P.goodLast_stable
  obtain ⟨M,hm,hz,hn⟩ := P.choose_matrix hg.1 hg.2
  exact ⟨z,M,hg,hm,hz,hn,P.product_test ha hm hz hn⟩

end Fork

def rowAt (i : Fin 3) : Pair →ₗ[ℂ] V where
  toFun M j := M (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def colAt (j : Fin 3) : Pair →ₗ[ℂ] V where
  toFun M i := M (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma row_eval (N : Pair) (i : Fin 3) (z : V) : ev z (rowAt i N) = lastEval z N i := rfl
lemma col_eval (N : Pair) (i : Fin 3) (z : V) : ev z (colAt i N) = firstEval z N i := rfl

lemma two_rows {N : Pair} (hne : N ≠ 0) (hn : ¬ ∃ c y : V, N = tensorVecQ c y) :
    ∃ i j : Fin 3, LinearIndependent ℂ ![rowAt i N,rowAt j N] := by
  obtain ⟨i,hi⟩ : ∃ i, rowAt i N ≠ 0 := by
    by_contra! he
    exact hne (funext fun p => congrFun (he p.1) p.2)
  by_contra! hbad
  have hs (j : Fin 3) : ∃ c : ℂ, c • rowAt i N = rowAt j N := by
    by_cases hj : rowAt j N = 0
    · exact ⟨0,by rw [zero_smul,hj]⟩
    have hr : ray (rowAt i N) = ray (rowAt j N) :=
      Classical.byContradiction (fun h => hbad i j (li_of_ne_ray hi hj h))
    exact scalar_of_ray hr
  choose c hc using hs
  exact hn ⟨c,rowAt i N,funext fun p => (congrFun (hc p.1) p.2).symm⟩

lemma two_cols {N : Pair} (hne : N ≠ 0) (hn : ¬ ∃ c y : V, N = tensorVecQ c y) :
    ∃ i j : Fin 3, LinearIndependent ℂ ![colAt i N,colAt j N] := by
  obtain ⟨i,hi⟩ : ∃ i, colAt i N ≠ 0 := by
    by_contra! he
    exact hne (funext fun p => congrFun (he p.2) p.1)
  by_contra! hbad
  have hs (j : Fin 3) : ∃ c : ℂ, c • colAt i N = colAt j N := by
    by_cases hj : colAt j N = 0
    · exact ⟨0,by rw [zero_smul,hj]⟩
    have hr : ray (colAt i N) = ray (colAt j N) :=
      Classical.byContradiction (fun h => hbad i j (li_of_ne_ray hi hj h))
    exact scalar_of_ray hr
  choose c hc using hs
  refine hn ⟨colAt i N,c,?_⟩
  funext p
  change N p = colAt i N p.1 * c p.2
  rw [mul_comm]
  exact (congrFun (hc p.2) p.1).symm

end
end QBranch
end PU2
