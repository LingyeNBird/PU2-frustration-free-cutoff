module

public import PU2.QutritRank4PlaneTools

@[expose] public section


/-!
# Two-plane configurations along seven successive edges

If three of the products lie in one binary rectangle, a path of seven
edges is impossible. The complement lies in a second binary rectangle
by projecting both ways. Only a count of six junctions is then needed.
-/

namespace PU2
namespace QBranch

open scoped BigOperators Matrix
open QBoundary
noncomputable section

variable {h : TwoQuditOp 3}

namespace Path

def src (p : Path h 8) (i : Fin 7) := p.v i.castSucc
def dst (p : Path h 8) (i : Fin 7) := p.v i.succ
lemma adj (p : Path h 8) (i : Fin 7) : tensorVecQ (p.src i) (p.dst i) ∈ opKerQ h :=
  p.edge i.castSucc (by simp; omega)

lemma src_li (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L) {i j : Fin 7} (hne : i ≠ j) :
    LinearIndependent ℂ ![p.src i,p.src j] :=
  p.pair_independent hn _ _ fun he => hne (Fin.castSucc_inj.mp he)

lemma dst_li (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L) {i j : Fin 7} (hne : i ≠ j) :
    LinearIndependent ℂ ![p.dst i,p.dst j] :=
  p.pair_independent hn _ _ fun he => hne (Fin.succ_inj.mp he)

lemma step_eq (p : Path h 8) (i : Fin 6) : p.dst i.castSucc = p.src i.succ := rfl

def Rect (p : Path h 8) (P Q : Plane) (i : Fin 7) : Prop :=
  p.src i ∈ P.space ∧ p.dst i ∈ Q.space

lemma three_rect (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {P Q : Plane} {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : p.Rect P Q i) (hj : p.Rect P Q j) (hk : p.Rect P Q k) :
    3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace P.space Q.space) := by
  have hm (l : Fin 7) (hl : p.Rect P Q l) :
      tensorVecQ (p.src l) (p.dst l) ∈ opKerQ h ⊓ tensorSubspace P.space Q.space :=
    ⟨p.adj l,tensor_mem hl.1 hl.2⟩
  exact rank_of_triple (triple_products (p.src_li hn hik) (p.src_li hn hjk)
    (p.dst_li hn hij) (p.nz k.succ)) (hm i hi) (hm j hj) (hm k hk)

lemma no_three_inside (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {P : Plane} {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : p.Rect P P i) (hj : p.Rect P P j) (hk : p.Rect P P k) : False := by
  have hr := p.three_rect hn hij hik hjk hi hj hk
  exact hn (qubit_subspace_dimK_ge_three_imp_prodState h P.space P.rank hr).2

/-- Seven consecutive vertices cannot all but one be in a plane. -/
lemma two_outside (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L) (P : Plane)
    (e : Fin 7 → Fin 8) (f : Fin 6 → Fin 7) (hf : Function.Injective f)
    (h₁ : ∀ i : Fin 6, p.v (e i.castSucc) = p.src (f i))
    (h₂ : ∀ i : Fin 6, p.v (e i.succ) = p.dst (f i)) :
    ∃ i j, i ≠ j ∧ p.v (e i) ∉ P.space ∧ p.v (e j) ∉ P.space := by
  by_contra! hbad
  have hb : ∃ b : Fin 7, ∀ i, i ≠ b → p.v (e i) ∈ P.space := by
    by_cases he : ∃ i, p.v (e i) ∉ P.space
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,fun j hne => hbad i j hne.symm hi⟩
    · exact ⟨0,fun j _ => Classical.byContradiction fun hj => he ⟨j,hj⟩⟩
  obtain ⟨b,hb⟩ := hb
  have good (i : Fin 6) (h0 : i.castSucc ≠ b) (h1 : i.succ ≠ b) :
      p.Rect P P (f i) := by
    unfold Rect
    rw [← h₁,← h₂]
    exact ⟨hb _ h0,hb _ h1⟩
  have aux (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h₀ : i.castSucc ≠ b) (h₁ : i.succ ≠ b)
      (h₂ : j.castSucc ≠ b) (h₃ : j.succ ≠ b)
      (h₄ : k.castSucc ≠ b) (h₅ : k.succ ≠ b) :=
    p.no_three_inside hn (hf.ne hij) (hf.ne hik) (hf.ne hjk)
      (good i h₀ h₁) (good j h₂ h₃) (good k h₄ h₅)
  fin_cases b
  · apply aux 2 3 4 <;> decide
  · apply aux 2 3 4 <;> decide
  · apply aux 3 4 5 <;> decide
  · apply aux 0 1 4 <;> decide
  · apply aux 0 1 2 <;> decide
  · apply aux 0 1 2 <;> decide
  · apply aux 0 1 2 <;> decide

lemma src_outside (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L) (P : Plane) :
    ∃ i j, i ≠ j ∧ p.src i ∉ P.space ∧ p.src j ∉ P.space :=
  p.two_outside hn P Fin.castSucc Fin.castSucc
    (fun _ _ he => Fin.castSucc_inj.mp he) (fun _ => rfl) (fun _ => rfl)

lemma dst_outside (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L) (P : Plane) :
    ∃ i j, i ≠ j ∧ p.dst i ∉ P.space ∧ p.dst j ∉ P.space :=
  p.two_outside hn P Fin.succ Fin.succ
    (fun _ _ he => Fin.succ_inj.mp he) (fun _ => rfl) (fun _ => rfl)

/-- Projection away from a fixed plane of sources. -/
lemma project_src (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (P : Plane) :
    ∃ T : Pair →ₗ[ℂ] V,
      (∀ x y, T (tensorVecQ x y) = 0 ↔ x ∈ P.space ∨ y = 0) ∧
      (∀ Q : Plane, tensorSubspace P.space Q.space ≤ LinearMap.ker T) ∧
      2 ≤ Module.finrank ℂ ((opKerQ h).map T) ∧
      ∀ i, p.src i ∉ P.space → p.dst i ∈ (opKerQ h).map T := by
  obtain ⟨z,_,he⟩ := P.equation
  let T := firstEval z
  have hi (i : Fin 7) (h0 : p.src i ∉ P.space) : p.dst i ∈ (opKerQ h).map T := by
    rw [he,LinearMap.mem_ker] at h0
    exact pair_mem_of_nonzero_mul z h0 ⟨_,p.adj i,rfl⟩
  refine ⟨T, ?_, ?_, ?_, hi⟩
  · intro x y
    unfold T
    rw [he,LinearMap.mem_ker,firstEval_tensor,smul_eq_zero]
  · intro Q
    rw [tensorSubspace,Submodule.span_le]
    rintro _ ⟨x,hx,y,_,rfl⟩
    rw [he,LinearMap.mem_ker] at hx
    apply LinearMap.mem_ker.mpr
    unfold T
    rw [firstEval_tensor,hx,zero_smul]
  · obtain ⟨i,j,hij,h₁,h₂⟩ := p.src_outside hn P
    exact rank_of_pair (p.dst_li hn hij) (hi i h₁) (hi j h₂)

lemma project_dst (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (Q : Plane) :
    ∃ T : Pair →ₗ[ℂ] V,
      (∀ x y, T (tensorVecQ x y) = 0 ↔ y ∈ Q.space ∨ x = 0) ∧
      (∀ P : Plane, tensorSubspace P.space Q.space ≤ LinearMap.ker T) ∧
      2 ≤ Module.finrank ℂ ((opKerQ h).map T) ∧
      ∀ i, p.dst i ∉ Q.space → p.src i ∈ (opKerQ h).map T := by
  obtain ⟨z,_,he⟩ := Q.equation
  let T := lastEval z
  have hi (i : Fin 7) (h0 : p.dst i ∉ Q.space) : p.src i ∈ (opKerQ h).map T := by
    rw [he,LinearMap.mem_ker] at h0
    apply (((opKerQ h).map T).smul_mem_iff h0).mp
    exact ⟨_,p.adj i,lastEval_tensor _ _ _⟩
  refine ⟨T, ?_, ?_, ?_, hi⟩
  · intro x y
    unfold T
    rw [he,LinearMap.mem_ker,lastEval_tensor,smul_eq_zero]
  · intro P
    rw [tensorSubspace,Submodule.span_le]
    rintro _ ⟨x,_,y,hy,rfl⟩
    rw [he,LinearMap.mem_ker] at hy
    apply LinearMap.mem_ker.mpr
    unfold T
    rw [lastEval_tensor,hy,zero_smul]
  · obtain ⟨i,j,hij,h₁,h₂⟩ := p.dst_outside hn Q
    exact rank_of_pair (p.src_li hn hij) (hi i h₁) (hi j h₂)


lemma projection_rank (K : Submodule ℂ Pair) (T : Pair →ₗ[ℂ] V) :
    Module.finrank ℂ (K.map T) + Module.finrank ℂ ↥(K ⊓ LinearMap.ker T) =
      Module.finrank ℂ K := by
  let f := T.comp K.subtype
  have h₁ : LinearMap.range f = K.map T := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.2,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  have h₂ : (LinearMap.ker f).map K.subtype = K ⊓ LinearMap.ker T := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2,hu⟩
    · rintro ⟨hu,hx⟩
      exact ⟨⟨x,hu⟩,hx,rfl⟩
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have he := (Submodule.equivMapOfInjective K.subtype Subtype.val_injective
    (LinearMap.ker f)).finrank_eq
  rwa [h₁,he,h₂] at hf

lemma full_projection {K W : Submodule ℂ Pair} {T : Pair →ₗ[ℂ] V}
    (hk : Module.finrank ℂ K = 5)
    (ht : 2 ≤ Module.finrank ℂ (K.map T))
    (hw : 3 ≤ Module.finrank ℂ W) (hle : W ≤ K ⊓ LinearMap.ker T) :
    Module.finrank ℂ (K.map T) = 2 ∧ K ⊓ LinearMap.ker T = W := by
  have hr := projection_rank K T
  have hm := Submodule.finrank_mono hle
  exact ⟨by omega, (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm⟩

lemma second_rect (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (P Q : Plane) (hd : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace P.space Q.space)) :
    ∃ P' Q' : Plane, ∀ i : Fin 7, ¬ p.Rect P Q i → p.Rect P' Q' i := by
  obtain ⟨T,hT,hTk,hTd,hTi⟩ := p.project_src hn P
  obtain ⟨U,hU,hUk,hUd,hUi⟩ := p.project_dst hn Q
  obtain ⟨hrT,heT⟩ := full_projection hk hTd hd (inf_le_inf_left _ (hTk Q))
  obtain ⟨hrU,heU⟩ := full_projection hk hUd hd (inf_le_inf_left _ (hUk P))
  refine ⟨⟨_,hrU⟩,⟨_,hrT⟩,?_⟩
  intro i ho
  have ht : tensorVecQ (p.src i) (p.dst i) ∉ opKerQ h ⊓ tensorSubspace P.space Q.space := by
    intro hm
    have hs := (mem_tensorSubspace_iff_slices _ _ _).mp hm.2
    obtain ⟨a,ha⟩ : ∃ a, p.src i a ≠ 0 := by
      by_contra! he
      exact p.nz i.castSucc (funext he)
    obtain ⟨b,hb⟩ : ∃ b, p.dst i b ≠ 0 := by
      by_contra! he
      exact p.nz i.succ (funext he)
    apply ho
    constructor
    · apply (P.space.smul_mem_iff hb).mp
      have he : p.dst i b • p.src i = fun a => tensorVecQ (p.src i) (p.dst i) (a,b) :=
        funext fun _ => mul_comm _ _
      rw [he]
      exact hs.1 b
    · exact (Q.space.smul_mem_iff ha).mp (hs.2 a)
  constructor
  · apply hUi
    intro hm
    apply ht
    rw [← heU]
    exact ⟨p.adj i, LinearMap.mem_ker.mpr ((hU _ _).mpr (Or.inl hm))⟩
  · apply hTi
    intro hm
    apply ht
    rw [← heT]
    exact ⟨p.adj i, LinearMap.mem_ker.mpr ((hT _ _).mpr (Or.inl hm))⟩

/-- Finite counting of adjacent labels. The proof checks only 128
binary strings and uses reduction in the logical kernel. -/
abbrev Twice (f : Fin 7 → Bool) (a b : Bool) : Prop :=
  ∃ i j : Fin 6, i ≠ j ∧ f i.castSucc = a ∧ f i.succ = b ∧
    f j.castSucc = a ∧ f j.succ = b

abbrev ThreeFalse (f : Fin 7 → Bool) : Prop :=
  ∃ i j k : Fin 7, i < j ∧ j < k ∧ f i = false ∧ f j = false ∧ f k = false

set_option maxHeartbeats 2200000 in
lemma count_labels (f : Fin 7 → Bool) :
    Twice f true true ∨ (ThreeFalse f ∧
      (Twice f false false ∨ (Twice f true false ∧ Twice f false true))) := by
  have aux : ∀ a b c d e u v : Bool, let g := ![a,b,c,d,e,u,v]
      Twice g true true ∨ (ThreeFalse g ∧
        (Twice g false false ∨ (Twice g true false ∧ Twice g false true))) := by
    decide
  have he : ![f 0,f 1,f 2,f 3,f 4,f 5,f 6] = f := by
    funext i
    fin_cases i <;> rfl
  have hx := aux (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
  dsimp only at hx
  rwa [he] at hx

lemma twice_eq (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {f : Fin 7 → Bool} {a b : Bool} {P Q : Plane}
    (ha : ∀ i, f i = a → p.dst i ∈ P.space)
    (hb : ∀ i, f i = b → p.src i ∈ Q.space)
    (ht : Twice f a b) : P.space = Q.space := by
  obtain ⟨i,j,hij,hi,hi',hj,hj'⟩ := ht
  exact P.eq_of_points Q (p.dst_li hn (Fin.castSucc_injective _ |>.ne hij))
    (ha _ hi) (ha _ hj) (by rw [step_eq]; exact hb _ hi') (by rw [step_eq]; exact hb _ hj')

theorem no_rectangle (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (P Q : Plane) :
    Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace P.space Q.space) ≤ 2 := by
  classical
  by_contra! hr
  have hPQ := across_of_rank P Q hr
  obtain ⟨P',Q',hother⟩ := p.second_rect hn hk P Q hr
  let f : Fin 7 → Bool := fun i => decide (p.Rect P Q i)
  have ht (i : Fin 7) (he : f i = true) : p.Rect P Q i := of_decide_eq_true he
  have hf (i : Fin 7) (he : f i = false) : p.Rect P' Q' i :=
    hother i (of_decide_eq_false he)
  have same {a : Bool} {R S : Plane} (ha : ∀ i, f i = a → p.Rect R S i)
      (hac : Across h R S) (hrep : Twice f a a) : False :=
    across_distinct hn hac (p.twice_eq hn (fun i e => (ha i e).2)
      (fun i e => (ha i e).1) hrep).symm
  rcases count_labels f with h₁|⟨⟨i,j,k,hij,hjk,hi,hj,hkk⟩,h₂⟩
  · exact same ht hPQ h₁
  have hPQ' := across_of_rank P' Q' (p.three_rect hn hij.ne (hij.trans hjk).ne hjk.ne
    (hf i hi) (hf j hj) (hf k hkk))
  rcases h₂ with h₂|⟨h₃,h₄⟩
  · exact same hf hPQ' h₂
  · have he₁ : Q.space = P'.space :=
      p.twice_eq hn (fun i e => (ht i e).2) (fun i e => (hf i e).1) h₃
    have he₂ : Q'.space = P.space :=
      p.twice_eq hn (fun i e => (hf i e).2) (fun i e => (ht i e).1) h₄
    exact hn (across_cycle hPQ (across_congr he₁.symm he₂ hPQ'))


lemma triple_not_rect (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (P Q : Plane) {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : p.Rect P Q i) (hj : p.Rect P Q j) (h₀ : p.Rect P Q k) : False :=
  (by decide : ¬ (3 ≤ 2)) ((p.three_rect hn hij hik hjk hi hj h₀).trans
    (p.no_rectangle hn hk P Q))

lemma src_not_all (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (P : Plane) : ¬ ∀ i, p.src i ∈ P.space := by
  obtain ⟨i,_,_,hi,_⟩ := p.src_outside hn P
  exact fun hall => hi (hall i)

lemma dst_not_all (p : Path h 8) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (P : Plane) : ¬ ∀ i, p.dst i ∈ P.space := by
  obtain ⟨i,_,_,hi,_⟩ := p.dst_outside hn P
  exact fun hall => hi (hall i)

end Path
end
end QBranch
end PU2
