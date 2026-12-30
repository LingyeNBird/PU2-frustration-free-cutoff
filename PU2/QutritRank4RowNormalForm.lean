module

public import PU2.QutritRank4TerminalPlanes

@[expose] public section


/-!
# Normal form of a pencil without dependent rows

For a subspace of pairs of qutrits in which every nonzero pair is
independent, the images of the two projections are distinct. Otherwise
their ratio would have a complex eigenvector. In dimension at least
two the images are therefore two distinct planes. Lifting a common
nonzero point yields a basis of the form (e₀,e₁), (e₁,e₂).
-/

namespace PU2
namespace QBranch
open QBoundary
open scoped BigOperators Matrix
noncomputable section

lemma li_of_not_smul {x y : V} (hx : x ≠ 0)
    (he : ∀ t : ℂ, t • x ≠ y) : LinearIndependent ℂ ![x,y] :=
  pair_of_outside hx (fun h => by
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    exact he t ht)

lemma triple_cancel {x y z : V} (hi : LinearIndependent ℂ ![x,y,z])
    {a b c : ℂ} (he : a • x + b • y + c • z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let t : Fin 3 → ℂ := ![a,b,c]
  have h₀ : ∑ i, t i • (![x,y,z] : Fin 3 → V) i = 0 := by
    rw [Fin.sum_univ_three]
    exact he
  have hh := Fintype.linearIndependent_iff.mp hi t h₀
  exact ⟨hh 0,hh 1,hh 2⟩

lemma triple_of_cancel {x y z : V}
    (he : ∀ a b c : ℂ, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    LinearIndependent ℂ ![x,y,z] := by
  rw [Fintype.linearIndependent_iff]
  intro t ht
  rw [Fin.sum_univ_three] at ht
  obtain ⟨h₁,h₂,h₃⟩ := he _ _ _ ht
  intro i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

lemma third_outside {x y z : V} {S : Submodule ℂ V}
    (hi : LinearIndependent ℂ ![x,y]) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∉ S) :
    LinearIndependent ℂ ![x,y,z] := by
  apply triple_of_cancel
  intro a b c he
  have hc : c = 0 := by
    by_contra hn
    apply hz
    apply (S.smul_mem_iff hn).mp
    rw [eq_neg_of_add_eq_zero_right he]
    exact S.neg_mem (S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy))
  rw [hc,zero_smul,add_zero] at he
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp hi _ _ he
  exact ⟨ha,hb,hc⟩

/-- A basis with three named entries. -/
structure Frame where
  a : V
  b : V
  c : V
  li : LinearIndependent ℂ ![a,b,c]

namespace Frame

lemma ab (e : Frame) : LinearIndependent ℂ ![e.a,e.b] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  have ht := triple_cancel e.li
    (show a • e.a + b • e.b + (0 : ℂ) • e.c = 0 by rwa [zero_smul,add_zero])
  exact ⟨ht.1,ht.2.1⟩

lemma bc (e : Frame) : LinearIndependent ℂ ![e.b,e.c] := by
  apply LinearIndependent.pair_iff.mpr
  intro b c he
  have ht := triple_cancel e.li
    (show (0 : ℂ) • e.a + b • e.b + c • e.c = 0 by rwa [zero_smul,zero_add])
  exact ht.2

lemma ac (e : Frame) : LinearIndependent ℂ ![e.a,e.c] := by
  apply LinearIndependent.pair_iff.mpr
  intro a c he
  have ht := triple_cancel e.li
    (show a • e.a + (0 : ℂ) • e.b + c • e.c = 0 by rwa [zero_smul,add_zero])
  exact ⟨ht.1,ht.2.2⟩

lemma na (e : Frame) : e.a ≠ 0 := pairLI_left_ne e.ab
lemma nb (e : Frame) : e.b ≠ 0 := pairLI_right_ne e.ab
lemma nc (e : Frame) : e.c ≠ 0 := pairLI_right_ne e.bc

def vector (e : Frame) : Fin 3 → V := ![e.a,e.b,e.c]

def basis (e : Frame) : Module.Basis (Fin 3) ℂ V :=
  basisOfLinearIndependentOfCardEqFinrank e.li
    (by rw [Fintype.card_fin,Module.finrank_fin_fun])

lemma basis_eq (e : Frame) (i : Fin 3) : e.basis i = e.vector i := by
  simp [basis,vector]

lemma expansion (e : Frame) (v : V) :
    ∃ a b c : ℂ, v = a • e.a + b • e.b + c • e.c := by
  have he := e.basis.sum_repr v
  rw [Fin.sum_univ_three] at he
  simp only [basis_eq] at he
  exact ⟨_,_,_,he.symm⟩

lemma neighboring (e : Frame) (t : ℂ) :
    LinearIndependent ℂ ![e.a + t • e.b,e.b + t • e.c] := by
  apply LinearIndependent.pair_iff.mpr
  intro u v he
  rw [smul_add,smul_add,smul_smul,smul_smul,← add_assoc,add_assoc (u • e.a),
    ← add_smul] at he
  obtain ⟨h₁,h₂,_⟩ := triple_cancel e.li he
  rw [h₁,zero_mul,zero_add] at h₂
  exact ⟨h₁,h₂⟩

lemma scaled (e : Frame) (a b : ℂ) (hn : a ≠ 0 ∨ b ≠ 0) :
    a • e.a + b • e.b ≠ 0 := by
  intro he
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp e.ab a b he
  exact hn.elim (fun h => h ha) (fun h => h hb)

end Frame

def RowFree (S : Submodule ℂ (V × V)) : Prop :=
  ∀ p ∈ S, p ≠ 0 → LinearIndependent ℂ ![p.1,p.2]

namespace RowFree
variable {S : Submodule ℂ (V × V)}

def left (S : Submodule ℂ (V × V)) : S →ₗ[ℂ] V :=
  (LinearMap.fst ℂ V V).comp S.subtype

def right (S : Submodule ℂ (V × V)) : S →ₗ[ℂ] V :=
  (LinearMap.snd ℂ V V).comp S.subtype

lemma left_inj (hs : RowFree S) : Function.Injective (left S) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  by_contra hn
  exact pairLI_left_ne (hs x.val x.property hn) hx

lemma right_inj (hs : RowFree S) : Function.Injective (right S) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  by_contra hn
  exact pairLI_right_ne (hs x.val x.property hn) hx

lemma not_same (hs : RowFree S) (hr : 1 ≤ Module.finrank ℂ S) :
    ¬ LinearMap.range (right S) ≤ LinearMap.range (left S) := by
  intro hle
  let e := LinearEquiv.ofInjective (left S) hs.left_inj
  let B := (right S).codRestrict (LinearMap.range (left S))
    (fun v => hle (LinearMap.mem_range_self _ _))
  let T : Module.End ℂ S := e.symm.toLinearMap.comp B
  have : Nontrivial S := Module.nontrivial_of_finrank_pos (R := ℂ) hr
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue T
  obtain ⟨p,hp,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  have he : T p = t • p := Module.End.mem_eigenspace_iff.mp hp
  have he' : B p = t • e p := by
    have hh := congrArg e he
    change e (e.symm (B p)) = e (t • p) at hh
    rwa [e.apply_symm_apply,map_smul] at hh
  exact pairLI_smul (hs p.val p.property (fun he => hne (Subtype.ext he)))
    (r := t) (congrArg Subtype.val he').symm

lemma rank_two (hs : RowFree S) (hr : 2 ≤ Module.finrank ℂ S) :
    Module.finrank ℂ S = 2 := by
  have hn : LinearMap.range (left S) ≠ ⊤ :=
    fun he => hs.not_same (by omega) (he.symm ▸ le_top)
  have hh := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [LinearMap.finrank_range_of_inj hs.left_inj,finrank_top,Module.finrank_fin_fun] at hh
  omega

lemma left_rank (hs : RowFree S) (hr : 2 ≤ Module.finrank ℂ S) :
    Module.finrank ℂ (LinearMap.range (left S)) = 2 := by
  rw [LinearMap.finrank_range_of_inj hs.left_inj,hs.rank_two hr]

lemma right_rank (hs : RowFree S) (hr : 2 ≤ Module.finrank ℂ S) :
    Module.finrank ℂ (LinearMap.range (right S)) = 2 := by
  rw [LinearMap.finrank_range_of_inj hs.right_inj,hs.rank_two hr]

lemma normal_basis (hs : RowFree S) (hr : 2 ≤ Module.finrank ℂ S) :
    ∃ e : Frame, (e.a,e.b) ∈ S ∧ (e.b,e.c) ∈ S := by
  obtain ⟨v,hv,⟨p,hp⟩,⟨q,hq⟩⟩ := plane_intersection (hs.right_rank hr).ge (hs.left_rank hr).ge
  have h₁ : p.val.2 = q.val.1 := hp.trans hq.symm
  have hn : p.val ≠ 0 := by
    intro he
    apply hv
    rw [← hp]
    change p.val.2 = 0
    rw [he]
    rfl
  have hn' : q.val ≠ 0 := by
    intro he
    apply hv
    rw [← hq]
    change q.val.1 = 0
    rw [he]
    rfl
  have hli := hs _ p.property hn
  have hlj := hs _ q.property hn'
  have hm : p.val.2 ∈ LinearMap.range (left S) := ⟨q,h₁.symm⟩
  have hout : q.val.2 ∉ LinearMap.range (left S) := by
    intro hh
    let P : Plane := ⟨_,hs.left_rank hr⟩
    let Q : Plane := ⟨_,hs.right_rank hr⟩
    have he := Q.eq_of_points P hlj ⟨p,h₁⟩ ⟨q,rfl⟩ ⟨q,rfl⟩ hh
    exact hs.not_same (by omega) he.le
  let e : Frame := ⟨p.val.1,p.val.2,q.val.2,
    third_outside (S := LinearMap.range (left S)) hli ⟨p,rfl⟩ hm hout⟩
  refine ⟨e,p.property,?_⟩
  change (p.val.2,q.val.2) ∈ S
  rw [h₁]
  exact q.property

end RowFree

lemma pairCombo_inj {x y : V} (hi : LinearIndependent ℂ ![x,y]) :
    Function.Injective (pairCombo x y) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have he (j : Fin 3) : p.1 j = 0 ∧ p.2 j = 0 := by
    apply LinearIndependent.pair_iff.mp hi
    funext i
    change p.1 j * x i + p.2 j * y i = 0
    rw [mul_comm (p.1 j),mul_comm (p.2 j)]
    exact congrFun hp (i,j)
  exact Prod.ext (funext fun j => (he j).1) (funext fun j => (he j).2)

lemma frame_pairs_li (e : Frame) :
    LinearIndependent ℂ ![(e.a,e.b),(e.b,e.c)] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  exact LinearIndependent.pair_iff.mp e.ab _ _ (congrArg Prod.fst he)

lemma frame_placed_li {x y : V} (hi : LinearIndependent ℂ ![x,y]) (e : Frame) :
    LinearIndependent ℂ ![tensorVecQ x e.a + tensorVecQ y e.b,
      tensorVecQ x e.b + tensorVecQ y e.c] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  apply LinearIndependent.pair_iff.mp (frame_pairs_li e)
  apply pairCombo_inj hi
  rw [map_add,map_smul,map_smul,map_zero]
  exact he

lemma row_pair_one (e : Frame) {h : TwoQuditOp 3} (hp : NoPred h) :
    RowFree (sol h e.a e.b e.b e.c) := by
  intro p hm hne
  obtain ⟨h₁,h₂⟩ := mem_sol.mp hm
  have aux {x y v : V} (hli : LinearIndependent ℂ ![x,y]) (hv : v ≠ 0)
      (hx : tensorVecQ x v ∈ opKerQ h) (hy : tensorVecQ y v ∈ opKerQ h) : False :=
    (ne_ray_of_li hli) (ray_pred hp (pairLI_left_ne hli) hv (pairLI_right_ne hli) hx hy)
  have hp' : p.1 ≠ 0 := by
    intro he
    have hn : p.2 ≠ 0 := fun ht => hne (Prod.ext he ht)
    rw [he,tensor_zero_r,zero_add] at h₁ h₂
    exact aux e.bc hn h₁ h₂
  apply li_of_not_smul hp'
  rintro t ht
  rw [← ht,tensor_scale_right,← tensor_scale_left,← tensor_add_left] at h₁ h₂
  exact aux (e.neighboring t) hp' h₁ h₂


lemma rows_of_empty {h : TwoQuditOp 3} {z x y : V} (he : EmptyPencil h z) (hi : LinearIndependent ℂ ![x,y]) :
    RowFree ((pencil h z).comap (pairCombo x y)) := by
  intro p hm hne
  have hh : tensorVecQ x p.1 + tensorVecQ y p.2 ∈ pencil h z := hm
  by_cases h₁ : p.1 = 0
  · have h₂ : p.2 ≠ 0 := fun h0 => hne (Prod.ext h₁ h0)
    rw [h₁,tensor_zero_r,zero_add] at hh
    exact (he _ _ (pairLI_right_ne hi) h₂ hh).elim
  apply li_of_not_smul h₁
  intro t ht
  rw [← ht,tensor_scale_right,← tensor_scale_left,← tensor_add_left] at hh
  exact he _ _ (Few.affine_ne hi t) h₁ hh

lemma pencil_in_rows {h : TwoQuditOp 3} {z x y : V} (hz : z ≠ 0)
    (hi : LinearIndependent ℂ ![x,y]) (hx : ev z x = 0) (hy : ev z y = 0) :
    ((pencil h z).comap (pairCombo x y)).map (pairCombo x y) = pencil h z := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact hp
  · intro M hm
    obtain ⟨a,b,rfl⟩ := pencil_decomp hz hi hx hy hm
    exact ⟨(a,b),hm,rfl⟩

lemma row_pencil_rank {h : TwoQuditOp 3} {z x y : V} (hz : z ≠ 0)
    (hi : LinearIndependent ℂ ![x,y]) (hx : ev z x = 0) (hy : ev z y = 0) :
    Module.finrank ℂ ((pencil h z).comap (pairCombo x y)) = Module.finrank ℂ (pencil h z) := by
  have he := (((pencil h z).comap (pairCombo x y)).equivMapOfInjective _
    (pairCombo_inj hi)).finrank_eq
  rwa [pencil_in_rows hz hi hx hy] at he

end
end QBranch
end PU2
