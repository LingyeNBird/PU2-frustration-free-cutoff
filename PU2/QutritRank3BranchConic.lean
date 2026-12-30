module

public import PU2.QutritRank3LinePaths

@[expose] public section


/-!
# Target conic at a branching source

Without product relations the two relations annihilated on the left
by the branch have the overlapping-row normal form. Their equations
place every target outside the branch plane on a nonsplit conic.
There are at most six sources on this conic and a finite path with
unique predecessors can enter the branch plane at most once.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open MvPolynomial Forms
variable {a : V} {e : Frame}

namespace FrameQuad

def form (e : Frame) : Pol := lin e.a * lin e.c - lin e.b * lin e.b

lemma degree (e : Frame) : (form e).IsHomogeneous 2 :=
  ((lin_degree e.a).mul (lin_degree e.c)).sub ((lin_degree e.b).mul (lin_degree e.b))

lemma value (e : Frame) (v : V) :
    eval v (form e) = ev e.a v * ev e.c v - ev e.b v * ev e.b v := by
  rw [form,map_sub,map_mul,map_mul,eval_lin,eval_lin,eval_lin]

lemma ne (e : Frame) : form e ≠ 0 := by
  obtain ⟨v,h₁,h₂,h₃⟩ := QSkew.frame_point e 1 0 1
  intro h₀
  have he := value e v
  rw [h₀,map_zero,h₁,h₂,h₃,one_mul,zero_mul,sub_zero] at he
  exact zero_ne_one he

lemma zero_left (hq : eval v (form e) = 0) (he : ev e.a v = 0) : ev e.b v = 0 := by
  rw [value,he,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hq
  exact hq.elim id id

lemma no_line (e : Frame) (z : V) (hz : z ≠ 0) :
    ¬ ∀ v, ev z v = 0 → eval v (form e) = 0 := by
  intro he
  obtain ⟨u,hu,hz',ha⟩ := plane_intersection (plane_dim hz).ge (plane_dim e.na).ge
  have h₁ := LinearMap.mem_ker.mp hz'
  have h₂ := LinearMap.mem_ker.mp ha
  have h₃ := zero_left (he u h₁) h₂
  have hc : ev e.c u ≠ 0 := by
    intro h₄
    exact hu (QSkew.frame_eq e (h₂.trans (map_zero _).symm)
      (h₃.trans (map_zero _).symm) (h₄.trans (map_zero _).symm))
  apply (Plane.mk _ (plane_dim hz)).not_few
  apply (Few.point u).mono
  intro v hv hmem
  have hh := LinearMap.mem_ker.mp hmem
  have h₄ := he (u+v) (by rw [map_add,h₁,hh,zero_add])
  rw [value,map_add,map_add,map_add,h₂,h₃,zero_add,zero_add] at h₄
  have h₅ : ev e.a v * ev e.c u = 0 := by
    have h₆ := he v hh
    rw [value] at h₆
    linear_combination h₄ - h₆
  have hav := (mul_eq_zero.mp h₅).resolve_right hc
  exact ray_of_mem hv (two_cuts_line hu h₂ h₃ e.ab hav (zero_left (he v hh) hav))

theorem conic (e : Frame) : Conic (form e) :=
  conic_of_no_line (degree e) (ne e) (no_line e)

end FrameQuad

/-- In the row space, the first two equations have consecutive
second factors in a basis. The first factors cut out the branch ray. -/
structure BranchPencil (h : TwoQuditOp 3) (a z x y : V) (e : Frame) : Prop where
  branch : Branch h a z
  indep : LinearIndependent ℂ ![x,y]
  first : ev x a = 0
  second : ev y a = 0
  row₁ : tensorVecQ x e.a + tensorVecQ y e.b ∈ rowSpaceQ h
  row₂ : tensorVecQ x e.b + tensorVecQ y e.c ∈ rowSpaceQ h

theorem Branch.pencil_form (P : Branch h a z) (H : NoProducts h) :
    ∃ x y e, BranchPencil h a z x y e := by
  obtain ⟨x,y,hx,hy,hi⟩ := two_of_rank (plane_dim P.na).ge
  have hx' := LinearMap.mem_ker.mp hx
  have hy' := LinearMap.mem_ker.mp hy
  have hr := row_pencil_rank (h := koszulDualOp h) P.na hi hx' hy'
  rw [P.base.dual_restriction,P.rank] at hr
  obtain ⟨e,h₁,h₂⟩ := (rows_of_empty (H.empty a) hi).normal_basis hr.ge
  have aux (M : Pair) (hm : M ∈ pencil (koszulDualOp h) a) : M ∈ rowSpaceQ h := by
    rw [← opKerQ_koszulDualOp]
    exact ((pencil_iff _ _ _).mp hm).1
  exact ⟨x,y,e,P,hi,(ev_comm _ _).trans hx',(ev_comm _ _).trans hy',aux _ h₁,aux _ h₂⟩

namespace BranchPencil
open FrameQuad

lemma off (D : BranchPencil h a z x y e) (hu : u ≠ 0) (he : ray u ≠ ray a) :
    ev x u ≠ 0 ∨ ev y u ≠ 0 := by
  by_contra! h₀
  exact he (ray_of_mem hu (two_cuts_line D.branch.na D.first D.second D.indep h₀.1 h₀.2))

lemma equations (D : BranchPencil h a z x y e) (he : tensorVecQ u v ∈ opKerQ h) :
    ev x u * ev e.a v + ev y u * ev e.b v = 0 ∧
    ev x u * ev e.b v + ev y u * ev e.c v = 0 := by
  rw [mem_opKerQ_iff_forall_rowSpaceQ] at he
  constructor
  · simpa only [add_dotProduct,product_eval] using he _ D.row₁
  · simpa only [add_dotProduct,product_eval] using he _ D.row₂

lemma residual (D : BranchPencil h a z x y e) (hu : u ≠ 0) (ha : ray u ≠ ray a)
    (he : tensorVecQ u v ∈ opKerQ h) : eval v (form e) = 0 := by
  obtain ⟨h₁,h₂⟩ := D.equations he
  rw [value]
  rcases D.off hu ha with hx | hy
  · apply (mul_eq_zero.mp (show ev x u * _ = 0 from ?_)).resolve_left hx
    linear_combination ev e.c v * h₁ - ev e.b v * h₂
  · apply (mul_eq_zero.mp (show ev y u * _ = 0 from ?_)).resolve_left hy
    linear_combination ev e.a v * h₂ - ev e.b v * h₁

lemma target (D : BranchPencil h a z x y e) (v : V) (_hv : v ≠ 0)
    (ht : HasPred h v) (hz : ev z v ≠ 0) : eval v (form e) = 0 := by
  obtain ⟨u,hu,he⟩ := ht
  exact D.residual hu (fun hr => hz ((D.branch.edge v).mp (ray_edge he hr rfl))) he

theorem no_path_ten (D : BranchPencil h a z x y e) : NoPath h 10 := by
  intro p
  have hb := D.branch.few_on_conic (conic e) D.target
  have ht : Bound (fun v => ev z v = 0 ∧ ∃ i, 0 < i.val ∧ v = p.v i) 1 := by
    apply Bound.single
    rintro _ _ _ _ ⟨hu,i,hi,rfl⟩ ⟨hv,j,hj,rfl⟩
    rw [D.branch.target_once p hi hj hu hv]
  let q := p.window 1 8 (by decide)
  have hh := (ht.union hb).length (path_distinct q D.branch.base.finite) (by
    intro i
    let j : Fin 10 := ⟨1+i.val,by omega⟩
    have hm := path_mid p j (by simp [j]) (by dsimp [j]; omega)
    by_cases hz : ev z (p.v j) = 0
    · exact Or.inl ⟨hz,j,by simp [j],rfl⟩
    exact Or.inr ⟨D.target _ (p.nz j) hm.2 hz,hm.1⟩)
  omega

end BranchPencil
end
end QR3
end PU2
