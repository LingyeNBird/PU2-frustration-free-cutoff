module

public import PU2.QutritRank3G9FreeConic
public import PU2.QutritRank3G9ProductPlanes

@[expose] public section


/-!
# Paths into a branching source

No branching target can occur on the way to a branching source. For
two product-free pencils all vertices with incoming edges on such a
path lie on both conics. For a product whose left factor does not kill
the branch, the preceding vertices all lie in the same plane.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

open MvPolynomial Forms

lemma Fan.no_back (A : Fan h a) (p : QBranch.Path (revOp h) (n+1))
    (ha : p.v 0 = a) (i : Fin (n+1)) : tensorVecQ a (p.v i) ∉ opKerQ h := by
  intro he
  apply p.no_return A.base.reverse.finite 0 i (Fin.zero_le _)
  rwa [ha,edge_rev]

lemma Fan.along (A : Fan h a) (p : QBranch.Path (revOp h) (n+1))
    (ha : p.v 0 = a) (i : Fin (n+1)) : Module.finrank ℂ (pred h (p.v i)) ≤ 1 := by
  by_contra! hbr
  obtain ⟨v,hv,he,hf⟩ := plane_intersection A.rank.ge hbr
  have h₀ : tensorVecQ v (p.v 0) ∈ opKerQ (revOp h) := by
    rw [ha,edge_rev]
    exact he
  let q := p.prepend hv h₀
  apply q.no_return A.base.reverse.finite 0 i.succ (Fin.zero_le _)
  change tensorVecQ (Fin.cons (α := fun _ => V) v p.v i.succ) (Fin.cons (α := fun _ => V) v p.v 0) ∈ _
  rw [Fin.cons_succ,Fin.cons_zero,edge_rev]
  exact hf

lemma Fan.along_ne (A : Fan h a) (B : Fan (revOp h) b)
    (p : QBranch.Path (revOp h) (n+1)) (ha : p.v 0 = a) (i : Fin (n+1)) :
    ray (p.v i) ≠ ray b := by
  intro he
  have hr := A.along p ha i
  rw [pred_ray_eq h he,← succ_rev,B.rank] at hr
  exact (by decide : ¬ 2 ≤ 1) hr

lemma Fan.chain (A : Fan h a) (p : QBranch.Path (revOp h) (n+1))
    (ha : p.v 0 = a) (i : Fin (n+1)) (hi : i.val+1 < n+1) :
    pred h (p.v i) = ray (p.v ⟨i.val+1,hi⟩) :=
  line_rank (A.along p ha i) (p.nz _) ((edge_rev _ _ _).mp (p.edge i hi))

lemma Fan.stop (_A : Fan h a) (p : QBranch.Path (revOp h) (n+1))
    (ha : p.v 0 = a) (ht : ¬ Starts (revOp h) (n+1) a) :
    ¬ HasPred h (p.v (Fin.last n)) := by
  intro hs
  have hh (i : Fin (n+1)) : Starts (revOp h) (n+1-i.val) (p.v i) := by
    induction i using Fin.reverseInduction with
    | last =>
      rw [Fin.val_last,Nat.add_sub_cancel_left]
      exact (starts_one (p.nz _)).mpr ((hasSucc_rev _ _).mpr hs)
    | cast i ih =>
      rw [Fin.val_castSucc,show n+1-i.val = n+1-i.succ.val+1 by simp; omega]
      exact starts_prepend (p.nz _) (p.edge i.castSucc (by simp)) ih
  apply ht
  rw [← ha]
  exact hh 0

variable {q r : Pol}

/-- The shorter conic bound needs neither branch to be terminal. -/
theorem Arc.height_four (C : Arc h a q) (B : Arc (revOp h) b r) :
    ¬ Starts (revOp h) 5 a := by
  rintro ⟨p,ha⟩
  have hd := path_distinct p C.fan.base.reverse.finite
  have hr (i : Fin 6) : eval (p.v i) r = 0 := by
    by_cases hi : i = 0
    · rw [hi,ha]
      exact B.other_branch C.fan
    let j : Fin 6 := ⟨i.val-1,by omega⟩
    have hj : j.val+1 < 6 := by change i.val-1+1 < 6; omega
    have hij : (⟨j.val+1,hj⟩ : Fin 6) = i := Fin.ext (by change i.val-1+1 = _; omega)
    have hh := B.land (p.nz j) (C.fan.along_ne B.fan p ha j) (p.edge j hj)
    rwa [hij] at hh
  have hq (i : Fin 6) (hi : i.val+1 < 6) : eval (p.v i) q = 0 := by
    have hne : ray (p.v ⟨i.val+1,hi⟩) ≠ ray a := by
      rw [← ha]
      exact ne_ray_of_li (hd.indep (by intro hei; have hh := congrArg Fin.val hei; simp at hh))
    exact C.land (p.nz _) hne ((edge_rev _ _ _).mp (p.edge i hi))
  let p' := p.take 5 (by decide)
  have hl := (C.intersection B).length (path_distinct p' C.fan.base.reverse.finite)
    (fun i => ⟨hq ⟨i.val,by omega⟩ (by simp; omega),hr _⟩)
  exact (by decide : ¬ 5 ≤ 4) hl

/-- Once both ends of a segment have incoming edges, its second
vertex is on the residual conic whenever the branch is initial. -/
lemma Arc.from_initial (C : Arc h a q) (H : Initial h) (hu : u ≠ 0)
    (hp : HasPred h u) (he : tensorVecQ u v ∈ opKerQ h) : eval v q = 0 :=
  C.land hu (fun hr => H a C.fan.nz C.fan.rank.ge (hasPred_of_ray hr hp)) he

theorem Arc.no_path_ten (C : Arc h a q) (H : Initial h) : NoPath h 10 := by
  intro p
  let t := p.window 2 7 (by decide)
  have hl := C.six.length (path_distinct t C.fan.base.finite) (by
    intro i
    let j : Fin 10 := ⟨1+i.val,by omega⟩
    have hj : j.val+1 < 10 := by dsimp [j]; omega
    have ho := C.from_initial H (p.nz j) (path_mid p j (by simp [j]) hj).2 (p.edge j hj)
    have hk : (⟨j.val+1,hj⟩ : Fin 10) = ⟨2+i.val,by omega⟩ :=
      Fin.ext (by dsimp [j]; omega)
    rw [hk] at ho
    exact ⟨ho,(path_mid p ⟨2+i.val,by omega⟩ (by simp) (by simp; omega)).1⟩)
  exact (by decide : ¬ 7 ≤ 6) hl

lemma three_in_plane (F : FinCase h) {c d e f : V} {S : Submodule ℂ V}
    (hs : Module.finrank ℂ S = 2) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (hce : LinearIndependent ℂ ![c,e]) (hde : LinearIndependent ℂ ![d,e]) (hn : f ≠ 0)
    (h₁ : tensorVecQ c d ∈ opKerQ h) (h₂ : tensorVecQ d e ∈ opKerQ h)
    (h₃ : tensorVecQ e f ∈ opKerQ h) : False := by
  have hl : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) :=
    rank_of_triple (triple_products hce hde hde hn) ⟨h₁,tensor_mem hc hd⟩
      ⟨h₂,tensor_mem hd he⟩ ⟨h₃,tensor_mem he hf⟩
  exact (by decide : ¬ 3 ≤ 2) (hl.trans (binary_kernel_bound F.finite S hs))

lemma no_binary_four (F : FinCase h) (hx : x ≠ 0) (p : QBranch.Path h 4)
    (hs : ∀ i, ev x (p.v i) = 0) : False := by
  have hd := path_distinct p F.finite
  have hm (i : Fin 4) : p.v i ∈ LinearMap.ker (ev x) := LinearMap.mem_ker.mpr (hs _)
  exact three_in_plane F (plane_dim hx) (hm 0) (hm 1) (hm 2) (hm 3)
    (hd.indep (by decide)) (hd.indep (by decide)) (p.nz 3)
    (p.edge 0 (by decide)) (p.edge 1 (by decide)) (p.edge 2 (by decide))

lemma height_off (P : Factor h x y) (A : Fan h a) (hx : ev x a ≠ 0) :
    ¬ Starts (revOp h) 4 a := by
  rintro ⟨p,ha⟩
  apply no_binary_four A.base.reverse P.left (p.window 1 4 (by decide))
  intro i
  let j : Fin 5 := ⟨i.val,by omega⟩
  have hj : j.val+1 < 5 := by dsimp [j]; omega
  have hy : ev y (p.v j) ≠ 0 := by
    intro hy
    apply A.no_back p ha j
    rw [← mem_succ,full_plane P A.nz A.rank.ge hx,LinearMap.mem_ker]
    exact hy
  have ht := (P.edge ((edge_rev _ _ _).mp (p.edge j hj))).resolve_right hy
  rw [show (⟨j.val+1,hj⟩ : Fin 5) = ⟨1+i.val,by omega⟩ from Fin.ext (by dsimp [j]; omega)] at ht
  exact ht

end
end PU2.QR3.G9
