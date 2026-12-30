module

public import PU2.QutritRank3G9ProductCut

@[expose] public section


/-!
# The residual conic with branching allowed at the opposite end

The two relations annihilated on the left by a branching source a
cut out a smooth conic if their pencil has no products. It contains
every target reached from a different source. Conversely every point
of the conic supplies a relation whose left and right kernels contain
the branch and this point. No uniqueness on the incoming side is
needed. The plane of successors at a itself meets the conic, so the
conic cannot consist entirely of sources in a finite system.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

open MvPolynomial Forms

structure Fan (h : TwoQuditOp 3) (a : V) : Prop where
  base : FinCase h
  nz : a ≠ 0
  rank : Module.finrank ℂ (succ h a) = 2

lemma fan_of (F : FinCase h) (ha : a ≠ 0) (hb : Branches h a) : Fan h a :=
  ⟨F,ha,le_antisymm (succ_lt_top F.finite ha) hb⟩

lemma Fan.eqn (A : Fan h a) : ∃ z, z ≠ 0 ∧ succ h a = LinearMap.ker (ev z) :=
  (Plane.mk _ A.rank).equation

lemma Fan.source (A : Fan h a) : HasSucc h a := by
  obtain ⟨v,hv,hn⟩ := (Plane.mk _ A.rank).exists_point
  exact ⟨v,hn,hv⟩

lemma Fan.other (A : Fan h a) (hb : b ≠ 0) :
    ∃ v, v ≠ 0 ∧ ray v ≠ ray b ∧ tensorVecQ a v ∈ opKerQ h := by
  obtain ⟨v,hv,hi⟩ := second_of_two A.rank.ge hb
  exact ⟨v,pairLI_right_ne hi,(ne_ray_of_li hi).symm,hv⟩

/-- A conic of targets and a specified pair of kernels for each point. -/
structure Arc (h : TwoQuditOp 3) (a : V) (q : Pol) : Prop where
  fan : Fan h a
  smooth : Conic q
  land : ∀ {u v : V}, u ≠ 0 → ray u ≠ ray a → tensorVecQ u v ∈ opKerQ h → eval v q = 0
  kernel : ∀ {v : V}, eval v q = 0 → ∃ J, Incident h a J ∧ lastEval v J = 0

variable {q r : Pol} {e : Frame}

lemma symm_null {c d f : ℂ} (hz : c*f - d*d = 0) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s*c + t*d = 0 ∧ s*d + t*f = 0 := by
  by_cases hc : c = 0
  · have hd : d = 0 := by
      rw [hc,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero,or_self] at hz
      exact hz
    exact ⟨1,0,Or.inl one_ne_zero,by rw [hc,hd]; ring,by rw [hd]; ring⟩
  exact ⟨-d,c,Or.inr hc,by ring,by linear_combination hz⟩

lemma symm_incident (hi : LinearIndependent ℂ ![x,y]) (hxa : ev x a = 0)
    (hya : ev y a = 0) (h₁ : tensorVecQ x e.a + tensorVecQ y e.b ∈ rowSpaceQ h)
    (h₂ : tensorVecQ x e.b + tensorVecQ y e.c ∈ rowSpaceQ h)
    (hv : eval v (FrameQuad.form e) = 0) : ∃ J, Incident h a J ∧ lastEval v J = 0 := by
  rw [FrameQuad.value] at hv
  obtain ⟨s,t,hn,hc,hf⟩ := symm_null hv
  let R := tensorVecQ x e.a + tensorVecQ y e.b
  let S := tensorVecQ x e.b + tensorVecQ y e.c
  refine ⟨s • R + t • S,⟨(rowSpaceQ h).add_mem ((rowSpaceQ h).smul_mem s h₁)
    ((rowSpaceQ h).smul_mem t h₂),?_,?_⟩,?_⟩
  · intro hz
    obtain ⟨hs,ht⟩ := LinearIndependent.pair_iff.mp (frame_placed_li hi e) s t hz
    exact hn.elim (fun h => h hs) (fun h => h ht)
  · simp only [R,S,map_add,map_smul,firstEval_tensor,ev_comm a,hxa,hya,
      zero_smul,add_zero,smul_zero]
  simp only [R,S,map_add,map_smul,lastEval_tensor,ev_comm v,smul_add,smul_smul]
  rw [add_add_add_comm,← add_smul,← add_smul,hc,hf,zero_smul,zero_smul,add_zero]

theorem Fan.arc (A : Fan h a) (he : EmptyPencil (koszulDualOp h) a) :
    ∃ q, Arc h a q := by
  obtain ⟨x,y,hx,hy,hi⟩ := two_of_rank (plane_dim A.nz).ge
  have hx' := LinearMap.mem_ker.mp hx
  have hy' := LinearMap.mem_ker.mp hy
  have hr := row_pencil_rank (h := koszulDualOp h) A.nz hi hx' hy'
  rw [A.base.dual_restriction,A.rank] at hr
  obtain ⟨e,h₁,h₂⟩ := (rows_of_empty he hi).normal_basis hr.ge
  have aux (M : Pair) (hm : M ∈ pencil (koszulDualOp h) a) : M ∈ rowSpaceQ h := by
    rw [← opKerQ_koszulDualOp]
    exact ((pencil_iff _ _ _).mp hm).1
  have hxa := (ev_comm _ _).trans hx'
  have hya := (ev_comm _ _).trans hy'
  refine ⟨_,A,FrameQuad.conic e,?_,fun hv =>
    symm_incident hi hxa hya (aux _ h₁) (aux _ h₂) hv⟩
  intro u v hu ha hk
  have ho : ev x u ≠ 0 ∨ ev y u ≠ 0 := by
    by_contra! hh
    exact ha (ray_of_mem hu (two_cuts_line A.nz hxa hya hi hh.1 hh.2))
  rw [mem_opKerQ_iff_forall_rowSpaceQ] at hk
  have h₃ := hk (tensorVecQ x e.a + tensorVecQ y e.b) (aux _ h₁)
  have h₄ := hk (tensorVecQ x e.b + tensorVecQ y e.c) (aux _ h₂)
  simp only [add_dotProduct,product_eval] at h₃ h₄
  rw [FrameQuad.value]
  rcases ho with hxu | hyu
  · apply (mul_eq_zero.mp (show ev x u * _ = 0 from ?_)).resolve_left hxu
    linear_combination ev e.c v * h₃ - ev e.b v * h₄
  · apply (mul_eq_zero.mp (show ev y u * _ = 0 from ?_)).resolve_left hyu
    linear_combination ev e.a v * h₄ - ev e.b v * h₃

namespace Arc

lemma target (C : Arc h a q) (hv : eval v q = 0) : HasPred h v := by
  obtain ⟨J,H,hJ⟩ := C.kernel hv
  exact C.fan.base.pred_iff.mpr ⟨J,H.mem,H.nz,hJ⟩

lemma unique (C : Arc h a q) (hu : u ≠ 0) (hb : Branches h u) : ray u = ray a := by
  by_contra hd
  obtain ⟨z,hz,he⟩ := (fan_of C.fan.base hu hb).eqn
  let P : Plane := ⟨_,plane_dim hz⟩
  apply P.not_few
  apply (C.smooth.2.2 z hz).few.mono
  intro v _ hv
  exact ⟨C.land hu hd ((mem_succ _ _ _).mp (he.symm ▸ (show v ∈ LinearMap.ker (ev z) from hv))),
    LinearMap.mem_ker.mp hv⟩

lemma escape (C : Arc h a q) : ¬ ∀ v, eval v q = 0 → HasSucc h v := by
  intro he
  obtain ⟨z,hz,hs⟩ := C.fan.eqn
  obtain ⟨w,hw,hzw,hq⟩ := quad_plane_zero C.smooth.1 hz
  have hk : tensorVecQ a w ∈ opKerQ h := by rwa [← mem_succ,hs,LinearMap.mem_ker]
  apply C.fan.base.finite
  apply ff_of_closed_vertices {v | v ≠ 0 ∧ eval v q = 0} ⟨w,hw,hq⟩ (fun _ hv => hv.1)
  rintro u ⟨hu,hqu⟩
  by_cases ha : ray u = ray a
  · exact ⟨w,⟨hw,hq⟩,ray_edge hk ha.symm rfl⟩
  obtain ⟨v,hv,hk⟩ := he u hqu
  exact ⟨v,⟨hv,C.land hu ha hk⟩,hk⟩

lemma six (C : Arc h a q) : Bound (fun v => eval v q = 0 ∧ HasSucc h v) 6 := by
  have F := C.fan.base
  have hs := C.smooth.six F.source_degree (fun hf => C.escape
    (fun v hv => (F.source_iff v).mp (hf v hv)))
  exact hs.mono fun v _ hv => ⟨hv.1,(F.source_iff v).mpr hv.2⟩

theorem intersection (C : Arc h a q) (B : Arc (revOp h) b r) :
    Bound (fun v => eval v q = 0 ∧ eval v r = 0) 4 :=
  C.smooth.four B.smooth.1 (fun hh => C.escape
    (fun v hv => (hasPred_rev _ _).mp (B.target (hh v hv))))

lemma other_branch (C : Arc h a q) (B : Fan (revOp h) b) : eval b q = 0 := by
  obtain ⟨u,hu,hd,he⟩ := B.other C.fan.nz
  exact C.land hu hd ((edge_rev _ _ _).mp he)

end Arc

end
end PU2.QR3.G9
