module

public import PU2.QutritRank3G10PlateauTests

@[expose] public section


/-!
# Triangular states and diagonal paths

One product column fixes a first pair of basis vectors. With active
states these extend to two bases with nonzero diagonal letters.
Predecessor uniqueness propagates triangularity backwards and bounds
even the unknown preceding state dimension by two. Both diagonal
letters then have actual predecessor paths.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
open Module
namespace Band
variable {P : Band E F} {Q : Band F G} {a : E} {b : F} {c : G}

structure Tri (P : Band E F) (D : Duo E) (L : Duo F) (x y : V) : Prop where
  first : P.Pure L.a x D.a
  snd : P.col D.g L.b = y
  ny : y ≠ 0

variable {D : Duo E} {L : Duo F} {K : Duo G}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma second_ne (ha : P.Active) (D : Duo E) (L : Duo F) (he : P.Pure L.a x D.a) :
    P.col D.g L.b ≠ 0 := by
  intro hz
  have hh : D.g = 0 := by
    apply ha
    intro i b
    have hb : P.col D.g b = 0 := by
      calc
        _ = P.col D.g (L.f b • L.a + L.g b • L.b) := by rw [L.expand]
        _ = 0 := by rw [map_add,map_smul,map_smul,hz,he.col_eq,D.ga,zero_smul,smul_zero,smul_zero,add_zero]
    exact congrFun hb i
  exact zero_ne_one ((DFunLike.congr_fun hh D.b).symm.trans D.gb)

lemma tri_of_thin (ha : P.Active) (he : finrank ℂ E = 2) (hf : finrank ℂ F = 2)
    (ht : P.Thin) : ∃ D L x y, P.Tri D L x y := by
  obtain ⟨b,x,a,hx⟩ := ht
  obtain ⟨D,rfl⟩ := Duo.of_first he hx.1
  obtain ⟨L,rfl⟩ := Duo.of_first hf hx.nz
  exact ⟨D,L,x,_,hx,rfl,second_ne ha D L hx⟩

namespace Tri

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma nx (H : P.Tri D L x y) : x ≠ 0 := H.first.2.1

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma first_col (H : P.Tri D L x y) : P.col D.f L.a = x := by
  rw [H.first.col_eq,D.fa,one_smul]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma zero (H : P.Tri D L x y) : P.col D.g L.a = 0 := by
  rw [H.first.col_eq,D.ga,zero_smul]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma last_row (H : P.Tri D L x y) (b : F) : P.col D.g b = L.g b • y := by
  calc
    _ = P.col D.g (L.f b • L.a + L.g b • L.b) := by rw [L.expand]
    _ = _ := by rw [map_add,map_smul,map_smul,H.zero,H.snd,smul_zero,zero_add]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma invertible (H : P.Tri D L x y) (hx : ev z x ≠ 0) (hy : ev z y ≠ 0) :
    Function.Injective (P.eval z) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hg := congrArg D.g hb
  rw [col_eval,H.last_row,map_smul,smul_eq_mul,map_zero] at hg
  have hh := (mul_eq_zero.mp hg).resolve_right hy
  have ha := L.expand b
  rw [hh,zero_smul,add_zero] at ha
  rw [← ha,map_smul,H.first.eval_eq,smul_smul] at hb
  have hf := (mul_eq_zero.mp ((smul_eq_zero.mp hb).resolve_right D.na)).resolve_right hx
  rw [← ha,hf,zero_smul]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma on_first (H : P.Tri D L x y) (hx : ev z x = 0) :
    ¬ Function.Injective (P.eval z) := by
  intro hi
  apply L.na
  apply hi
  rw [H.first.eval_eq,hx,zero_smul,map_zero]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma on_second (H : P.Tri D L x y) (hy : ev z y = 0) :
    ¬ Function.Injective (P.eval z) := by
  by_cases hh : ev z x = 0
  · exact H.on_first hh
  let b := L.b - (ev z (P.col D.f L.b) / ev z x) • L.a
  have hb : b ≠ 0 := by
    intro he
    have h₀ := congrArg L.g he
    simp [b,L.gb,L.ga] at h₀
  intro hi
  apply hb
  apply hi
  rw [map_zero]
  apply D.ext
  · rw [col_eval,map_zero]
    simp only [b,map_sub,map_smul,H.first_col,smul_eq_mul,div_mul_cancel₀ _ hh,sub_self]
  · rw [col_eval,H.last_row,map_smul,hy,smul_zero,map_zero]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma singular (H : P.Tri D L x y) (hz : ev z x = 0 ∨ ev z y = 0) :
    ¬ Function.Injective (P.eval z) := hz.elim H.on_first H.on_second

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma end_column (H : P.Tri D L x y) (hj : Join h P Q) (c : G) :
    tensorVecQ y (Q.col L.g c) ∈ opKerQ h := by
  have hh := hj.pair L D.g c
  rwa [H.zero,H.snd,tensor_zero_l,zero_add] at hh

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma edges (H : P.Tri D L x y) (J : Q.Tri L K u v) (hj : Join h P Q) :
    tensorVecQ x u ∈ opKerQ h ∧ tensorVecQ y v ∈ opKerQ h := by
  have ha := hj.edge J.first D.f
  have hb := H.end_column hj K.b
  rw [H.first_col] at ha
  rw [J.snd] at hb
  exact ⟨ha,hb⟩

/- A pure first column at the next level determines the preceding
active dimension. This avoids any square-matrix assumption on P. -/
omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma previous_rank (J : Q.Tri L K u v) (hj : Join h P Q) (hp : NoPred h)
    (hd : P.Detect) (ha : P.Active) : finrank ℂ E ≤ 2 := by
  obtain ⟨x,a,hx,_⟩ := propagate hj hp hd J.first
  let S := LinearMap.ker (Dual.eval ℂ E a)
  let T := (P.row L.b).comp S.subtype
  have ht : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    apply ha
    intro i b
    have he : P.col f.val b = 0 := by
      have he' : P.col f.val L.b = 0 := hf
      have h₀ : f.val a = 0 := LinearMap.mem_ker.mp f.property
      calc
        _ = P.col f.val (L.f b • L.a + L.g b • L.b) := by rw [L.expand]
        _ = 0 := by rw [map_add,map_smul,map_smul,he',hx.col_eq,h₀,zero_smul,smul_zero,
                       smul_zero,add_zero]
    exact congrFun he i
  have hl : LinearMap.range T ≤ pred h v := by
    rintro _ ⟨f,rfl⟩
    have he := hj.project L hx (show f.val a = 0 from LinearMap.mem_ker.mp f.property) K.b
    rw [J.snd] at he
    exact he
  have hh := (Submodule.finrank_mono hl).trans (hp v J.ny)
  rw [LinearMap.finrank_range_of_inj ht] at hh
  have hr := LinearMap.finrank_range_add_finrank_ker (Dual.eval ℂ E a)
  have hm := Submodule.finrank_le (LinearMap.range (Dual.eval ℂ E a))
  rw [Subspace.dual_finrank_eq] at hr
  rw [finrank_self] at hm
  unfold S at hh
  omega

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
theorem backward (J : Q.Tri L K u v) (hj : Join h P Q) (hp : NoPred h)
    (hd : P.Detect) (ha : P.Active) (hl : 2 ≤ finrank ℂ E) :
    ∃ D x y, P.Tri D L x y ∧ tensorVecQ x u ∈ opKerQ h ∧ tensorVecQ y v ∈ opKerQ h := by
  have hr := le_antisymm (J.previous_rank hj hp hd ha) hl
  obtain ⟨x,a,hx,_⟩ := propagate hj hp hd J.first
  obtain ⟨D,rfl⟩ := Duo.of_first hr hx.1
  have hh : P.Tri D L x (P.col D.g L.b) := ⟨hx,rfl,second_ne ha D L hx⟩
  exact ⟨_,_,_,hh,hh.edges J hj⟩

end Tri
end Band



end
end G10
end QR3
end PU2
