module

public import PU2.QutritRank3G10TransitionSpace

@[expose] public section


/-!
# Two-state columns and their singular directions

Two coordinates identify a column in a two-state target with a pair
of physical vectors. The free-row result of the rank-four proof
bounds a subspace having no product column by two. In the extremal
case its two pairs can be put in the consecutive-row normal form.
The same idea forces a product on restricting both coordinates to a
physical plane.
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

def coords (P : Band E F) (D : Duo E) : F →ₗ[ℂ] V × V :=
  (P.col D.f).prod (P.col D.g)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma coords_eq (P : Band E F) (D : Duo E) (b : F) :
    P.coords D b = (P.col D.f b,P.col D.g b) := rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Detect.coord_inj (H : P.Detect) (D : Duo E) : Function.Injective (P.coords D) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  apply H
  intro i
  apply D.ext
  · rw [map_zero]
    exact congrFun (congrArg Prod.fst hb) i
  · rw [map_zero]
    exact congrFun (congrArg Prod.snd hb) i

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma in_basis (P : Band E F) (D : Duo E) (b : F) (i : Fin 3) :
    P.s i b = P.col D.f b i • D.a + P.col D.g b i • D.b :=
  (D.expand _).symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma row_eq (P : Band E F) (D : Duo E) (f : Dual ℂ E) (b : F) :
    P.col f b = f D.a • P.col D.f b + f D.b • P.col D.g b := by
  funext i
  change f (P.s i b) = f D.a * P.col D.f b i + f D.b * P.col D.g b i
  rw [P.in_basis D,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Detect.pure_ker (H : P.Detect) (D : Duo E) (hb : b ≠ 0)
    (hz : P.col D.g b = 0) : P.Pure b (P.col D.f b) D.a := by
  refine ⟨D.na,?_,fun i => ?_⟩
  · intro hh
    exact hb ((injective_iff_map_eq_zero _).mp (H.coord_inj D) b (Prod.ext hh hz))
  · rw [P.in_basis D,hz,Pi.zero_apply,zero_smul,add_zero]

omit [FiniteDimensional ℂ F] in
lemma Detect.dep (H : P.Detect) (D : Duo E) (hb : b ≠ 0)
    (he : ¬ LinearIndependent ℂ ![P.col D.f b,P.col D.g b]) :
    ∃ v a, P.Pure b v a := by
  by_cases hx : P.col D.f b = 0
  · have hy : P.col D.g b ≠ 0 :=
      fun hh => hb ((injective_iff_map_eq_zero _).mp (H.coord_inj D) b (Prod.ext hx hh))
    exact ⟨_,_,D.nb,hy,fun i => by rw [P.in_basis D,hx,Pi.zero_apply,zero_smul,zero_add]⟩
  obtain ⟨r,hr⟩ := not_forall_not.mp (mt (li_of_not_smul hx) he)
  exact ⟨_,H.pure_of_ray hb hx (fun f => by
    rw [P.row_eq D f b,← hr,smul_smul,← add_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)⟩


omit [FiniteDimensional ℂ F] in
lemma Detect.free (H : P.Detect) (D : Duo E) (hn : ¬ P.Thin) :
    RowFree (LinearMap.range (P.coords D)) := by
  rintro _ ⟨b,rfl⟩ hne
  by_contra he
  obtain ⟨v,a,hh⟩ := H.dep D (b := b) (fun hb => hne (by rw [hb,map_zero])) he
  exact hn ⟨_,_,_,hh⟩

omit [FiniteDimensional ℂ F] in
lemma Detect.pure_of_three (H : P.Detect) (hr : finrank ℂ E = 2) (hd : 3 ≤ finrank ℂ F) :
    P.Thin := by
  obtain ⟨D⟩ := Duo.exists_of_rank hr
  by_contra hn
  have he := LinearMap.finrank_range_of_inj (H.coord_inj D)
  exact (by decide : ¬ 3 ≤ 2) ((hd.trans he.ge).trans_eq ((H.free D hn).rank_two (by omega)))

omit [FiniteDimensional ℂ F] in
/-- On any subspace of dimension at least two whose two coordinates
lie in one physical plane there is a nonzero product column. -/
theorem Detect.pure_in_plane (H : P.Detect) (D : Duo E) {S : Submodule ℂ V}
    (hs : finrank ℂ S = 2) {T : Submodule ℂ F} (ht : 2 ≤ finrank ℂ T)
    (hf : ∀ b ∈ T, P.col D.f b ∈ S) (hg : ∀ b ∈ T, P.col D.g b ∈ S) :
    ∃ b ∈ T, ∃ v a, P.Pure b v a := by
  by_contra! hn
  let R := T.map (P.coords D)
  have hr : 2 ≤ finrank ℂ R :=
    ht.trans_eq (T.equivMapOfInjective _ (H.coord_inj D)).finrank_eq
  have hR : RowFree R := by
    rintro _ ⟨b,hb,rfl⟩ hh
    by_contra he
    obtain ⟨v,a,h₁⟩ := H.dep D (b := b) (fun h => hh (by rw [h,map_zero])) he
    exact hn b hb v a h₁
  have hl : LinearMap.range (RowFree.left R) = S := by
    apply Submodule.eq_of_le_of_finrank_eq _ ((hR.left_rank hr).trans hs.symm)
    rintro _ ⟨⟨_,b,hb,rfl⟩,rfl⟩
    exact hf _ hb
  apply hR.not_same (by omega)
  rw [hl]
  rintro _ ⟨⟨_,b,hb,rfl⟩,rfl⟩
  exact hg _ hb

def Sym (P : Band E F) (D : Duo E) (L : Duo F) (e : Frame) : Prop :=
  P.col D.f L.a = e.a ∧ P.col D.g L.a = e.b ∧
  P.col D.f L.b = e.b ∧ P.col D.g L.b = e.c

theorem Detect.full_frame (H : P.Detect) (D : Duo E) (hn : ¬ P.Thin)
    (hd : finrank ℂ F = 2) : ∃ (L : Duo F) (e : Frame), P.Sym D L e := by
  have hr := (LinearMap.finrank_range_of_inj (H.coord_inj D)).trans hd
  obtain ⟨e,⟨x,hx⟩,⟨y,hy⟩⟩ := (H.free D hn).normal_basis hr.ge
  have hi : LinearIndependent ℂ ![x,y] := by
    apply LinearIndependent.pair_iff.mpr
    intro r s he
    apply LinearIndependent.pair_iff.mp (frame_pairs_li e)
    rw [← hx,← hy,← map_smul,← map_smul,← map_add,he,map_zero]
  obtain ⟨L,ha,hb⟩ := Duo.of_pair hd hi
  exact ⟨L,e,by rw [ha]; exact congrArg Prod.fst hx,
    by rw [ha]; exact congrArg Prod.snd hx,by rw [hb]; exact congrArg Prod.fst hy,
    by rw [hb]; exact congrArg Prod.snd hy⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Pure.coords_eq (H : P.Pure b v a) (D : Duo E) :
    P.coords D b = (D.f a • v,D.g a • v) :=
  Prod.ext (H.col_eq _) (H.col_eq _)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma eval_expand (P : Band E F) (D : Duo E) (r : V) (b : F) :
    P.eval r b = ev r (P.col D.f b) • D.a + ev r (P.col D.g b) • D.b := by
  rw [← col_eval,← col_eval,D.expand]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Sym.contractions {D : Duo E} {L : Duo F} {e : Frame} (H : P.Sym D L e) (r : V) :
    P.eval r L.a = ev r e.a • D.a + ev r e.b • D.b ∧
    P.eval r L.b = ev r e.b • D.a + ev r e.c • D.b :=
  ⟨by rw [P.eval_expand D,H.1,H.2.1],by rw [P.eval_expand D,H.2.2.1,H.2.2.2]⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Sym.eq {D : Duo E} {L : Duo F} {e : Frame} (H : P.Sym D L e)
    (f : Dual ℂ E) (b : F) :
    P.col f b = L.f b • (f D.a • e.a + f D.b • e.b) +
      L.g b • (f D.a • e.b + f D.b • e.c) := by
  calc
    _ = P.col f (L.f b • L.a + L.g b • L.b) := by rw [L.expand]
    _ = _ := by rw [map_add,map_smul,map_smul,P.row_eq D f L.a,P.row_eq D f L.b,
      H.1,H.2.1,H.2.2.1,H.2.2.2]

end Band

end
end G10
end QR3
end PU2
