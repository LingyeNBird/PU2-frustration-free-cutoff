module

public import PU2.QutritRank3G10Transition

@[expose] public section


/-!
# A direct rank argument before a full transition

In a three-dimensional space of rows take a product row (u,0).
Writing the next transition in symmetric coordinates gives u → a,b.
A row (x,u) would force x on the line of u and hence u → c too.
The second coordinates therefore miss u. Put both coordinates in
a plane missing u by one additional equation. The resulting pencil
has another product row, contradicting predecessor uniqueness.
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

namespace Duo

omit [FiniteDimensional ℂ E] in
def dual (D : Duo E) : Duo (Dual ℂ E) where
  a := D.f
  b := D.g
  f := Dual.eval ℂ E D.a
  g := Dual.eval ℂ E D.b
  fa := D.fa
  fb := D.ga
  ga := D.fb
  gb := D.gb
  expand f := by
    apply LinearMap.ext
    intro v
    change f D.a * D.f v + f D.b * D.g v = f v
    calc
      _ = f (D.f v • D.a + D.g v • D.b) := by
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (f _),mul_comm (f _)]
      _ = _ := by rw [D.expand]

lemma with_f (hr : finrank ℂ E = 2) {f : Dual ℂ E} (hf : f ≠ 0) :
    ∃ D : Duo E, D.f = f := by
  obtain ⟨D,rfl⟩ := Duo.of_first (show finrank ℂ (Dual ℂ E) = 2 from
    by rw [Subspace.dual_finrank_eq,hr]) hf
  obtain ⟨a,ha⟩ := (evalEquiv ℂ E).surjective D.f
  obtain ⟨b,hb⟩ := (evalEquiv ℂ E).surjective D.g
  have h₁ (g : Dual ℂ E) : g a = D.f g := DFunLike.congr_fun ha g
  have h₂ (g : Dual ℂ E) : g b = D.g g := DFunLike.congr_fun hb g
  refine ⟨⟨a,b,D.a,D.b,(h₁ _).trans D.fa,(h₂ _).trans D.ga,
    (h₁ _).trans D.fb,(h₂ _).trans D.gb,?_⟩,rfl⟩
  intro v
  apply dual_detect
  intro g
  rw [map_add,map_smul,map_smul,h₁,h₂,smul_eq_mul,smul_eq_mul,
    mul_comm (D.a _),mul_comm (D.b _)]
  exact DFunLike.congr_fun (D.expand g) v

end Duo

lemma plane_missing {S : Submodule ℂ V} (hx : x ∉ S) :
    ∃ z, z ≠ 0 ∧ ev z x ≠ 0 ∧ S ≤ LinearMap.ker (ev z) := by
  have hn : x ∉ perp (perp S) := by rwa [perp_perp]
  rw [mem_perp] at hn
  push Not at hn
  obtain ⟨z,hz,he⟩ := hn
  rw [ev_comm] at he
  exact ⟨z,Pencil.nonzero_ev he,he,fun _ hv => LinearMap.mem_ker.mpr (mem_perp.mp hz _ hv)⟩

namespace Band
variable {P : Band E F} {Q : Band F G} {D : Duo F} {L : Duo G} {e : Frame}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma Join.rows (H : Join h P Q) (hq : Q.Sym D L e) (f : Dual ℂ E) :
    tensorVecQ (P.col f D.a) e.a + tensorVecQ (P.col f D.b) e.b ∈ opKerQ h ∧
    tensorVecQ (P.col f D.a) e.b + tensorVecQ (P.col f D.b) e.c ∈ opKerQ h := by
  have ha := H.pair D f L.a
  have hb := H.pair D f L.b
  rw [hq.1,hq.2.1] at ha
  rw [hq.2.2.1,hq.2.2.2] at hb
  exact ⟨ha,hb⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma Join.before_full (H : Join h P Q) (hq : Q.Sym D L e) (hp : NoPred h)
    (A : FinCase h) (hx : x ≠ 0) (ha : e.a ∈ succ h x) (hb : e.b ∈ succ h x) :
    x ∉ LinearMap.range (P.row D.b) := by
  rintro ⟨f,hf⟩
  change P.col f D.b = x at hf
  obtain ⟨h₁,h₂⟩ := H.rows hq f
  rw [hf] at h₁ h₂
  have hu : P.col f D.a ∈ pred h e.a := ((opKerQ h).add_mem_iff_left hb).mp h₁
  rw [line_rank (hp _ e.na) hx ha] at hu
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hu
  rw [← hc,tensor_scale_left] at h₂
  have hd : e.c ∈ succ h x := ((opKerQ h).add_mem_iff_right
    ((opKerQ h).smul_mem c hb)).mp h₂
  obtain ⟨a,b,d,he⟩ := e.expansion x
  have ht := (succ h x).add_mem ((succ h x).add_mem
    ((succ h x).smul_mem a ha) ((succ h x).smul_mem b hb)) ((succ h x).smul_mem d hd)
  rw [← he] at ht
  exact no_loop A.finite hx ht


omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma Join.forced_branch {B : Duo E} (H : Join h P Q) (hq : Q.Sym D L e) (T : P.Tri B D u v) :
    Branches h v := by
  have h₁ := T.end_column H L.a
  have h₂ := T.end_column H L.b
  rw [hq.2.1] at h₁
  rw [hq.2.2.2] at h₂
  have he : Submodule.span ℂ (Set.range ![e.b,e.c]) ≤ succ h v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact h₁
    exact h₂
  have hl := Submodule.finrank_mono he
  rwa [finrank_span_eq_card e.bc,Fintype.card_fin] at hl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma Join.other (H : Join h P Q) (hq : Q.Sym D L e) (hp : NoPred h)
    (hx : x ≠ 0) (ha : e.a ∈ succ h x) (hb : e.b ∈ succ h x)
    {f : Dual ℂ E} {l : Dual ℂ F} (hf : P.flip.Pure f v l)
    (he : ev z (P.col f D.a) = 0) (he' : ev z (P.col f D.b) = 0) : ev z x = 0 := by
  have h₁ : P.col f D.a = l D.a • v := hf.col_eq D.dual.f
  have h₂ : P.col f D.b = l D.b • v := hf.col_eq D.dual.g
  have hne (ha' : l D.a = 0) (hb' : l D.b = 0) : False :=
    hf.1 (D.dual.ext (ha'.trans (map_zero _).symm) (hb'.trans (map_zero _).symm))
  have hw : l D.a • e.a + l D.b • e.b ≠ 0 := fun h₀ =>
    (LinearIndependent.pair_iff.mp e.ab _ _ h₀).elim hne
  have hh := (H.rows hq f).1
  rw [h₁,h₂,tensor_scale_left,tensor_scale_left,← tensor_scale_right,← tensor_scale_right,
    ← tensor_add_right] at hh
  have hr := ray_pred hp hf.2.1 hw hx hh
    ((succ h x).add_mem ((succ h x).smul_mem _ ha) ((succ h x).smul_mem _ hb))
  rw [h₁,map_smul,smul_eq_zero] at he
  rw [h₂,map_smul,smul_eq_zero] at he'
  obtain ⟨c,hc⟩ := scalar_of_ray hr
  have hv : ev z v = 0 := Classical.byContradiction fun hn =>
    hne (he.resolve_right hn) (he'.resolve_right hn)
  rw [← hc,map_smul,hv,smul_zero]

/-- A full final transition has at most two independent incoming
rows. This proof also works at a multiple root of the incidence cubic. -/
theorem Join.full_previous (H : Join h P Q) (hp : NoPred h) (A : FinCase h)
    (ha : P.Active) (hq : Q.Detect) (hm : finrank ℂ F = 2) (hl : finrank ℂ G = 2)
    (hn : ¬ Q.Thin) : finrank ℂ E ≤ 2 := by
  by_contra! hbig
  have he : 3 ≤ finrank ℂ (Dual ℂ E) := by rw [Subspace.dual_finrank_eq]; omega
  obtain ⟨f,x,l,hf⟩ := ha.flip_detect.pure_of_three (by rw [Subspace.dual_finrank_eq,hm]) he
  obtain ⟨D,rfl⟩ := Duo.with_f hm hf.1
  obtain ⟨L,e,hq'⟩ := hq.full_frame D hn hl
  have h₁ : P.col f D.a = x := by
    have ht : P.col f D.a = D.f D.a • x := hf.col_eq D.dual.f
    rwa [D.fa,one_smul] at ht
  have h₂ : P.col f D.b = 0 := by
    have ht : P.col f D.b = D.f D.b • x := hf.col_eq D.dual.g
    rwa [D.fb,zero_smul] at ht
  obtain ⟨ha',hb'⟩ := H.rows hq' f
  rw [h₁,h₂,tensor_zero_l,add_zero] at ha' hb'
  obtain ⟨z,hz,hzx,hz'⟩ := plane_missing (H.before_full hq' hp A hf.2.1 ha' hb')
  let L' := (ev z).comp (P.row D.a)
  have ht : 2 ≤ finrank ℂ (LinearMap.ker L') := by
    have h₃ := LinearMap.finrank_range_add_finrank_ker L'
    have h₄ := Submodule.finrank_le (LinearMap.range L')
    rw [finrank_self] at h₄
    omega
  obtain ⟨g,hg,v,w,hw⟩ := ha.flip_detect.pure_in_plane D.dual (plane_dim hz) ht
    (fun _ h => h) (fun t _ => hz' (LinearMap.mem_range_self _ t))
  exact hzx (H.other hq' hp hf.2.1 ha' hb' hw hg (hz' (LinearMap.mem_range_self _ g)))

end Band

end
end G10
end QR3
end PU2
