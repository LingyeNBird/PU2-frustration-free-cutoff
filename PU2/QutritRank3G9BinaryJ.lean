module

public import PU2.QutritRank3G9ShiftDrop

@[expose] public section


/-!
# The common binary relation

A relation killed on the right by the branching vertex is also killed
on the left, by the loop test. A product gives a binary zero word.
Otherwise its two independent rows give a change of coordinates on
the letter plane, with the twisted interchange identity.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {J : Pair}

structure Duo (a x y : V) : Prop where
  na : a ≠ 0
  first : ev x a = 0
  second : ev y a = 0
  indep : LinearIndependent ℂ ![x,y]

lemma duo_exists (ha : a ≠ 0) : ∃ x y, Duo a x y := by
  obtain ⟨x,y,hx,hy,hi⟩ := two_of_rank (plane_dim ha).ge
  exact ⟨x,y,ha,(ev_comm _ _).trans (LinearMap.mem_ker.mp hx),
    (ev_comm _ _).trans (LinearMap.mem_ker.mp hy),hi⟩

namespace Duo
variable (D : Duo a x y)
include D

lemma nx : x ≠ 0 := pairLI_left_ne D.indep
lemma ny : y ≠ 0 := pairLI_right_ne D.indep
lemma flip : Duo a y x := ⟨D.na,D.second,D.first,pairLI_flip D.indep⟩

lemma expand (ht : ev t a = 0) : ∃ c d : ℂ, t = c • x + d • y :=
  mix_of_mem D.indep (plane_dim D.na)
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans D.first))
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans D.second))
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans ht))

lemma frame (hz : ev z a ≠ 0) : LinearIndependent ℂ ![x,y,z] :=
  third_outside D.indep (S := LinearMap.ker (ev a))
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans D.first))
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans D.second))
    (fun he => hz ((ev_comm _ _).trans (LinearMap.mem_ker.mp he)))

lemma collapse (hu : ev x u = 0) (hv : ev y u = 0) : u ∈ ray a :=
  two_cuts_line D.na D.first D.second D.indep hu hv

lemma words {A : Word h} (ha : A ∈ letters h a) :
    ∃ c d : ℂ, A = c • symb h x + d • symb h y := by
  obtain ⟨w,hw,rfl⟩ := from_letters ha
  obtain ⟨c,d,rfl⟩ := D.expand hw
  exact ⟨c,d,by rw [map_add,map_smul,map_smul]⟩

lemma split (H : Incident h a J) (hl : lastEval a J = 0) :
    ∃ u v, ev u a = 0 ∧ ev v a = 0 ∧ J = tensorVecQ x u + tensorVecQ y v := by
  obtain ⟨u,v,he⟩ := decompose_cols D.indep (plane_dim D.na)
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans D.first))
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans D.second))
    (M := J) (fun j => LinearMap.mem_ker.mpr (congrFun H.kill j))
  rw [he,map_add,lastEval_tensor,lastEval_tensor,ev_comm a,ev_comm a] at hl
  obtain ⟨h₁,h₂⟩ := LinearIndependent.pair_iff.mp D.indep _ _ hl
  exact ⟨u,v,h₁,h₂,he⟩

end Duo

lemma Fan.common (A : Fan h a) (hp : HasPred h a) :
    ∃ J, Incident h a J ∧ lastEval a J = 0 := by
  obtain ⟨J,hJ,hn,he⟩ := A.base.pred_iff.mp hp
  refine ⟨J,⟨hJ,hn,?_⟩,he⟩
  have hu : firstEval a J ∈ perp (succ h a) := by
    rw [← outgoing_range]
    exact ⟨⟨J,hJ⟩,rfl⟩
  have ht := perp_rank (succ h a)
  rw [A.rank] at ht
  by_contra hf
  have hr : Module.finrank ℂ (perp (succ h a)) ≤ 1 := by omega
  have hk := line_rank hr hf hu
  have ha : a ∈ perp (perp (succ h a)) := by
    rw [hk]
    apply mem_perp.mpr
    rintro w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,← ev_swap_pair,he,map_zero,smul_zero]
  rw [perp_perp] at ha
  exact no_loop A.base.finite A.nz ha

lemma pair_word (hr : tensorVecQ x u - tensorVecQ y v ∈ rowSpaceQ h) :
    symb h x * symb h u = symb h y * symb h v := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have he := (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp (gen_pair h φ) _ hr
  rwa [sub_dotProduct,← val₂_sum,← val₂_sum,factors_eval,factors_eval,← map_sub] at he

lemma product_word (P : Factor h x y) : symb h x * symb h y = 0 :=
  mul_zero_of_vanish P.vanish

lemma product_of_word (he : symb h x * symb h y = 0) : tensorVecQ x y ∈ rowSpaceQ h := by
  rw [factor_iff]
  intro M hm
  rw [← asPair_range] at hm
  obtain ⟨Φ,rfl⟩ := hm
  have hh := congrArg (coeffAt (singleton h 2 Φ) 0 ![])
    (show gen h x * gen h y = 0 from he)
  rw [coeff_pair,map_zero,singleton_at] at hh
  rw [ev_swap_pair]
  have ht : firstPair Φ.val (![] : Fin 0 → Fin 3) = asPair h Φ := by
    funext p
    change Φ.val (Fin.cons p.1 (Fin.cons p.2 ![])) = Φ.val ![p.1,p.2]
    apply congrArg Φ.val
    funext i
    fin_cases i <;> rfl
  rw [ht] at hh
  exact hh

structure Turn (h : TwoQuditOp 3) (a : V) where
  na : a ≠ 0
  σ : V ≃ₗ[ℂ] V
  plane : ∀ x, ev (σ x) a = 0 ↔ ev x a = 0
  row : ∀ x y, ev x a = 0 → ev y a = 0 →
    tensorVecQ x (σ y) - tensorVecQ y (σ x) ∈ rowSpaceQ h

namespace Turn
variable (T : Turn h a)

lemma binary (hx : ev x a = 0) : ev (T.σ x) a = 0 := (T.plane x).mpr hx

lemma back (hx : ev x a = 0) : ev (T.σ.symm x) a = 0 := by
  rw [← T.plane,T.σ.apply_symm_apply]
  exact hx

lemma swap (hx : ev x a = 0) (hy : ev y a = 0) :
    symb h x * symb h (T.σ y) = symb h y * symb h (T.σ x) :=
  pair_word (T.row _ _ hx hy)

lemma move (hx : ev x a = 0) (hy : ev y a = 0) :
    symb h x * symb h y = symb h (T.σ.symm y) * symb h (T.σ x) := by
  simpa only [T.σ.apply_symm_apply] using T.swap hx (T.back hy)

lemma duo (D : Duo a x y) : Duo a (T.σ x) (T.σ y) := by
  refine ⟨T.na,T.binary D.first,T.binary D.second,li_of_not_smul ?_ ?_⟩
  · exact fun he => D.nx (T.σ.map_eq_zero_iff.mp he)
  intro c he
  rw [← map_smul] at he
  exact pairLI_smul D.indep (T.σ.injective he)

end Turn

lemma turn_of_pair (D : Duo a x y) (E : Duo a u v)
    (hr : tensorVecQ x v - tensorVecQ y u ∈ rowSpaceQ h) : Nonempty (Turn h a) := by
  obtain ⟨z,hz⟩ := ev_surjective D.na 1
  have hza : ev z a ≠ 0 := by rw [ev_comm,hz]; exact one_ne_zero
  let e : Frame := ⟨x,y,z,D.frame hza⟩
  let f : Frame := ⟨u,v,z,E.frame hza⟩
  let σ := e.change f
  have hx : σ x = u := Frame.change_a _ _
  have hy : σ y = v := Frame.change_b _ _
  have hz' : σ z = z := Frame.change_c _ _
  refine ⟨D.na,σ,?_,?_⟩
  · intro w
    obtain ⟨r,s,t,he⟩ := e.expansion w
    change w = r • x + s • y + t • z at he
    rw [he,map_add,map_add,map_smul,map_smul,map_smul,hx,hy,hz',ev_comm,ev_comm _ a]
    simp only [map_add,map_smul,ev_comm a x,ev_comm a y,ev_comm a u,ev_comm a v,
      D.first,D.second,E.first,E.second]
  intro p q hp hq
  obtain ⟨r,s,rfl⟩ := D.expand hp
  obtain ⟨t,l,rfl⟩ := D.expand hq
  have he := (rowSpaceQ h).smul_mem (r*l-s*t) hr
  convert he using 1
  simp only [map_add,map_smul,hx,hy,tensor_add_left,tensor_add_right,tensor_scale_left,
    tensor_scale_right]
  module

lemma turn_of_common (ha : a ≠ 0) (H : Incident h a J) (hl : lastEval a J = 0)
    (hn : Nonproduct J) : Nonempty (Turn h a) := by
  obtain ⟨x,y,D⟩ := duo_exists ha
  obtain ⟨u,v,hu,hv,he⟩ := D.split H hl
  have hnv : v ≠ 0 := by
    intro hz
    exact hn ⟨x,u,by rw [he,hz,tensor_zero_r,add_zero]⟩
  have hi : LinearIndependent ℂ ![-v,u] := by
    apply li_of_not_smul (neg_ne_zero.mpr hnv)
    intro c hc
    apply hn
    refine ⟨(-c) • x + y,v,?_⟩
    rw [he,← hc,smul_neg,tensor_neg_right,tensor_add_left,tensor_scale_left,tensor_scale_right,
      neg_smul]
  have hv' : ev (-v) a = 0 := by rw [ev_comm,map_neg,ev_comm,hv,neg_zero]
  apply turn_of_pair D (show Duo a (-v) u from ⟨ha,hv',hu,hi⟩)
  rw [tensor_neg_right,sub_neg_eq_add,← he]
  exact H.mem

/-- Only a binary product or an invertible binary row can occur. -/
theorem Fan.binary_cases (A : Fan h a) (F : Nine h) (hp : HasPred h a) :
    (∃ x y, Duo a x y ∧ Factor h x y) ∨ Nonempty (Turn h a) := by
  obtain ⟨J,H,hl⟩ := A.common hp
  by_cases hn : Nonproduct J
  · exact Or.inr (turn_of_common A.nz H hl hn)
  obtain ⟨x,y,rfl⟩ := not_not.mp hn
  have P : Factor h x y := ⟨A.base,fun he => H.nz (by rw [he,tensor_zero_l]),
    fun he => H.nz (by rw [he,tensor_zero_r]),H.mem⟩
  have hh := H.kill
  rw [firstEval_tensor,smul_eq_zero] at hh
  rw [lastEval_tensor,smul_eq_zero] at hl
  exact Or.inl ⟨x,y,⟨A.nz,(ev_comm _ _).trans (hh.resolve_right P.right),
    (ev_comm _ _).trans (hl.resolve_right P.left),
    li_of_ne_ray P.left P.right (P.distinct F.cubic)⟩,P⟩

end
end PU2.QR3.G9
