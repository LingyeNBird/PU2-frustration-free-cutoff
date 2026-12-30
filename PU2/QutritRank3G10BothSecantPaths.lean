module

public import PU2.QutritRank3G10BothSecantWitness

@[expose] public section


/-!
# Internal product directions and the first two letters of a last tensor

The branch at e in the reverse orientation is binary. Off the
binary plane there is therefore a unique predecessor whenever
one exists. This suffices for the finite cover of internal edges.
The last tensor with a split head must begin with the two prescribed
letters, and the next letter spans the full successor plane.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Twin
variable {E : Axes z} {a b c p q r i j g s l : ℂ}


lemma det_li (x y u v : V)
    (hd : ev x u * ev y v - ev y u * ev x v ≠ 0) : LinearIndependent ℂ ![x,y] := by
  apply LinearIndependent.pair_iff.mpr
  intro i j he
  have hh (w : V) : i * ev x w + j * ev y w = 0 := by
    rw [ev_comm x,ev_comm y,← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add,
      he,map_zero]
  constructor
  · apply mul_left_cancel₀ hd
    rw [mul_zero]
    linear_combination ev y v * hh u - ev y u * hh v
  apply mul_left_cancel₀ hd
  rw [mul_zero]
  linear_combination ev x u * hh v - ev x v * hh u

lemma XY_li (E : Axes z) (c : ℂ) : LinearIndependent ℂ ![X E c,E.y] := by
  apply det_li _ _ E.b E.a
  simp [read_X,E.xa,E.xb,E.yb,E.ya,E.za,E.zb]

lemma XW_li (E : Axes z) (b c : ℂ) : LinearIndependent ℂ ![X E c,W E b] := by
  apply det_li _ _ E.b E.a
  simp [read_X,read_W,E.xa,E.xb,E.yb,E.ya,E.za,E.zb]

lemma wY_li (E : Axes z) (p : ℂ) : LinearIndependent ℂ ![smallW E p,E.y] := by
  apply det_li _ _ E.d E.a
  simp [read_w,E.xa,E.xd,E.yd,E.ya,E.za,E.zd]

lemma wW_li (E : Axes z) (b : ℂ) (hp : p ≠ 1) :
    LinearIndependent ℂ ![smallW E p,W E b] := by
  apply det_li _ _ E.b E.a
  simp only [read_w,read_W,E.xa,E.xb,E.yb,E.ya,E.za,E.zb]
  intro he
  apply hp
  linear_combination -he

lemma zw_li (E : Axes z) (p : ℂ) : LinearIndependent ℂ ![z,smallW E p] := by
  apply det_li _ _ E.d E.a
  simp [read_w,E.xa,E.xd,E.yd,E.ya,E.za,E.zd]

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma off_four : Bound (fun u => Mid h u ∧ ev z u ≠ 0) 4 := by
  have h₁ := (Bound.intersection (XY_li E c)).union (Bound.intersection (XW_li E b c))
  have h₂ := (Bound.intersection (wY_li E p)).union (Bound.intersection (wW_li E b D.gap))
  apply (h₁.union h₂).mono
  rintro u _ ⟨⟨hs,ht⟩,hz⟩
  rcases D.off_source hz hs with hx|hx
  · exact Or.inl ((D.off_target hz ht).imp (fun he => ⟨hx,he⟩) (fun he => ⟨hx,he⟩))
  exact Or.inr ((D.off_target hz ht).imp (fun he => ⟨hx,he⟩) (fun he => ⟨hx,he⟩))

lemma off_pred (hv : v ≠ 0) (hz : ev z v ≠ 0) : finrank ℂ (pred h v) ≤ 1 := by
  by_contra! ht
  exact hz ((ev_comm _ _).trans (ray_ev_zero (D.unique_pred hv ht).symm E.bz))

lemma toward_off : Bound (Next h fun u => Mid h u ∧ ev z u ≠ 0) 4 := by
  apply D.off_four.transfer (fun v u => tensorVecQ u v ∈ opKerQ h) (fun _ _ hv => hv)
  intro v v' u u' hv _ hu hu' hs _ he he' hr
  have hh : pred h v = ray u := line_rank (D.off_pred hv hs.2) hu he
  symm
  exact ray_of_mem hu' (hh ▸ (show u' ∈ pred h v from ray_edge he' rfl hr.symm))

lemma binary_edge (hv : v ≠ 0) (hz : ev z u = 0) (hz' : ev z v = 0)
    (he : tensorVecQ u v ∈ opKerQ h) : ev E.x u = 0 ∨ ev (smallW E p) u = 0 := by
  obtain ⟨_,h₁,h₂⟩ := (D.edge _ _).mp he
  rw [hz,mul_zero,zero_mul,mul_eq_zero] at h₁
  rw [hz',mul_zero,mul_eq_zero] at h₂
  rcases h₁ with hx|hw
  · exact Or.inl hx
  rcases h₂ with hw'|hy
  · exact Or.inr hw'
  rw [read_W,hz',hy,mul_zero,sub_zero,zero_sub,neg_eq_zero] at hw
  exact (hv (physical_eq E (by rw [hw,map_zero]) (by rw [hy,map_zero])
    (by rw [hz',map_zero]))).elim

lemma binary_sources : Bound (fun u => ev z u = 0 ∧ Next h (fun v => ev z v = 0) u) 2 := by
  apply ((Bound.intersection E.forms.ac).union (Bound.intersection (zw_li E p))).mono
  rintro u _ ⟨hz,v,hv,hz',he⟩
  exact (D.binary_edge hv hz hz' he).imp (fun hh => ⟨hh,hz⟩) (fun hh => ⟨hz,hh⟩)

lemma internal : Bound (MiddleOne h) 10 := by
  apply ((D.off_four.union D.toward_off).union D.binary_sources).mono
  rintro u _ ⟨hm,v,hv,hm',he⟩
  by_cases hz : ev z u = 0
  · by_cases hz' : ev z v = 0
    · exact Or.inr ⟨hz,v,hv,hz',he⟩
    exact Or.inl (Or.inr ⟨v,hv,⟨hm',hz'⟩,he⟩)
  exact Or.inl (Or.inl ⟨hm,hz⟩)

theorem no_long_path : NoPath h 14 := bounded_one D.sq.base D.internal

lemma height : HeightBound h 1 := by
  intro v hv hx ht
  exact D.short (starts_ray E.na (D.unique_branch hv hx) ht)

lemma pred_a : pred h E.a = ray (first E) :=
  line_rank D.law.incoming.rank (first_ne E) D.law.first

lemma first_only : succ h (first E) = ray E.a := by
  have hh : finrank ℂ (succ h (first E)) ≤ 1 := by
    by_contra! he
    exact D.law.incoming.ray_ne D.law.first (D.unique_branch (first_ne E) he)
  exact line_rank hh E.na D.law.first

end Chart

def Begins (x : V) (Φ : GS h (n+1)) (Ψ : GS h n) :=
  ∀ w, cut h n w Φ = ev w x • Ψ

def Ends (x : V) (Φ : GS h (n+1)) (Ψ : GS h n) :=
  ∀ w, rightCut h n w Φ = ev w x • Ψ

def Entire (Φ : GS h (n+1)) := ∀ x, x ≠ 0 → Φ ∉ fiber h (n+1) x

lemma Begins.later {Φ : GS h (n+2)} {Ψ : GS h (n+1)} (hh : Begins x Φ Ψ) (w : V) :
    Begins x (rightCut h (n+1) w Φ) (rightCut h n w Ψ) := by
  intro r
  rw [cuts_commute,hh,map_smul]

lemma Ends.earlier {Φ : GS h (n+2)} {Ψ : GS h (n+1)} (hh : Ends x Φ Ψ) (w : V) :
    Ends x (cut h (n+1) w Φ) (cut h n w Ψ) := by
  intro r
  rw [← cuts_commute,hh,map_smul]

lemma Begins.nzero {Φ : GS h (n+1)} {Ψ : GS h n} (hh : Begins x Φ Ψ)
    (hx : x ≠ 0) (hn : Ψ ≠ 0) : Φ ≠ 0 := by
  obtain ⟨r,hr⟩ := test_one hx
  intro he
  have ht := hh r
  rw [he,map_zero,hr,one_smul] at ht
  exact hn ht.symm

lemma Begins.cancel {Φ Φ' : GS h (n+1)} {Ψ Ψ' : GS h n} (hh : Begins x Φ Ψ)
    (hh' : Begins x Φ' Ψ') (ht : Ψ = Ψ') : Φ = Φ' := by
  apply sub_eq_zero.mp
  apply first_all
  intro r
  rw [map_sub,hh,hh',ht,sub_self]

lemma Begins.fiber_mem {Φ : GS h (n+1)} {Ψ : GS h n} (hh : Begins x Φ Ψ) :
    Φ ∈ fiber h (n+1) x := by
  apply mem_first.mpr
  intro t
  apply Submodule.mem_span_singleton.mpr
  refine ⟨Ψ.val t,?_⟩
  funext i
  have he := congrFun (congrArg Subtype.val (hh (unitV i))) t
  rw [← head_val,head_at] at he
  simp only [QEnd.front,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul] at he
  change Ψ.val t * x i = Φ.val (Fin.cons i t)
  rw [he,mul_comm]
  simp [unitV,ev_apply,Pi.single_apply]



lemma Begins.mirrored {Φ : GS (revOp h) (n+1)} {Ψ : GS (revOp h) n} (hh : Begins x Φ Ψ) :
    Ends x ((mirror h _).symm Φ) ((mirror h _).symm Ψ) := by
  intro r
  apply (mirror h _).injective
  rw [mirror_tail,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hh]

lemma Ends.mirrored {Φ : GS h (n+1)} {Ψ : GS h n} (hh : Ends x Φ Ψ) :
    Begins x (mirror h _ Φ) (mirror h _ Ψ) := by
  intro r
  rw [← mirror_tail,hh,map_smul]

lemma Ends.nzero {Φ : GS h (n+1)} {Ψ : GS h n} (hh : Ends x Φ Ψ)
    (hx : x ≠ 0) (hn : Ψ ≠ 0) : Φ ≠ 0 :=
  (mirror h _).map_ne_zero_iff.mp (hh.mirrored.nzero hx ((mirror h _).map_ne_zero_iff.mpr hn))

lemma Ends.cancel {Φ Φ' : GS h (n+1)} {Ψ Ψ' : GS h n} (hh : Ends x Φ Ψ)
    (hh' : Ends x Φ' Ψ') (ht : Ψ = Ψ') : Φ = Φ' :=
  (mirror h _).injective (hh.mirrored.cancel hh'.mirrored (congrArg _ ht))

lemma no_extension (H : Last h (n+1)) {Φ : GS h (n+1)} (hn : Φ ≠ 0)
    (hf : Φ ∈ fiber h (n+1) x) : ¬ HasPred h x := by
  rintro ⟨v,hv,he⟩
  have hm : Φ ∈ restrictFirst h (n+1) (succ h v) := by
    apply mem_first.mpr
    intro t
    obtain ⟨a,ha⟩ := QFront.fiber_mem.mp hf t
    rw [← ha]
    exact (succ h v).smul_mem a he
  have hh : Begins v (⟨_,prepend_mem hm⟩ : GS h (n+2)) Φ := prepend_cut hm
  exact H.dies ⟨_,fun hz => hh.nzero hv hn (Subtype.ext hz),prepend_mem hm⟩

lemma small_tail (A : FinCase h) (hl : 8 ≤ n+2) {Φ : GS h (n+2)} (hn : Φ ≠ 0)
    (hd : hilb h (n+1) ≤ 2) : finrank ℂ (backs Φ) ≤ 1 := by
  by_contra! he
  have hs : backs Φ = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top]
    exact le_antisymm (Submodule.finrank_le _) (hd.trans he)
  exact nested_small A (by omega) hn (by rw [hs]; exact le_top)
    ((Submodule.finrank_le _).trans hd)

lemma small_head (A : FinCase h) (hl : 8 ≤ n+2) {Φ : GS h (n+2)} (hn : Φ ≠ 0)
    (hd : hilb h (n+1) ≤ 2) : finrank ℂ (fronts Φ) ≤ 1 := by
  have hh := small_tail A.reverse hl ((mirror h _).map_ne_zero_iff.mpr hn)
    ((hilb_reverse h _).le.trans hd)
  have ht : (fronts Φ).map (mirror h (n+1)).toLinearMap ≤ backs (mirror h (n+2) Φ) := by
    rintro _ ⟨_,⟨r,rfl⟩,rfl⟩
    exact ⟨r,(mirror_head Φ r).symm⟩
  rw [((fronts Φ).equivMapOfInjective _ (mirror h (n+1)).injective).finrank_eq]
  exact (Submodule.finrank_mono ht).trans hh

structure LeftPair (E : Axes z) (Φ : GS h (n+3)) (Ψ : GS h (n+2)) (Z : GS h (n+1)) : Prop where
  fst : Begins (first E) Φ Ψ
  snd : Begins E.a Ψ Z
  nz : Z ≠ 0
  plane : cut h n E.y Z = 0
  full : Entire Z

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma initial_split (H : Last h (n+3)) (hl : 14 ≤ n+3) {Φ : GS h (n+3)} (hn : Φ ≠ 0)
    (hd : hilb h (n+2) ≤ 2) : Φ ∈ fiber h (n+3) (first E) := by
  obtain ⟨x,hx,hf⟩ := head_ray hn (small_head D.sq.base (by omega) hn hd)
  rcases head_branch D.height (D.no_long_path.later hl) hn hx hf with hu | ⟨y,hy,hxy,hb⟩
  · have he := ray_edge D.law.first rfl (D.unique_branch hx hu).symm
    exact (no_extension H hn hf ⟨_,first_ne E,he⟩).elim
  have he := ray_edge hxy rfl (D.unique_branch hy hb)
  have hr := D.law.incoming.unique (first_ne E) D.law.first hx he
  rwa [fiber,← hr]

lemma rest_full (hl : 14 ≤ n+3) {Z : GS h (n+1)} (hn : Z ≠ 0)
    (hm : Z ∈ restrictFirst h (n+1) (succ h E.a)) : Entire Z := by
  intro x hx hf
  have he := first_target hn hm hf
  have ht := earlier_edge hx he 1 (earlier_edge E.na D.law.first 0 (starts_zero (first_ne E)))
  have hs := forced_path D.height ht hn hx hf
  obtain ⟨P,_⟩ := starts_prepend (first_ne E) D.law.first (starts_prepend E.na he hs)
  exact D.no_long_path.later hl P

theorem peel (H : Last h (n+3)) (hl : 14 ≤ n+3) {Φ : GS h (n+3)} (hn : Φ ≠ 0)
    (hd : hilb h (n+2) ≤ 2) : ∃ Ψ Z, LeftPair E Φ Ψ Z := by
  obtain ⟨Ψ,hΨ,hΨ',_,hcut⟩ := strip_first hn (first_ne E) (D.initial_split H hl hn hd)
  rw [D.first_only] at hΨ'
  obtain ⟨Z,hZ,hm,_,hcut'⟩ := strip_first hΨ E.na hΨ'
  have hh := D.rest_full hl hZ hm
  rw [D.head,restrict_plane] at hm
  exact ⟨Ψ,Z,hcut,hcut',hZ,LinearMap.mem_ker.mp hm,hh⟩

end Chart

lemma Entire.witness {Φ : GS h (n+1)} (H : Entire Φ) (hx : x ≠ 0)
    (hl : ev y x = 0) (hr : ev t x = 0) (hi : LinearIndependent ℂ ![y,t])
    (he : cut h n y Φ = 0) : cut h n t Φ ≠ 0 := by
  intro hh
  apply H x hx
  apply mem_first.mpr
  intro u
  exact two_cuts_line hx hl hr hi ((mem_D_iff _ _ _ _).mp (LinearMap.mem_ker.mpr he) u)
    ((mem_D_iff _ _ _ _).mp (LinearMap.mem_ker.mpr hh) u)

lemma Entire.rank {Φ : GS h (n+1)} (H : Entire Φ) (hn : Φ ≠ 0) :
    2 ≤ finrank ℂ (fronts Φ) := by
  by_contra! ht
  obtain ⟨x,hx,hf⟩ := head_ray hn (by omega)
  exact H x hx hf

lemma Entire.full {Φ : GS h (n+1)} (H : Entire Φ) (hn : Φ ≠ 0)
    (hx : x ≠ 0) (hc : cut h n x Φ = 0) : finrank ℂ (fronts Φ) = 2 := by
  have hl := H.rank hn
  have ht := LinearMap.finrank_range_add_finrank_ker (headCut Φ)
  rw [finrank_fin_fun] at ht
  have hh := Submodule.one_le_finrank_iff.mpr (show LinearMap.ker (headCut Φ) ≠ ⊥ by
    intro he
    have hm : x ∈ LinearMap.ker (headCut Φ) := LinearMap.mem_ker.mpr hc
    rw [he] at hm
    exact hx hm)
  unfold fronts at hl ⊢
  omega

lemma LeftPair.rank {Φ : GS h (n+3)} {Ψ : GS h (n+2)} {Z : GS h (n+1)}
    (L : LeftPair E Φ Ψ Z) : finrank ℂ (fronts Z) = 2 :=
  L.full.full L.nz E.ny L.plane

end Twin

namespace Twin
variable {E : Axes z}

lemma Entire.x_ne {Z : GS h (n+1)} (H : Entire Z) (hy : cut h n E.y Z = 0) :
    cut h n E.x Z ≠ 0 :=
  H.witness E.nd E.yd E.xd (det_li _ _ E.a E.b (by simp [E.ya,E.xa,E.xb,E.yb])) hy

lemma Entire.z_ne {Z : GS h (n+1)} (H : Entire Z) (hy : cut h n E.y Z = 0) :
    cut h n z Z ≠ 0 :=
  H.witness E.nb E.yb E.zb E.forms.bc hy

lemma Begins.scale {Φ : GS h (n+1)} {Ψ : GS h n} (hh : Begins x Φ Ψ) (a : ℂ) :
    Begins x (a • Φ) (a • Ψ) := by
  intro r
  rw [map_smul,hh,smul_comm]

lemma Ends.scale {Φ : GS h (n+1)} {Ψ : GS h n} (hh : Ends x Φ Ψ) (a : ℂ) :
    Ends x (a • Φ) (a • Ψ) := by
  intro r
  rw [map_smul,hh,smul_comm]

lemma Begins.zero {Φ : GS h (n+1)} {Ψ : GS h n} (hh : Begins x Φ Ψ) (hz : Ψ = 0) :
    Φ = 0 := by
  apply first_all
  intro r
  rw [hh,hz,smul_zero]

lemma Ends.zero {Φ : GS h (n+1)} {Ψ : GS h n} (hh : Ends x Φ Ψ) (hz : Ψ = 0) :
    Φ = 0 :=
  (mirror h _).map_eq_zero_iff.mp (hh.mirrored.zero (by rw [hz,map_zero]))

end Twin

lemma Twin.LeftPair.nonzero {E : Axes z} {Φ : GS h (n+3)} {Ψ : GS h (n+2)}
    {Z : GS h (n+1)} (L : Twin.LeftPair E Φ Ψ Z) : Φ ≠ 0 :=
  L.fst.nzero (Twin.first_ne E) (L.snd.nzero E.na L.nz)

end
end G10
end QR3
end PU2
