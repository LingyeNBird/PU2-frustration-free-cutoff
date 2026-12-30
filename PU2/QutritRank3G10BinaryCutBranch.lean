module

public import PU2.QutritRank3G10BinaryCut

@[expose] public section


/-!
# Backward uniqueness along a branch, with arbitrary opposite branches

A predecessor plane anywhere upstream would meet the successor
plane of the fixed vertex. This closes a cycle. This localized
form of uniqueness suffices for (50), including in the presence of
other products in the relation space.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {a b c p q : V} {s : ℕ}

structure Inbound (h : TwoQuditOp 3) (a x : V) : Prop where
  base : FinCase h
  na : a ≠ 0
  branch : Branches h a
  nx : x ≠ 0
  reach : ∀ n, Starts (revOp h) n x → Starts (revOp h) n a

namespace Inbound
variable (H : Inbound h a x)
include H

lemma step (hy : y ≠ 0) (hyx : tensorVecQ y x ∈ opKerQ h) : Inbound h a y :=
  ⟨H.base,H.na,H.branch,hy,fun n hn => H.reach _ (starts_mono (Nat.le_succ _)
    (earlier_edge H.nx hyx n hn))⟩

lemma excludes : tensorVecQ a x ∉ opKerQ h :=
  fun he => Earlier.irrefl H.base H.na fun n hn => H.reach _ (earlier_edge H.nx he n hn)

lemma rank : finrank ℂ (pred h x) ≤ 1 := by
  by_contra! he
  obtain ⟨v,hv,h₁,h₂⟩ := plane_intersection H.branch he
  exact (H.step hv h₂).excludes h₁

lemma unique (hy : y ≠ 0) (hyx : tensorVecQ y x ∈ opKerQ h)
    (hv : v ≠ 0) (hvx : tensorVecQ v x ∈ opKerQ h) : ray v = ray y :=
  ray_of_mem hv ((show pred h x = ray y from line_rank H.rank hy hyx) ▸
    (show v ∈ pred h x from hvx))

lemma lift (hy : y ≠ 0) (hyx : tensorVecQ y x ∈ opKerQ h)
    (ht : Starts (revOp h) (n+1) x) : Starts (revOp h) n y := by
  obtain ⟨u,hu,hs,he⟩ := starts_next ht
  exact starts_ray hy (H.unique hy hyx hu ((edge_rev _ _ _).mp he)) hs

lemma ray_ne (hyx : tensorVecQ y x ∈ opKerQ h) : ray y ≠ ray a :=
  fun he => H.excludes (ray_edge hyx he rfl)

lemma force {Φ : GS (revOp h) (n+1)} (hn : Φ ≠ 0)
    (hf : Φ ∈ fiber (revOp h) (n+1) x) : Starts (revOp h) n x := by
  induction n generalizing x with
  | zero => exact starts_zero H.nx
  | succ n ih =>
    have hr : ¬ Branches (revOp h) x := by
      rw [Branches,succ_rev]
      exact fun hh => (by decide : ¬ 2 ≤ 1) (hh.trans H.rank)
    obtain ⟨v,hv,he,Ψ,hΨ,hf'⟩ := forced_step hn H.nx hf hr
    exact starts_prepend H.nx he (ih (H.step hv ((edge_rev _ _ _).mp he)) hΨ hf')

lemma detect (hi : LinearIndependent ℂ ![y,z]) (hy : ev y x = 0) (hz : ev z x = 0)
    (hh : ¬ Starts (revOp h) m x) : DetectEnd h y z m := by
  intro n hl Φ h₁ h₂
  by_contra hn
  let Ψ := mirror h (n+1) Φ
  have hf : Ψ ∈ fiber (revOp h) (n+1) x := by
    apply mem_first.mpr
    intro t
    apply two_cuts_line H.nx hy hz hi
    · exact (mem_D_iff _ _ _ _).mp
        (show Ψ ∈ D (revOp h) (n+1) y by rw [D_succ,LinearMap.mem_ker,← mirror_tail,h₁,map_zero]) t
    exact (mem_D_iff _ _ _ _).mp
      (show Ψ ∈ D (revOp h) (n+1) z by rw [D_succ,LinearMap.mem_ker,← mirror_tail,h₂,map_zero]) t
  exact hh (starts_mono hl (H.force ((mirror _ _).map_ne_zero_iff.mpr hn) hf))

end Inbound

lemma root (A : FinCase h) (ha : a ≠ 0) (hb : Branches h a) : Inbound h a a :=
  ⟨A,ha,hb,ha,fun _ h => h⟩

theorem branch_cutoff (E : Axes z) (A : FinCase h) (hb : Branches h E.a)
    (hm : ¬ Starts (revOp h) m E.a)
    (hd : QSkew.Dead (QSkew.gen h E.x) (QSkew.gen h z) s 1) (hl : m+s ≤ 14) :
    ¬ IsFF1DOpenQ h 14 :=
  fun hf => binary_cut ((root A E.na hb).detect E.forms.ac E.xa E.za hm) E.forms hd
    (isFF1DOpenQ_mono hl hf)

lemma branch_off (A : Square h z) (ha : a ≠ 0) (hb : Branches h a) (hz : ev z a ≠ 0) :
    succ h a = binary z := by
  have he : succ h a ≤ binary z :=
    fun _ hx => mem_binary.mpr ((A.factor.edge hx).resolve_left hz)
  exact Submodule.eq_of_le_of_finrank_eq he ((le_antisymm (succ_lt_top A.base.finite ha) hb).trans A.rank.symm)

lemma binary_branch (A : Square h z) (hp : SimpleIn h z)
    (ha : a ≠ 0) (hb : Branches h a) : ev z a = 0 := by
  by_contra hn
  have he := branch_off A ha hb hn
  obtain ⟨v,w,hv,hw,hi⟩ := two_of_rank A.rank.ge
  exact A.factor.no_common_pred hp (mem_binary.mp hv) (mem_binary.mp hw) hi ha
    (show v ∈ succ h a by rwa [he]) (show w ∈ succ h a by rwa [he])

lemma only_if_simple (A : Square h z) (hp : SimpleIn h z) : OnlySquare h z := by
  refine ⟨A,?_⟩
  rintro ⟨x,y,H,hd⟩
  exact hd (A.factor.unique_product hp H).1.symm


lemma only_rescale (H : OnlySquare h z) (hx : x ≠ 0) (he : ray z = ray x) :
    OnlySquare h x := by
  refine ⟨H.sq.base.from_square hx (row_ray H.sq.row he he),?_⟩
  rintro ⟨u,v,G,hd⟩
  exact hd ((H.left_line G.left G.right G.row).trans he)

lemma only_reverse (H : OnlySquare h z) : OnlySquare (revOp h) z := by
  refine ⟨H.sq.reverse,?_⟩
  rintro ⟨u,v,G,hd⟩
  have he : tensorVecQ v u ∈ rowSpaceQ h := by
    have hh := (flip_relation _ _).mp G.row
    rwa [flip_tensor] at hh
  exact hd (H.right_line G.right G.left he)

lemma branch_out (hs : ¬ SimpleOut h z) :
    ∃ a, a ≠ 0 ∧ ev z a = 0 ∧ Branches h a := by
  unfold SimpleOut at hs
  push Not at hs
  obtain ⟨a,ha,hz,hb⟩ := hs
  exact ⟨a,ha,hz,hb⟩

end
end G10
end QR3
end PU2
