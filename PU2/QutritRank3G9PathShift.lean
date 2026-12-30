module

public import PU2.QutritRank3G9Orbit

@[expose] public section


/-!
# Pure words that obstruct a shift

A path of vertices different from a projects to a nonzero binary
tensor. Its first ray rules out a shift in the annihilating direction.
For a twisted row, a successful shift followed by a failed one in the
transformed direction forces an immediate strict drop.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {k i : ℕ}

/-- A pure initial direction in which binary projection is nonzero. -/
def Visible (h : TwoQuditOp 3) (a : V) (n : ℕ) (v : V) :=
  ∃ Φ : GS h (n+1), Φ ∈ fiber h (n+1) v ∧ Φ ∉ hidden h a (n+1)

lemma visible_zero (h : TwoQuditOp 3) (ha : a ≠ 0) (hv : v ≠ 0) (hn : ray v ≠ ray a) :
    Visible h a 0 v := by
  obtain ⟨x,hx,hxa⟩ := sep_eval (li_of_ne_ray hv ha hn)
  let Φ : GS h 1 := ⟨fun s => v (s 0),fun _ h => by omega⟩
  have hf : Φ ∈ fiber h 1 v := by
    apply fiber_mem.mpr
    intro s
    refine ⟨1,?_⟩
    rw [one_smul]
    exact funext fun i => (congrArg v (Fin.cons_zero (α := fun _ => Fin 3) i s)).symm
  refine ⟨Φ,hf,fun he => hx ?_⟩
  have hh := he _ (S_left hxa (S_unit h a))
  rw [observe_left (S_le _ _ _ (S_unit h a))] at hh
  change (singleton h 0 (cut h 0 x Φ) 0).val ![] = 0 at hh
  rw [singleton_at,cut_apply] at hh
  simp only [Φ,Fin.cons_zero] at hh
  exact hh

lemma Visible.prepend (H : Visible h a n v) (ha : a ≠ 0) (hu : u ≠ 0)
    (hn : ray u ≠ ray a) (he : tensorVecQ u v ∈ opKerQ h) : Visible h a (n+1) u := by
  obtain ⟨Φ,hΦ,hb⟩ := H
  have hm := restrict_mono ((ray_le_iff _ (succ h u)).mpr he) _ hΦ
  let Ψ : GS h (n+2) := ⟨QFront.prepend u Φ.val,prepend_mem hm⟩
  refine ⟨Ψ,prepend_fiber hm,?_⟩
  obtain ⟨x,hx,hxa⟩ := sep_eval (li_of_ne_ray hu ha hn)
  have hc : cut h (n+1) x Ψ = ev x u • Φ := by
    apply Subtype.ext
    funext s
    rw [cut_apply]
    change ∑ i, x i * QFront.prepend u Φ.val (Fin.cons i s) = ev x u * Φ.val s
    simp only [prepend_cons,← mul_assoc,← Finset.sum_mul]
    rfl
  intro hΨ
  apply hb
  intro B hB
  have hh := hΨ _ (S_left hxa hB)
  rw [observe_left (S_le _ _ _ hB),hc,map_smul] at hh
  exact (smul_eq_zero.mp hh).resolve_left hx

lemma Visible.miss (H : Visible h a n v) (hx : ev x v = 0) : ¬ Shift h a x n := by
  intro hs
  obtain ⟨Φ,hΦ,hb⟩ := H
  have he : cut h n x Φ = 0 := by
    apply Subtype.ext
    funext s
    obtain ⟨c,hc⟩ := fiber_mem.mp hΦ s
    change ev x (letter Φ.val s) = 0
    rw [← hc,map_smul,hx,smul_zero]
  apply hb
  intro A hA
  obtain ⟨B,hB,rfl⟩ := hs.onto _ hA
  rw [observe_left (S_le _ _ _ hB),he,map_zero]

lemma Chain.visible (C : Chain h a t k) (hi : i < k) (hn : n ≤ i) :
    Visible h a n (C.point i hi) := by
  induction n generalizing i with
  | zero => exact visible_zero h C.fan.nz (C.nz _) (C.away _)
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      exact (ih (by omega : i < k) (by omega)).prepend C.fan.nz (C.nz _) (C.away _)
        (C.edge hi)

theorem Turn.forced_drop (T : Turn h a) (H : Shift h a x n) (he : ¬ Shift h a (T.σ x) n) :
    size h a (n+2) < size h a (n+1) := by
  have hx := T.binary H.binary
  have hl := ((miss_one hx).mpr he).less hx
  rw [imageAt_one,one_mul] at hl
  let U := imageAt a (symb h (T.σ x)) n
  let L := LinearMap.mulLeft ℂ (symb h (T.σ.symm x))
  have hs : S h a (n+2) ≤ U.map L := by
    intro A ha
    obtain ⟨B,hB,rfl⟩ := H.next.onto _ ha
    obtain ⟨X,hX,rfl⟩ := H.onto _ hB
    refine ⟨symb h (T.σ x) * X,⟨X,hX,rfl⟩,?_⟩
    change symb h (T.σ.symm x) * (symb h (T.σ x) * X) =
      symb h x * (symb h x * X)
    rw [← mul_assoc,← mul_assoc,T.move H.binary H.binary]
  exact lt_of_le_of_lt ((Submodule.finrank_mono hs).trans (Submodule.finrank_map_le _ _)) hl

namespace Orbit
variable (O : Orbit h a x z t k)

lemma miss (hi : i < k) (hn : n ≤ i) : ¬ Shift h a (O.q i) n :=
  (O.chain.visible hi hn).miss (O.kills hi)

lemma four_directions (hk : 5 ≤ k) : Distinct (fun i : Fin 4 => O.q (i.val+2)) := by
  refine ⟨fun i => O.q_ne _,?_⟩
  intro i j he
  rcases lt_trichotomy i.val j.val with hl|hl|hl
  · exact (O.apart (by omega : i.val+2 < j.val+2) (by omega) he.symm).elim
  · exact Fin.ext hl
  exact (O.apart (by omega : j.val+2 < i.val+2) (by omega) he).elim

/-- Three overlapping triples account for all failures in degree two. -/
theorem sixth_direction (F : Nine h) (hk : 5 ≤ k) : Shift h a (O.q 5) 2 := by
  by_contra hn
  have h₃ := O.chain.three F (by omega)
  have hh := O.turn.failures (n := 2) (by decide : 4 ≤ 2+2) _ (O.four_directions hk)
    (fun _ => O.q_bin _) (by
      intro i
      by_cases he : i.val+2 = 5
      · rw [he]
        exact hn
      exact O.miss (by omega) (by omega))
  change 4 ≤ size h a 3 at hh
  omega

include O in
lemma fall (F : Nine h) (hk : 5 ≤ k) (hn : 2 ≤ n) (hm : n ≤ 4) :
    size h a (n+2) < size h a (n+1) := by
  apply O.turn.forced_drop ((O.sixth_direction F hk).later hn)
  rw [O.q_next 4]
  exact O.miss (by omega) hm

include O in
theorem sixth_zero (F : Nine h) (hk : 5 ≤ k) : S h a 6 = ⊥ := by
  have h₃ := O.chain.three F (by omega)
  have h₄ := O.fall F hk (by decide : 2 ≤ 2) (by decide)
  have h₅ := O.fall F hk (by decide : 2 ≤ 3) (by decide)
  have h₆ := O.fall F hk (by decide : 2 ≤ 4) (by decide)
  simp only [Nat.reduceAdd] at h₄ h₅ h₆
  exact S_eq_bot (by omega)

end Orbit

end
end PU2.QR3.G9
