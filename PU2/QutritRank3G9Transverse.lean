module

public import PU2.QutritRank3G9ShortHeight

@[expose] public section


/-!
# The second binary direction at height four

Let xz be a relation, with x binary and z transverse to the branch.
If the next direction fails to generate the cubics, a nonzero tensor
from the failure starts on the immediate predecessor. Its successor is
independent of the original branch, producing a shorter positive-height
branch. Otherwise two strict drops follow from the orbit count.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

lemma Shift.same_ray (H : Shift h a x n) (hy : ev y a = 0) (he : ray x = ray y) :
    Shift h a y n := by
  obtain ⟨c,hc⟩ := scalar_of_ray he.symm
  refine ⟨hy,?_⟩
  intro B hB
  obtain ⟨A,hA,rfl⟩ := H.onto _ hB
  exact ⟨_,Submodule.smul_mem _ c hA,by rw [← hc,map_smul,smul_mul_assoc,mul_smul_comm]⟩

lemma two_coordinates {M : Pair} (hv : v ≠ 0) (hi : LinearIndependent ℂ ![x,z])
    (hx : ev x v = 0) (hz : ev z v = 0)
    (h₁ : firstEval x M = 0) (h₂ : firstEval z M = 0) :
    ∃ w, M = tensorVecQ v w := by
  have hh (i : Fin 3) : colAt i M ∈ ray v :=
    two_cuts_line hv hx hz hi (congrFun h₁ i) (congrFun h₂ i)
  choose w hw using fun i => Submodule.mem_span_singleton.mp (hh i)
  exact ⟨w,funext fun p => (congrFun (hw p.2) p.1).symm.trans (mul_comm _ _)⟩

namespace Orbit

variable (O : Orbit h a x z t 4)

def first (O : Orbit h a x z t 4) := O.chain.point 0 (by decide)

lemma first_stop : Stops (revOp h) 3 O.first := by
  have he : tensorVecQ a O.first ∈ opKerQ (revOp h) :=
    (edge_rev _ _ _).mpr (O.chain.first_edge _)
  have hp : Starts (revOp h) 3 O.first := ⟨O.chain.path.window 1 4 (by decide),rfl⟩
  exact ⟨hp,fun hs => O.chain.stop (starts_prepend O.chain.fan.nz he hs)⟩

lemma first_succ (hn : ¬ Branches h O.first) : succ h O.first = ray a :=
  line_rank (Nat.le_of_not_gt hn) O.turn.na (O.chain.first_edge _)

lemma test (hn : ¬ Branches h O.first) (φ : Module.Dual ℂ (Word h))
    (hh : ∀ B ∈ S h a 2, φ (symb h (O.q 1) * B) = 0)
    (B : Word h) (hb : B ∈ S h a 2) : φ (symb h x * B) = 0 := by
  let ψ := afterLeft φ (symb h x)
  let M := factors (symb h) ψ
  have hm : M ∈ opKerQ h := gen_pair h ψ
  have hz : firstEval z M = 0 := by
    apply eq_of_ev
    intro u
    rw [map_zero]
    change val₂ (factors (symb h) ψ) z u = 0
    rw [factors_eval]
    change φ (symb h x * (symb h z * symb h u)) = 0
    rw [← mul_assoc,product_word O.product,zero_mul,map_zero]
  have hx : firstEval x M = 0 := by
    have hl : firstEval x M ∈ ray a := by
      apply in_ray_of_tests O.turn.na
      intro u hu
      change val₂ (factors (symb h) ψ) x u = 0
      rw [factors_eval]
      change φ (symb h x * (symb h x * symb h u)) = 0
      rw [← mul_assoc,O.turn.move O.binary O.binary,mul_assoc]
      apply hh
      apply S_left (O.turn.binary O.binary) (n := 1)
      rw [S_one]
      exact mem_letters _ hu
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hl
    have he := O.product.vanish.first M hm
    rw [← hc,map_smul,smul_eq_mul] at he
    rw [← hc,(mul_eq_zero.mp he).resolve_right O.off,zero_smul]
  have hi := li_of_not_smul O.product.left (y := z) (by
    intro c hc
    apply O.off
    rw [← hc,ev_comm,map_smul,ev_comm,O.binary,smul_zero])
  obtain ⟨w,hw⟩ := two_coordinates (v := O.first) (O.chain.nz (i := 0) _) hi
    (O.kills (i := 0) _) (O.in_plane (by decide : 0+2 < 4)) hx hz
  rw [hw,← mem_succ,O.first_succ hn] at hm
  have ht : S h a 2 ≤ LinearMap.ker ψ := by
    rw [S_head,S_one,Submodule.mul_le]
    intro U hu V hv
    obtain ⟨u,_,rfl⟩ := from_letters hu
    obtain ⟨v,hva,rfl⟩ := from_letters hv
    rw [LinearMap.mem_ker,← factors_eval]
    change val₂ M u v = 0
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hm
    rw [hw,val₂_tensor,map_smul,hva,smul_zero,mul_zero]
  exact LinearMap.mem_ker.mp (ht hb)

lemma second_shift (hn : ¬ Branches h O.first) : Shift h a (O.q 1) 2 := by
  have D : Duo a x (O.q 1) := ⟨O.turn.na,O.binary,O.q_bin _,
    li_of_ne_ray O.product.left (O.q_ne _) O.not_fixed.symm⟩
  refine ⟨O.q_bin _,?_⟩
  intro A ha
  change A ∈ imageAt a (symb h (O.q 1)) 2
  by_contra he
  obtain ⟨φ,hφ,hk⟩ := Submodule.exists_le_ker_of_notMem he
  have hh (B : Word h) (hb : B ∈ S h a 2) : φ (symb h (O.q 1) * B) = 0 :=
    LinearMap.mem_ker.mp (hk ⟨B,hb,rfl⟩)
  obtain ⟨X,hX,Y,hY,rfl⟩ := D.head ha
  exact hφ (by rw [map_add,O.test hn φ hh X hX,hh Y hY,zero_add])

lemma four_or_five (F : Nine h) (H : Shift h a (O.q 1) 2) :
    Shift h a (O.q 4) 2 ∨ Shift h a (O.q 5) 2 := by
  by_contra! hs
  have hne : ray (O.q 5) ≠ ray (O.q 2) := by
    intro he
    have hi := O.turn.shift_ray (O.q_ne 2) he
    rw [O.q_next 4,O.q_next 1] at hi
    exact hs.1 (H.same_ray (O.q_bin _) hi.symm)
  have aux (i j : Fin 4) (hl : i < j) : ray (O.q (j.val+2)) ≠ ray (O.q (i.val+2)) := by
    by_cases he : j.val+2 = 5 ∧ i.val+2 = 2
    · rw [he.1,he.2]
      exact hne
    exact O.apart (by omega) (by omega)
  have hd : Distinct (fun i : Fin 4 => O.q (i.val+2)) := by
    refine ⟨fun _ => O.q_ne _,?_⟩
    intro i j he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact (aux i j hl he.symm).elim
    · exact hl
    exact (aux j i hl he).elim
  have hh := O.turn.failures (n := 2) (by decide : 4 ≤ 2+2) _ hd (fun _ => O.q_bin _) (by
    intro i
    by_cases h₄ : i.val+2 = 4
    · rw [h₄]; exact hs.1
    by_cases h₅ : i.val+2 = 5
    · rw [h₅]; exact hs.2
    exact O.miss (by omega) (by omega))
  exact (by decide : ¬ 4 ≤ 3) (hh.trans_eq (O.chain.three F (by decide)))

lemma strict_four (F : Nine h) (H : Shift h a (O.q 1) 2)
    (hs : 2 ≤ n) (hn : n ≤ 3) : size h a (n+2) < size h a (n+1) := by
  by_cases he : Shift h a (O.q 4) n
  · apply O.turn.forced_drop he
    rw [O.q_next 3]
    exact O.miss (by decide) hn
  have ht := (O.four_or_five F H).resolve_left (fun h => he (h.later hs))
  apply O.turn.forced_drop (ht.later hs)
  rw [O.q_next 4]
  exact he

include O in
theorem four (F : Nine h) : ¬ IsFF1DOpenQ h 12 := by
  by_cases hn : Branches h O.first
  · exact (fan_of F.toFinCase (a := O.first) (O.chain.nz (i := 0) _) hn).short F
      O.first_stop (by decide) (by decide)
  have H := O.second_shift hn
  have h₄ := O.strict_four F H (by decide : 2 ≤ 2) (by decide)
  have h₅ := O.strict_four F H (by decide : 2 ≤ 3) (by decide)
  have h₃ := O.chain.three F (by decide)
  simp only [Nat.reduceAdd] at h₄ h₅
  exact O.chain.five_one F rfl (by omega)

end Orbit

end
end PU2.QR3.G9
