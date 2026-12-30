module

public import PU2.QutritRank3G9Growth

@[expose] public section


/-!
# A binary product forces a fourth power to vanish

Let xy be the binary relation and let u be the immediate predecessor.
If y kills u, the second rule for yz must have a nonzero square term,
or there are two consecutive product relations. Otherwise the second
rule implies that all right multiples of x² are scalar multiples of x³.
A nonzero x⁴ would then supply a product loop.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {k : ℕ}

lemma square_loop (F : FinCase h)
    (he : ∀ u, ∃ c : ℂ, symb h x ^ 2 * symb h u = c • symb h x ^ 3) :
    symb h x ^ 4 = 0 := by
  by_contra hn
  obtain ⟨φ,hφ,_⟩ := Submodule.exists_le_ker_of_notMem
    (show symb h x ^ 4 ∉ (⊥ : Submodule ℂ (Word h)) from hn)
  choose c hc using he
  let X := symb h x
  have ht (v : V) : X ^ 3 * symb h v = c v • X ^ 4 := by
    rw [pow_succ' X 2,mul_assoc,hc,mul_smul_comm,pow_succ' X 3]
  let ψ := afterLeft φ (X^2)
  let p : V := fun i => c (unitV i)
  have hm := gen_pair h ψ
  have hp : factors (symb h) ψ = φ (X^4) • tensorVecQ p p := by
    funext i
    change φ (X^2 * (symb h (unitV i.1) * symb h (unitV i.2))) =
      φ (X^4) * (c (unitV i.1) * c (unitV i.2))
    rw [← mul_assoc,hc,smul_mul_assoc,ht,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have hnz : p ≠ 0 := by
    intro he
    apply hφ
    change φ (X^4) = 0
    have hval := factors_eval (symb h) ψ x x
    rw [hp,he,tensor_zero_l,smul_zero,val₂,map_zero,map_zero] at hval
    change 0 = φ (X^2 * (X * X)) at hval
    rw [← mul_assoc,← pow_succ,← pow_succ] at hval
    exact hval.symm
  rw [hp,Submodule.smul_mem_iff _ hφ] at hm
  exact no_loop F.finite hnz hm

lemma rank_one_square (D : Duo a x y) (P : Factor h x y)
    {B : Word h} (hb : B ∈ S h a 2) :
    ∃ u, ev u a = 0 ∧ ∃ c : ℂ, B = symb h y * symb h u + c • symb h x ^ 2 := by
  obtain ⟨U,hU,c,he⟩ := product_extra D P 1 _ hb
  rw [S_one] at hU
  obtain ⟨u,hu,rfl⟩ := from_letters hU
  exact ⟨u,hu,c,he⟩

lemma square_shift (D : Duo a x y) (P : Factor h x y)
    (hz : ev z a ≠ 0) (c : ℂ)
    (he : (symb h x + c • symb h y) * symb h z ∈ S h a 2) :
    symb h x ^ 4 = 0 := by
  obtain ⟨u,_,b,hb⟩ := rank_one_square D P he
  let X := symb h x
  have hz' : X^2 * symb h z = b • X^3 := by
    have hh := congrArg (symb h x * ·) hb
    rw [← mul_assoc,mul_add,mul_smul_comm,product_word P,smul_zero,add_zero,mul_add,
      ← mul_assoc (symb h x) (symb h y),product_word P,zero_mul,zero_add,mul_smul_comm] at hh
    rw [pow_two,pow_succ' X 2]
    exact hh
  apply square_loop P.finite
  intro v
  let e : Frame := ⟨x,y,z,D.frame hz⟩
  obtain ⟨r,s,t,hv⟩ := e.expansion v
  change v = r • x + s • y + t • z at hv
  have hy : X^2 * symb h y = 0 := by rw [pow_two,mul_assoc,product_word P,mul_zero]
  refine ⟨r+t*b,?_⟩
  rw [hv,map_add,map_add,map_smul,map_smul,map_smul,mul_add,mul_add,
    mul_smul_comm,mul_smul_comm,mul_smul_comm,hy,smul_zero,add_zero,hz',smul_smul,
    ← pow_succ,add_smul]

lemma rank_one_rule (D : Duo a x y) (P : Factor h x y) (F : Nine h)
    (hz : ev z a ≠ 0) (he : symb h y * symb h z ∈ S h a 2) :
    ∃ u, ev u a ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ symb h y * symb h u = c • symb h x ^ 2 := by
  obtain ⟨w,hw,c,hc⟩ := rank_one_square D P he
  have hu : ev (z-w) a ≠ 0 := by rw [ev_comm,map_sub,ev_comm a z,ev_comm a w,hw,sub_zero]; exact hz
  have hh : symb h y * symb h (z-w) = c • symb h x ^ 2 := by
    rw [map_sub,mul_sub,hc,add_sub_cancel_left]
  refine ⟨_,hu,c,?_,hh⟩
  intro hc'
  rw [hc',zero_smul] at hh
  have hu' : z-w ≠ 0 := fun he => hu (by rw [he,ev_comm,map_zero])
  exact F.not_square P.right (F.toFinCase.consecutive_square P.left P.right hu' P.row
    (product_of_word hh))

lemma rank_one_cube (D : Duo a x y) (P : Factor h x y) (F : Nine h)
    (hz : ev z a ≠ 0) (he : symb h y * symb h z ∈ S h a 2) :
    symb h x ^ 3 = 0 := by
  obtain ⟨u,_,c,hc,hh⟩ := rank_one_rule D P F hz he
  have ht := congrArg (symb h x * ·) hh
  rw [← mul_assoc,product_word P,zero_mul,mul_smul_comm,← pow_succ'] at ht
  exact (smul_eq_zero.mp ht.symm).resolve_left hc

namespace Chain

variable (C : Chain h a z k)

include C in
lemma at_zero : ev z a ≠ 0 := by
  have hh := C.outside 0
  rwa [C.start] at hh

lemma rule_at_first (hk : 1 ≤ k) (hx : ev x (C.path.v ⟨1,by omega⟩) = 0) :
    symb h x * symb h z ∈ S h a 2 := by
  have hh := C.eliminate ⟨1,by omega⟩ x hx
  change symb h x * symb h z ^ 1 ∈ S h a 2 at hh
  rwa [pow_one] at hh

include C in
theorem fourth_power (hk : 1 ≤ k) (D : Duo a x y) (P : Factor h x y) (F : Nine h) :
    symb h x ^ 4 = 0 := by
  let i : Fin (k+1) := ⟨1,by omega⟩
  by_cases hy : ev y (C.path.v i) = 0
  · have hh := rank_one_cube D P F C.at_zero (C.rule_at_first hk hy)
    rw [pow_succ _ 3,hh,zero_mul]
  let c := -(ev x (C.path.v i) / ev y (C.path.v i))
  apply square_shift D P C.at_zero c
  rw [← map_smul,← map_add]
  apply C.rule_at_first hk
  change ev (x+c • y) (C.path.v i) = 0
  dsimp only [c]
  rw [ev_comm,map_add,map_smul,ev_comm _ x,ev_comm _ y,smul_eq_mul,
    neg_mul,div_mul_cancel₀ _ hy,add_neg_cancel]

include C in
theorem rank_one_shift (hk : 1 ≤ k) (D : Duo a x y) (P : Factor h x y) (F : Nine h) :
    Shift h a y 3 ∧ size h a 3 ≤ 4 := by
  have hh := (product_extra D P 2).growth D.second
  rw [C.two hk] at hh
  exact ⟨(product_extra D P 3).shift D.second (C.fourth_power hk D P F),hh⟩

end Chain

end
end PU2.QR3.G9
