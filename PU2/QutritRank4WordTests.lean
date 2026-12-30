module

public import PU2.QutritRank4TriangleBlocks

@[expose] public section


/-!
# Word tests in degrees two, three and four

Every test is a composition of actual contractions on ground spaces.
Left and right contractions commute, so a two- or three-letter identity
can be applied at either end of a longer word. The coefficient equations
of a balanced triangle become four scalar relations in this notation.
-/

namespace PU2
namespace QWord
open QBranch QFront QBoundary
open scoped BigOperators Matrix
noncomputable section
variable {h : TwoQuditOp 3} {n : ℕ}

abbrev GS (h : TwoQuditOp 3) (n : ℕ) := ↥(GroundSpace1DOpenQ h n)

def rightCut (h : TwoQuditOp 3) (n : ℕ) (z : V) : GS h (n+1) →ₗ[ℂ] GS h n :=
  ∑ i, z i • dropLast h n i

lemma rightCut_eval (Φ : GS h (n+1)) (z : V) (t : Fin n → Fin 3) :
    (rightCut h n z Φ).val t = ∑ i, z i * Φ.val (Fin.snoc t i) := by
  rw [rightCut,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,Submodule.coe_sum,Finset.sum_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  rfl

lemma cuts_commute (Φ : GS h (n+2)) (z w : V) :
    cut h n z (rightCut h (n+1) w Φ) = rightCut h n w (cut h (n+1) z Φ) := by
  simp only [rightCut,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    cut_dropLast]

def one (Φ : GS h 1) (x : V) := ev x (asLetter h Φ)

def two (Φ : GS h 2) (x y : V) := ev y (firstEval x (asPair h Φ))

def three (Φ : GS h 3) (x y z : V) := two (cut h 2 x Φ) y z

def four (Φ : GS h 4) (x y z w : V) := three (cut h 3 x Φ) y z w

lemma word_two (Φ : GS h 2) (x y : V) :
    two Φ x y = ev x (lastEval y (asPair h Φ)) := (ev_swap_pair _ _ _).symm

lemma two_left (Φ : GS h 2) (x y : V) : two Φ x y = one (cut h 1 x Φ) y := by
  have he : firstEval x (asPair h Φ) = asLetter h (cut h 1 x Φ) := by
    funext i
    change (∑ j, x j * Φ.val ![j,i]) = ∑ j, x j * Φ.val (Fin.cons j ![i])
    apply Finset.sum_congr rfl
    intro j _
    have hh : (![j,i] : Fin 2 → Fin 3) = Fin.cons j ![i] := by
      ext k
      fin_cases k <;> rfl
    rw [hh]
  rw [two,one,he]

lemma two_right (Φ : GS h 2) (x y : V) : two Φ x y = one (rightCut h 1 y Φ) x := by
  rw [word_two,one]
  apply congrArg (ev x)
  funext i
  change (∑ j, y j * Φ.val ![i,j]) = (rightCut h 1 y Φ).val ![i]
  rw [rightCut_eval]
  apply Finset.sum_congr rfl
  intro j _
  have hh : (![i,j] : Fin 2 → Fin 3) = Fin.snoc ![i] j := by
    ext k
    fin_cases k <;> rfl
  rw [hh]

lemma three_right (Φ : GS h 3) (x y z : V) :
    three Φ x y z = two (rightCut h 2 z Φ) x y := by
  rw [three,two_right,two_left,← cuts_commute]

lemma four_right (Φ : GS h 4) (x y z w : V) :
    four Φ x y z w = three (rightCut h 3 w Φ) x y z := by
  rw [four,three_right,← cuts_commute]
  rfl

def twoLm (h : TwoQuditOp 3) (x y : V) : GS h 2 →ₗ[ℂ] ℂ :=
  (ev y).comp ((firstEval x).comp (asPair h))

def threeLm (h : TwoQuditOp 3) (x y z : V) : GS h 3 →ₗ[ℂ] ℂ :=
  (twoLm h y z).comp (cut h 2 x)

def fourLm (h : TwoQuditOp 3) (x y z w : V) : GS h 4 →ₗ[ℂ] ℂ :=
  (threeLm h y z w).comp (cut h 3 x)

lemma twoLm_eval (Φ : GS h 2) (x y : V) : twoLm h x y Φ = two Φ x y := rfl

lemma threeLm_eval (Φ : GS h 3) (x y z : V) : threeLm h x y z Φ = three Φ x y z := rfl

lemma fourLm_eval (Φ : GS h 4) (x y z w : V) :
    fourLm h x y z w Φ = four Φ x y z w := rfl

lemma vanish_two (x y : V) (hv : Vanishes h x y) (Φ : GS h 2) : two Φ x y = 0 := by
  rw [word_two]
  exact hv _ (asPair_mem _ _)

lemma vanish_first (x y : V) (hv : Vanishes h x y) (Φ : GS h 3) (z : V) :
    three Φ x y z = 0 := by
  rw [three_right]
  exact vanish_two _ _ hv _

lemma vanish_last (x y : V) (hv : Vanishes h x y) (Φ : GS h 3) (z : V) :
    three Φ z x y = 0 :=
  vanish_two _ _ hv _

lemma advance_zero {x y z : V} (he : ∀ Φ : GS h 3, three Φ x y z = 0)
    (Φ : GS h 4) (w : V) : four Φ w x y z = 0 := he _

lemma append_zero {x y z : V} (he : ∀ Φ : GS h 3, three Φ x y z = 0)
    (Φ : GS h 4) (w : V) : four Φ x y z w = 0 := by
  rw [four_right]
  exact he _

lemma first_iff (Φ : GS h 2) (x : V) : Φ ∈ D h 2 x ↔ firstEval x (asPair h Φ) = 0 := by
  rw [D_succ,LinearMap.mem_ker]
  have he : firstEval x (asPair h Φ) = asLetter h (cut h 1 x Φ) := by
    apply eq_of_ev
    intro y
    exact two_left Φ x y
  rw [he]
  exact ⟨fun he => by rw [he,map_zero],(injective_iff_map_eq_zero _).mp (asLetter_inj h) _⟩

lemma first_three (Φ : GS h 3) (x y : V) :
    cut h 1 y (cut h 2 x Φ) = 0 ↔ ∀ z, three Φ x y z = 0 := by
  simp only [three,two_left,one]
  constructor
  · intro he z
    rw [he,map_zero,map_zero]
  · intro he
    apply asLetter_inj
    rw [map_zero]
    exact eq_of_ev (fun z => (he z).trans (map_zero _).symm)

lemma right_eval_first (Φ : GS h 2) (x : V) :
    firstEval x (asPair h Φ) = asLetter h (cut h 1 x Φ) :=
  eq_of_ev (fun y => two_left Φ x y)

lemma right_eval_last (Φ : GS h 2) (x : V) :
    lastEval x (asPair h Φ) = asLetter h (rightCut h 1 x Φ) :=
  eq_of_ev (fun y => (word_two Φ y x).symm.trans (two_right Φ y x))

end
end QWord

namespace QBranch
namespace LowerData
open QFront QBoundary QWord
noncomputable section
variable {h : TwoQuditOp 3}

lemma xx (L : LowerData h) (Φ : GS h 2) : two Φ L.D.α L.D.α = 0 :=
  vanish_two _ _ (L.D.alpha_square L.eqA) Φ

lemma zz (L : LowerData h) (Φ : GS h 2) : two Φ L.D.β L.D.β = 0 :=
  vanish_two _ _ (L.D.beta_square L.eqB) Φ

lemma params (L : LowerData h) (Φ : GS h 2) :
    two Φ L.D.β L.D.τ = L.u * two Φ L.D.τ L.D.α + L.v * two Φ L.D.β L.D.α ∧
    two Φ L.D.τ L.D.τ = L.m * two Φ L.D.τ L.D.α + L.n * two Φ L.D.β L.D.α := by
  obtain ⟨c,d,h₁,h₂,h₃⟩ := L.reconstruct (asPair_mem _ Φ)
  have he : two Φ L.D.τ L.D.α = c := by
    rw [word_two,h₁,map_add,map_smul,map_smul,L.D.τt,L.D.τb]
    simp
  have hf : two Φ L.D.β L.D.α = d := by
    rw [word_two,h₁,map_add,map_smul,map_smul,L.D.βt,L.D.βb]
    simp
  rw [he,hf]
  refine ⟨?_,h₃⟩
  rw [two,h₂,map_add,map_smul,map_smul,L.D.τa,L.D.τt]
  simp

lemma zy (L : LowerData h) (Φ : GS h 2) :
    two Φ L.D.β L.D.τ = L.u * two Φ L.D.τ L.D.α + L.v * two Φ L.D.β L.D.α :=
  (L.params Φ).1

lemma yy (L : LowerData h) (Φ : GS h 2) :
    two Φ L.D.τ L.D.τ = L.m * two Φ L.D.τ L.D.α + L.n * two Φ L.D.β L.D.α :=
  (L.params Φ).2

lemma zy_left (L : LowerData h) (Φ : GS h 3) (z : V) :
    three Φ L.D.β L.D.τ z = L.u * three Φ L.D.τ L.D.α z + L.v * three Φ L.D.β L.D.α z := by
  simp only [three_right]
  exact L.zy _

lemma zy_right (L : LowerData h) (Φ : GS h 3) (z : V) :
    three Φ z L.D.β L.D.τ = L.u * three Φ z L.D.τ L.D.α + L.v * three Φ z L.D.β L.D.α :=
  L.zy _

lemma yy_left (L : LowerData h) (Φ : GS h 3) (z : V) :
    three Φ L.D.τ L.D.τ z = L.m * three Φ L.D.τ L.D.α z + L.n * three Φ L.D.β L.D.α z := by
  simp only [three_right]
  exact L.yy _

lemma yy_right (L : LowerData h) (Φ : GS h 3) (z : V) :
    three Φ z L.D.τ L.D.τ = L.m * three Φ z L.D.τ L.D.α + L.n * three Φ z L.D.β L.D.α :=
  L.yy _

lemma xxf (L : LowerData h) (Φ : GS h 3) (z : V) :
    three Φ L.D.α L.D.α z = 0 := vanish_first _ _ (L.D.alpha_square L.eqA) _ _

lemma xxl (L : LowerData h) (Φ : GS h 3) (z : V) :
    three Φ z L.D.α L.D.α = 0 := L.xx _

lemma zzf (L : LowerData h) (Φ : GS h 3) (z : V) :
    three Φ L.D.β L.D.β z = 0 := vanish_first _ _ (L.D.beta_square L.eqB) _ _

lemma zzl (L : LowerData h) (Φ : GS h 3) (z : V) :
    three Φ z L.D.β L.D.β = 0 := L.zz _

lemma zyx (L : LowerData h) (Φ : GS h 3) : three Φ L.D.β L.D.τ L.D.α = 0 := by
  rw [L.zy_left,L.xxl,L.xxl,mul_zero,mul_zero,add_zero]

lemma yyx (L : LowerData h) (Φ : GS h 3) : three Φ L.D.τ L.D.τ L.D.α = 0 := by
  rw [L.yy_left,L.xxl,L.xxl,mul_zero,mul_zero,add_zero]

lemma zyy (L : LowerData h) (Φ : GS h 3) : three Φ L.D.β L.D.τ L.D.τ = 0 := by
  rw [L.yy_right,L.zyx,L.zzf,mul_zero,mul_zero,add_zero]

lemma rel_one (L : LowerData h) (Φ : GS h 3) :
    L.u * three Φ L.D.τ L.D.α L.D.τ + L.v * three Φ L.D.β L.D.α L.D.τ = 0 :=
  (L.zy_left Φ L.D.τ).symm.trans (L.zyy Φ)

lemma rel_two (L : LowerData h) (Φ : GS h 3) :
    L.n * three Φ L.D.τ L.D.β L.D.α =
      L.m * three Φ L.D.τ L.D.α L.D.τ + L.n * three Φ L.D.β L.D.α L.D.τ := by
  have he := L.yy_right Φ L.D.τ
  rw [L.yy_left,L.yyx,mul_zero,zero_add] at he
  exact he.symm

lemma rel_three (L : LowerData h) (Φ : GS h 3) :
    L.u * L.n * three Φ L.D.τ L.D.β L.D.α =
      (L.u*L.n-L.m*L.v) * three Φ L.D.β L.D.α L.D.τ := by
  linear_combination L.u * L.rel_two Φ + L.m * L.rel_one Φ

lemma zxyx (L : LowerData h) (Φ : GS h 4) :
    four Φ L.D.β L.D.α L.D.τ L.D.α = 0 := by
  have he := L.rel_three (rightCut h 3 L.D.α Φ)
  rw [← four_right,← four_right] at he
  have hh : four Φ L.D.τ L.D.β L.D.α L.D.α = 0 := L.xxl _ _
  rw [hh,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left L.determinant_ne

lemma yyxy (L : LowerData h) (Φ : GS h 4) :
    four Φ L.D.τ L.D.τ L.D.α L.D.τ = 0 :=
  append_zero L.yyx Φ _

lemma yzxy (L : LowerData h) (Φ : GS h 4) :
    four Φ L.D.τ L.D.β L.D.α L.D.τ = 0 := by
  have he : L.u * four Φ L.D.τ L.D.τ L.D.α L.D.τ +
      L.v * four Φ L.D.τ L.D.β L.D.α L.D.τ = 0 := L.rel_one _
  rw [L.yyxy,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left L.v_ne

lemma zxyy (L : LowerData h) (Φ : GS h 4) :
    four Φ L.D.β L.D.α L.D.τ L.D.τ = 0 := by
  have he := L.rel_three (rightCut h 3 L.D.τ Φ)
  rw [← four_right,← four_right,L.yzxy,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left L.determinant_ne

lemma zxzx (L : LowerData h) (Φ : GS h 4) :
    four Φ L.D.β L.D.α L.D.β L.D.α = 0 := by
  have he : four Φ L.D.β L.D.α L.D.τ L.D.τ =
      L.m * four Φ L.D.β L.D.α L.D.τ L.D.α +
      L.n * four Φ L.D.β L.D.α L.D.β L.D.α := L.yy _
  rw [L.zxyy,L.zxyx,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left L.n_ne

lemma remaining_col (L : LowerData h) (Φ : GS h 4) :
    lastEval L.D.α (asPair h (cut h 2 L.D.α (cut h 3 L.D.β Φ))) = 0 := by
  let Ψ := cut h 2 L.D.α (cut h 3 L.D.β Φ)
  apply L.D.ext
  · rw [map_zero,← word_two]
    exact L.xx Ψ
  · rw [map_zero,← word_two]
    exact L.zxyx Φ
  · rw [map_zero,← word_two]
    exact L.zxzx Φ

lemma remaining_strict (L : LowerData h) (Φ : GS h 4) :
    asPair h (cut h 2 L.D.α (cut h 3 L.D.β Φ)) ∈ L.D.strictPart :=
  L.D.strict_right (asPair_mem _ _) (L.remaining_col Φ)

lemma remaining_row (L : LowerData h) (Φ : GS h 4) :
    firstEval L.D.τ (asPair h (cut h 2 L.D.α (cut h 3 L.D.β Φ))) ∈ ray L.D.b :=
  L.D.middle_image (L.D.first_kernel ▸ L.remaining_strict Φ)

end
end LowerData
end QBranch
end PU2
