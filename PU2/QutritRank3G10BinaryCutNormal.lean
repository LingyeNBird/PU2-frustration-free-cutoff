module

public import PU2.QutritRank3G10BinaryCutRules

@[expose] public section


/-!
# Normal forms (51) and (55)

Make the coefficient of xx either zero or one in (51). When the
leading letter is z, its xx coefficient is nonzero. Scale z and shift
x to eliminate xz, then subtract the first rule and the square.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {R S : Pair} {E : Axes z} {d b c p q r : ℂ}

lemma table_shift (T : Table h z R S) (a b : ℂ) :
    Table h z (R - a • tensorVecQ z z) (S - b • tensorVecQ z z) := by
  refine ⟨T.sq,(rowSpaceQ h).sub_mem T.fst ((rowSpaceQ h).smul_mem _ T.sq.row),
    (rowSpaceQ h).sub_mem T.snd ((rowSpaceQ h).smul_mem _ T.sq.row),?_⟩
  intro i j k he
  have ht : (i-j*a-k*b) • tensorVecQ z z + j • R + k • S = 0 := by
    rw [← he]
    simp only [sub_smul,mul_smul,smul_sub]
    abel
  obtain ⟨hi,hj,hk⟩ := T.cancel _ _ _ ht
  rw [hj,hk,zero_mul,zero_mul,sub_zero,sub_zero] at hi
  exact ⟨hi,hj,hk⟩

lemma outer_unit (D : Outer h z E d b c p q r) (hd : d ≠ 0) :
    ∃ F : Axes z, F.a = E.a ∧ Outer h z F 1 b c (p/(d*d)) (q/d) (r/d) := by
  have hi : LinearIndependent ℂ ![d • E.x,z] := by
    apply LinearIndependent.pair_iff.mpr
    intro i j he
    rw [smul_smul] at he
    obtain ⟨h₁,h₂⟩ := LinearIndependent.pair_iff.mp E.forms.ac _ _ he
    exact ⟨(mul_eq_zero.mp h₁).resolve_right hd,h₂⟩
  obtain ⟨F,ha,hx,hy⟩ := axes_with_a hi (by rw [map_smul,E.ax,smul_zero]) E.az E.ay
  refine ⟨F,ha,D.only,?_,by rw [ha]; exact D.branch⟩
  have h₁ : rule F F.x 1 b c = d • rule E E.x d b c := by
    simp only [rule,binRow,hx,hy,tensor_scale_left,tensor_scale_right,one_smul]
    module
  have h₂ : rule F (F.y-z) (p/(d*d)) (q/d) (r/d) = rule E (E.y-z) p q r := by
    simp only [rule,binRow,hx,hy,tensor_scale_left,tensor_scale_right,smul_smul]
    rw [div_mul_cancel₀ _ (mul_ne_zero hd hd),div_mul_cancel₀ _ hd,div_mul_cancel₀ _ hd]
  rw [h₁,h₂]
  simpa only [one_smul] using OnlySquare.scale D.table hd (one_ne_zero : (1 : ℂ) ≠ 0)

lemma inner_nonzero (D : Inner h z E d b c p q r) : d ≠ 0 := by
  intro hd
  have H := D.only.sq
  have hh : rule E z d b c ∈ silent h z := by
    refine ⟨D.table.fst,?_⟩
    intro v hv
    simp [read_rule,readBin,hv,hd]
  obtain ⟨a,ha⟩ := H.base.proportional H.nz (silent_left H.row) H.factor.nz hh
  exact (by norm_num : (-1 : ℂ) ≠ 0) (D.table.cancel a (-1) 0
    (by rw [ha,neg_one_smul,zero_smul,add_zero,add_neg_cancel])).2.1


lemma inner_unit (D : Inner h z E d b c p q r) :
    ∃ w, ∃ F : Axes w, F.a = E.a ∧ ray z = ray w ∧
      Inner h w F 1 0 (c-b) (p-b) (d*q-b*p) (d*r-b*(c+p-b)) := by
  have hd := inner_nonzero D
  let w := d⁻¹ • z
  have hw : w ≠ 0 := smul_ne_zero (inv_ne_zero hd) E.nz
  have hr : ray z = ray w := (ray_scale (inv_ne_zero hd)).symm
  have hz : z = d • w := (smul_inv_smul₀ hd z).symm
  have hi : LinearIndependent ℂ ![E.x+b • w,w] := by
    have hi := li_of_ne_ray E.nx hw (fun h => ne_ray_of_li E.forms.ac (h.trans hr.symm))
    apply LinearIndependent.pair_iff.mpr
    intro u v he
    rw [smul_add,smul_smul,add_assoc,← add_smul] at he
    obtain ⟨hu,hv⟩ := LinearIndependent.pair_iff.mp hi _ _ he
    rw [hu,zero_mul,zero_add] at hv
    exact ⟨hu,hv⟩
  have he : ev E.a w = 0 := by unfold w; rw [map_smul,E.az,smul_zero]
  obtain ⟨F,ha,hx,hy⟩ := axes_with_a hi (a := E.a)
    (by rw [map_add,map_smul,E.ax,he,smul_zero,add_zero]) he E.ay
  have T := OnlySquare.scale D.table (inv_ne_zero hd) (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [one_smul] at T
  have T' := table_change T hw hr b
  let R₀ := tensorVecQ w E.y - binRow E.x w 1 b c
  have h₁ : d⁻¹ • rule E z d b c = R₀ := by
    rw [inv_smul_eq_iff₀ hd]
    simp only [rule,binRow,R₀,one_smul]
    simp only [show ∀ t : V, tensorVecQ z t = d • tensorVecQ w t from fun t => by rw [hz,tensor_scale_left],
      show ∀ t : V, tensorVecQ t z = d • tensorVecQ t w from fun t => by rw [hz,tensor_scale_right]]
    module
  rw [h₁] at T'
  have h₂ : rule F w 1 0 (c-b) = R₀ - (b*c) • tensorVecQ w w := by
    simp only [rule,binRow,R₀,hx,hy,tensor_add_left,tensor_add_right,tensor_scale_left,
      tensor_scale_right]
    module
  let P := p-b
  let Q := d*q-b*p
  let R := d*r-b*(c+p-b)
  have h₃ : rule F (F.y-F.x) P Q R =
      rule E (E.y-E.x) p q r - b • R₀ - (P*b^2 + (Q+R)*b) • tensorVecQ w w := by
    simp only [rule,binRow,R₀,hx,hy,P,Q,R]
    simp only [show ∀ t : V, tensorVecQ z t = d • tensorVecQ w t from fun t => by rw [hz,tensor_scale_left],
      show ∀ t : V, tensorVecQ t z = d • tensorVecQ t w from fun t => by rw [hz,tensor_scale_right]]
    simp only [tensor_add_left,tensor_add_right,tensor_scale_left,tensor_scale_right,tensor_sub_left]
    module
  refine ⟨w,F,ha,hr,only_rescale D.only hw hr,?_,by rw [ha]; exact D.branch⟩
  change Table h w (rule F w 1 0 (c-b)) (rule F (F.y-F.x) P Q R)
  rw [h₂,h₃]
  exact table_shift T' _ _

def Normal (h : TwoQuditOp 3) (z : V) (E : Axes z) : Prop :=
  (∃ d b c p q r, Outer h z E d b c p q r ∧ (d = 0 ∨ d = 1)) ∨
    (∃ c p q r, Inner h z E 1 0 c p q r)

theorem normalize_branch (A : OnlySquare h z) (ha : x ≠ 0) (hz : ev z x = 0)
    (hb : Branches h x) : ∃ w, ∃ E : Axes w, E.a = x ∧ ray z = ray w ∧ Normal h w E := by
  obtain ⟨w,E,_,_,ha',hr,H⟩ := branch_axes A ha hz hb
  obtain ⟨d,b,c,p,q,r,G⟩ := H.rules
  rcases G with G | G
  · by_cases hd : d = 0
    · exact ⟨w,E,ha',hr,Or.inl ⟨_,_,_,_,_,_,G,Or.inl hd⟩⟩
    obtain ⟨F,hF,D⟩ := outer_unit G hd
    exact ⟨w,F,hF.trans ha',hr,Or.inl ⟨_,_,_,_,_,_,D,Or.inr rfl⟩⟩
  obtain ⟨t,F,hF,ht,D⟩ := inner_unit G
  exact ⟨t,F,hF.trans ha',hr.trans ht,Or.inr ⟨_,_,_,_,D⟩⟩

end
end G10
end QR3
end PU2
