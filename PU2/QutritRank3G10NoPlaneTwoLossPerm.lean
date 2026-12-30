module

public import PU2.QutritRank3G10NoPlaneAffineWitness
public import PU2.QutritRank3G10NoPlaneAffineChart

@[expose] public section


/-!
# The two-loss case without a bridge

Both continuations then permute the Q points. The pole calculation
forces two displacement directions. In the pointwise fixed case these
would give a third fixed point on the predecessor conic. In the
transposed case the two scalar equations force an impossible chord.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
variable {A : Split h z}

/-- The linear form annihilating the chord of the Q's. -/
def weight (A : Split h z) := A.Q₁.1*A.Q₂.1

lemma chord_rel (H : Hard h) (A : Split h z) :
    A.Q₁.1 - A.Q₂.1 + A.weight*(A.Q₁.2-A.Q₂.2) = 0 := by
  unfold weight
  have h₁ : A.Q₁.1*A.Q₁.2 = 1 := A.conicQ₁ (H.both A).2
  have h₂ : A.Q₂.1*A.Q₂.2 = 1 := A.conicQ₂ (H.both A).1
  linear_combination A.Q₂.1 * h₁ - A.Q₁.1 * h₂

def Permutes (A : Split h z) : Prop :=
  (A.move A.Q₁ = A.Q₁ ∧ A.move A.Q₂ = A.Q₂) ∨
  (A.move A.Q₁ = A.Q₂ ∧ A.move A.Q₂ = A.Q₁)

lemma perm_relation (H : Hard h) (hp : A.Permutes) :
    A.D*(A.a+A.weight*A.c)*A.weight = A.B*(A.b+A.weight*A.d) := by
  have he := chord_rel H A
  have hf : (A.move A.Q₁).1 - (A.move A.Q₂).1 +
      A.weight*((A.move A.Q₁).2-(A.move A.Q₂).2) = 0 := by
    rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]; exact he
    · rw [h₁,h₂]
      linear_combination -he
  have hn : A.Q₁.2 - A.Q₂.2 ≠ 0 := sub_ne_zero.mpr (fun e =>
    A.Q_ne (H.both A).1 (point_ext' (A.conicQ₁ (H.both A).2) (A.conicQ₂ (H.both A).1) e))
  dsimp only [move,aff] at hf
  apply mul_right_cancel₀ hn
  linear_combination A.D*(A.a+A.weight*A.c)*he - hf


lemma chord_nonzero (H : Hard h) (hp : A.Permutes) :
    A.a+A.weight*A.c ≠ 0 ∧ A.b+A.weight*A.d ≠ 0 := by
  have he := perm_relation H hp
  have hn : A.weight ≠ 0 := mul_ne_zero (conic_fst (A.conicQ₁ (H.both A).2))
    (conic_fst (A.conicQ₂ (H.both A).1))
  have hx : A.a+A.weight*A.c ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_mul] at he
    have hy := (mul_eq_zero.mp he.symm).resolve_left A.B0
    exact A.delta0 (by unfold delta; linear_combination A.d*h - A.c*hy)
  refine ⟨hx,?_⟩
  intro h
  rw [h,mul_zero] at he
  exact mul_ne_zero (mul_ne_zero A.D0 hx) hn he

lemma perm_nonzero (H : Hard h) (hp : A.Permutes) {s : ℂ}
    (hs : s = A.Q₁.1 ∨ s = A.Q₂.1) :
    dot (1,A.Q₁.1) (A.image (1,s) A.Q₂.1) ≠ 0 := by
  have he := perm_relation H hp
  obtain ⟨hx,hy⟩ := chord_nonzero H hp
  intro hh
  rw [A.image_perp] at hh
  have hv : A.a+A.weight*A.c + s*(A.b+A.weight*A.d) = 0 := by
    unfold weight
    linear_combination hh
  have hz : A.B + A.D*A.weight*s = 0 := by
    apply mul_left_cancel₀ hx
    linear_combination s*he + A.B*hv
  rcases hs with rfl|rfl
  · have hu : A.Q₁.1*(A.D*A.a) = A.B*A.c := div_mul_cancel₀ _ (mul_ne_zero A.D0 A.a0)
    apply hx
    apply mul_left_cancel₀ A.B0
    linear_combination A.a*hz - A.weight*hu
  · have hu : A.Q₂.1*(A.D*A.b) = A.B*A.d :=
      div_mul_cancel₀ _ (mul_ne_zero A.D0 (H.both A).1)
    apply hy
    apply mul_left_cancel₀ A.B0
    linear_combination A.b*hz - A.weight*hu

lemma perm_fixed_left (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (hq : A.move A.Q₁ = A.Q₁) (ht : A.move A.Q₂ = A.Q₂) :
    along A.a A.c (A.move A.P₁) A.P₁ := by
  obtain ⟨_,hp,hn⟩ := A.left_witness H h₁ h₂
    (perm_nonzero H (A := A) (Or.inl ⟨hq,ht⟩) (Or.inl rfl)) hq ht
  exact A.pole₁₁ H h₁ hp hq hn

lemma perm_swap_left (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (hq : A.move A.Q₁ = A.Q₂) (ht : A.move A.Q₂ = A.Q₁) :
    along A.a A.c (A.move A.P₂) A.P₁ := by
  obtain ⟨_,hp,hn⟩ := A.left_cross H h₁
    (perm_nonzero H (A := A) (Or.inr ⟨hq,ht⟩) (Or.inr rfl)) hq
  exact A.pole₂₁ H h₂ hp ht hn

lemma perm_fixed_right (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (hq : A.move A.Q₁ = A.Q₁) (ht : A.move A.Q₂ = A.Q₂) :
    along A.b A.d (A.move A.P₂) A.P₂ := by
  have he := perm_fixed_left (A := A.swap) H (mt A.swap_good₁.mp h₂) (mt A.swap_good₂.mp h₁)
    (by rw [A.swap_Q₁,A.swap_move,ht]) (by rw [A.swap_Q₂,A.swap_move,hq])
  rw [A.swap_a,A.swap_c,A.swap_P₁,A.swap_move] at he
  exact swap_along.mpr he

lemma perm_swap_right (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (hq : A.move A.Q₁ = A.Q₂) (ht : A.move A.Q₂ = A.Q₁) :
    along A.b A.d (A.move A.P₁) A.P₂ := by
  have he := perm_swap_left (A := A.swap) H (mt A.swap_good₁.mp h₂) (mt A.swap_good₂.mp h₁)
    (by rw [A.swap_Q₁,A.swap_Q₂,A.swap_move,ht]) (by rw [A.swap_Q₂,A.swap_Q₁,A.swap_move,hq])
  rw [A.swap_a,A.swap_c,A.swap_P₁,A.swap_P₂,A.swap_move] at he
  exact swap_along.mpr he

end Split


namespace Chart
variable (S : Chart)

def E := -S.k/(S.c*S.d)
def L₁ := 1 - S.c
def L₂ := S.c/S.d - S.d
def J := S.l*(S.d-S.c)

lemma E0 : S.E ≠ 0 := div_ne_zero (neg_ne_zero.mpr S.hk) (mul_ne_zero S.hc S.hd)

lemma fix_E (he : S.d*S.E-S.c = S.E*(S.E-1)) :
    S.d-S.c = (S.E-1)*(S.E-S.d) := by linear_combination he

lemma chord₁ : S.P₁.2-S.Q₁.2 = S.d*S.E*S.L₁ := by
  have hc := S.hc
  have hd := S.hd
  dsimp only [P₁,Q₁,P,E,L₁]
  field_simp
  ring

lemma chord₂ : S.P₂.2-S.Q₂.2 = S.d*S.E*S.L₂ := by
  have hc := S.hc
  have hd := S.hd
  dsimp only [P₂,Q₂,P,E,L₂]
  field_simp
  ring

lemma J₁ {x y : Bi} {L : ℂ} (hy : S.T y = S.Q₁) (hd : x.2-y.2 = S.d*S.E*L)
    (ht : (S.T x).2-S.P₁.2 = S.c*((S.T x).1-S.P₁.1))
    (he : S.d*S.E-S.c = S.E*(S.E-1)) :
    S.J*S.d*L = (S.E-1)*S.L₁ := by
  have hh : (S.T x).2-(S.T y).2-S.c*((S.T x).1-(S.T y).1) = S.J*(x.2-y.2) := by
    dsimp only [T,J]
    ring
  have hx : S.P₁.1-S.Q₁.1 = S.L₁ := rfl
  rw [hy,hd] at hh
  apply mul_left_cancel₀ S.E0
  linear_combination ht - hh + S.chord₁ - S.c*hx + S.L₁*he

lemma J₂ {x y : Bi} {L : ℂ} (hy : S.T y = S.Q₂) (hd : x.1-y.1 = L)
    (ht : (S.T x).2-S.P₂.2 = S.d*((S.T x).1-S.P₂.1)) :
    S.J*L = S.d*(S.E-1)*S.L₂ := by
  have hh : (S.T x).2-(S.T y).2-S.d*((S.T x).1-(S.T y).1) = S.J*(x.1-y.1) := by
    dsimp only [T,J]
    ring
  have hx : S.P₂.1-S.Q₂.1 = S.L₂ := rfl
  rw [hy,hd] at hh
  linear_combination ht - hh + S.chord₂ - S.d*hx

lemma lengths (h₁ : S.Q₁ ≠ S.P₁) (h₂ : S.Q₂ ≠ S.P₂) :
    S.L₁ ≠ 0 ∧ S.L₂ ≠ 0 := by
  constructor
  · exact sub_ne_zero.mpr (fun h => h₁ (congrArg S.P h.symm))
  · exact sub_ne_zero.mpr (fun h => h₂ (congrArg S.P h.symm))

lemma E_ne (he : S.d*S.E-S.c = S.E*(S.E-1)) : S.E-1 ≠ 0 := by
  intro h₀
  rw [sub_eq_zero.mp h₀] at he
  exact S.ne (by linear_combination -he)

lemma J_sq (he : S.d*S.E-S.c = S.E*(S.E-1)) (hd : S.d ≠ 1) (hn : S.l*(S.E-1) = -1)
    (hJ : S.J^2 = (S.E-1)^2) : S.J = S.E-1 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hJ with h|h
  · exact h
  unfold J at h
  have he' := S.fix_E he
  have ht : (S.d-1)*(S.E-1) = 0 := by
    linear_combination (S.E-1)*h - (S.d-S.c)*hn + he'
  exact (mul_ne_zero (sub_ne_zero.mpr hd) (S.E_ne he) ht).elim

lemma perm_fix (h₁ : S.T S.Q₁ = S.Q₁) (h₂ : S.T S.Q₂ = S.Q₂)
    (h₃ : (S.T S.P₁).2-S.P₁.2 = S.c*((S.T S.P₁).1-S.P₁.1))
    (h₄ : (S.T S.P₂).2-S.P₂.2 = S.d*((S.T S.P₂).1-S.P₂.1))
    (hl : S.L₁ ≠ 0 ∧ S.L₂ ≠ 0) (hd : S.d ≠ 1) : False := by
  have he : S.d*S.E-S.c = S.E*(S.E-1) := S.image_chord S.hc S.hd S.hc S.hd S.ne h₁ h₂
  have hm : S.l*(S.E-1) = 1 := S.fixed_slope S.hc S.hd S.ne h₁ h₂
  have hp := mul_right_cancel₀ hl.1 (S.J₁ h₁ S.chord₁ h₃ he)
  have hq := mul_right_cancel₀ hl.2 (S.J₂ h₂ rfl h₄)
  have hf : (S.d-1)*(S.E-1)*(S.d+1) = 0 := by
    linear_combination hp - S.d*hq
  have hv := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (sub_ne_zero.mpr hd) (S.E_ne he))
  have hg : S.d-S.c = S.d*(S.E-1)^2 := by
    unfold J at hq
    linear_combination (S.E-1)*hq - (S.d-S.c)*hm
  apply mul_ne_zero S.E0 (S.E_ne he)
  linear_combination (hg - S.fix_E he + S.E*(S.E-1)*hv) / 2

lemma perm_exchange (h₁ : S.T S.Q₁ = S.Q₂) (h₂ : S.T S.Q₂ = S.Q₁)
    (h₃ : (S.T S.P₂).2-S.P₁.2 = S.c*((S.T S.P₂).1-S.P₁.1))
    (h₄ : (S.T S.P₁).2-S.P₂.2 = S.d*((S.T S.P₁).1-S.P₂.1))
    (hl : S.L₁ ≠ 0 ∧ S.L₂ ≠ 0) (hd : S.d ≠ 1) : False := by
  have he : S.d*S.E-S.c = S.E*(S.E-1) := by
    have hh := S.image_chord S.hc S.hd S.hd S.hc S.ne h₁ h₂
    rwa [mul_comm S.d S.c] at hh
  have hm : S.l*(S.E-1) = -1 := S.swapped_slope S.hc S.hd S.ne h₁ h₂
  have hp := S.J₁ h₂ S.chord₂ h₃ he
  have hq := S.J₂ (L := S.L₁) h₁ rfl h₄
  have hh := S.J_sq he hd hm (by
    apply mul_right_cancel₀ hl.1
    linear_combination S.J*hq + (S.E-1)*hp)
  have hx : S.L₁ = S.d*S.L₂ := by
    rw [hh] at hq
    apply mul_left_cancel₀ (S.E_ne he)
    linear_combination hq
  have hg : S.d-S.c = -(S.E-1)^2 := by
    unfold J at hh
    linear_combination (S.d-S.c)*hm - (S.E-1)*hh
  have hd' : S.d = 2*S.E-1 := by
    apply mul_left_cancel₀ (S.E_ne he)
    linear_combination S.fix_E he - hg
  have hc : S.c = S.E^2 := by linear_combination S.E*hd' - he
  have hv : S.d*S.L₂ = S.c-S.d^2 := by
    unfold L₂
    rw [mul_sub,mul_div_cancel₀ _ S.hd,pow_two]
  unfold L₁ at hx
  apply pow_ne_zero 2 (S.E_ne he)
  linear_combination (hx + hv + 2*hc - (S.d+2*S.E-1)*hd') / 2

end Chart


namespace Split
variable {A : Split h z}

lemma perm_inputs (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (hn : A.move A.Q₁ ≠ A.P₂) (hn' : A.move A.Q₂ ≠ A.P₁) : A.Permutes := by
  have h₀ := (A.two_choices₁ H h₁ h₂).resolve_left hn
  have h₃ := (A.two_choices₂ H h₁ h₂).resolve_left hn'
  have he := A.move_inj.ne (A.Q_ne (H.both A).1)
  rcases h₀ with h|h
  · exact Or.inl ⟨h,h₃.resolve_left (fun hx => he (h.trans hx.symm))⟩
  · exact Or.inr ⟨h,h₃.resolve_right (fun hx => he (h.trans hx.symm))⟩

lemma Standard.no_perm (S : A.Standard) (H : Hard h) (h₁ : ¬ A.good₁) (h₂ : ¬ A.good₂)
    (hn : A.move A.Q₁ ≠ A.P₂) (hn' : A.move A.Q₂ ≠ A.P₁) : False := by
  obtain ⟨hb,hc⟩ := H.both A
  have hp := perm_inputs H h₁ h₂ hn hn'
  have ha := A.no_loop₁ hc hb
  have hb' := A.no_loop₂ hb hc
  have hq₁ : A.Q₁ ≠ A.P₁ ∧ A.Q₁ ≠ A.P₂ := by
    rcases hp with ⟨h,_⟩ | ⟨_,h⟩
    · rw [h] at ha hn
      exact ⟨ha,hn⟩
    · rw [h] at hb' hn'
      exact ⟨hn',hb'⟩
  have hq₂ : A.Q₂ ≠ A.P₁ ∧ A.Q₂ ≠ A.P₂ := by
    rcases hp with ⟨_,h⟩ | ⟨h,_⟩
    · rw [h] at hb' hn'
      exact ⟨hn',hb'⟩
    · rw [h] at ha hn
      exact ⟨ha,hn⟩
  have hq₁' := A.rescale_inj.ne hq₁.1
  have hq₂' := A.rescale_inj.ne hq₂.2
  have hq' := A.rescale_inj.ne hq₂.1
  rw [S.q₁,S.p₁] at hq₁'
  rw [S.q₂,S.p₂] at hq₂'
  rw [S.q₂,S.p₁] at hq'
  have hl := S.chart.lengths hq₁' hq₂'
  have hd : S.chart.d ≠ 1 := fun h => hq' (S.chart.d_one h).1.symm
  rcases hp with ⟨h,g⟩ | ⟨h,g⟩
  · apply S.chart.perm_fix (S.mq₁₁.mp h) (S.mq₂₂.mp g) _ _ hl hd
    · have he := S.along₁.mp (perm_fixed_left H h₁ h₂ h g)
      rwa [S.action,S.p₁] at he
    · have he := S.along₂.mp (perm_fixed_right H h₁ h₂ h g)
      rwa [S.action,S.p₂] at he
  · apply S.chart.perm_exchange (S.mq₁₂.mp h) (S.mq₂₁.mp g) _ _ hl hd
    · have he := S.along₁.mp (perm_swap_left H h₁ h₂ h g)
      rwa [S.action,S.p₁,S.p₂] at he
    · have he := S.along₂.mp (perm_swap_right H h₁ h₂ h g)
      rwa [S.action,S.p₁,S.p₂] at he

end Split

end
end PU2.QR3.G10NoPlane
