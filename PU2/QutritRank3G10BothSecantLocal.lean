module

public import PU2.QutritRank3G10BothSecantPaths

@[expose] public section


/-!
# The left equations for the end test

A contraction starting with the two prescribed letters has to use
the covector X on the first plane. Furthermore its remaining
tensor admits a lift U satisfying W U = 0 and c Λ U = (1-b) T.
All operations are first-site or last-site contractions.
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

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma W_binary {H : GS h (n+2)} (hz : cut h (n+1) z H = 0) :
    cut h n (W E b) (cut h (n+1) E.x H) = 0 := by
  rw [(D.slots H).xw,hz,map_zero,smul_zero]

lemma lam_binary {H : GS h (n+2)} (hz : cut h (n+1) z H = 0) :
    cut h n (lam E p q) (cut h (n+1) E.x H) =
      cut h n E.y (cut h (n+1) E.y H) := by
  have hw := D.W_binary hz
  have hy := (D.slots H).wy
  rw [hz,sub_zero,map_sub,map_smul] at hy
  rw [cut_W] at hw
  rw [cut_lam]
  unfold σ at hy
  linear_combination (norm := module) -hy - p • hw

lemma y_z {Z : GS h (n+2)} (hy : cut h (n+1) E.y Z = 0) :
    cut h n E.y (cut h (n+1) z Z) + p • cut h n E.y (cut h (n+1) E.x Z) +
      σ b p q • cut h n z (cut h (n+1) E.x Z) = 0 := by
  have ht := (D.slots Z).wy
  rw [hy,map_sub,map_sub,map_zero,map_smul] at ht
  linear_combination (norm := module) -ht


lemma W_X (Z : GS h (n+2)) (s : ℂ) :
    cut h n (W E b) (cut h (n+1) (X E s) Z) =
    (c-s) • cut h n E.x (cut h (n+1) z Z) + s • cut h n E.y (cut h (n+1) z Z) := by
  rw [cut_X,map_add,map_smul,(D.slots Z).xw,cut_W,(D.slots Z).zz,smul_zero,sub_zero]
  module

lemma W_special (Z : GS h (n+2)) :
    cut h n (W E b) (cut h (n+1) (X E c) Z) =
    c • cut h n E.y (cut h (n+1) z Z) := by
  rw [D.W_X,sub_self,zero_smul,zero_add]

lemma X_injective {Z : GS h (n+4)} (hy : cut h (n+3) E.y Z = 0)
    (hx : cut h (n+3) (X E c) Z = 0) : Z = 0 := by
  have ht := D.W_special Z
  rw [hx,map_zero] at ht
  have he := Mixed.cancel (U := GS h (n+2)) D.nc ht.symm
  have hz : cut h (n+3) z Z = 0 := by
    apply D.simple_end
    apply mem_first.mpr
    intro t
    exact two_cuts_line E.nb E.yb E.zb E.forms.bc
      ((mem_D_iff _ _ _ _).mp (LinearMap.mem_ker.mpr he) t)
      ((mem_D_iff _ _ _ _).mp (LinearMap.mem_ker.mpr (D.slots Z).zz) t)
  rw [cut_X,hz,smul_zero,add_zero] at hx
  apply first_all
  intro w
  rw [← head_val,E.expand w,map_add,map_add,map_smul,map_smul,map_smul,
    head_val,head_val,head_val,hx,hy,hz,smul_zero,smul_zero,smul_zero,add_zero,add_zero]

section Initial
variable {Z : GS h (n+3)} {A : GS h (n+1)} {T : GS h n}

lemma gy (hy : cut h (n+2) E.y Z = 0) (ha : Begins (first E) (cut h (n+2) (X E s) Z) A) :
    (p*s-1) • cut h (n+1) E.y (cut h (n+2) z Z) = (p+σ b p q) • A := by
  have h₁ := ha E.y
  have h₂ := ha z
  rw [cut_X,map_add,map_smul,first,E.point_y,one_smul] at h₁
  rw [cut_X,map_add,map_smul,(D.slots Z).zz,smul_zero,add_zero,first,E.point_z,one_smul] at h₂
  linear_combination (norm := module) p • h₁ + σ b p q • h₂ - D.y_z hy

lemma gx (ha : Begins (first E) (cut h (n+2) (X E s) Z) A) :
    (c-s) • cut h (n+1) E.x (cut h (n+2) z Z) +
      s • cut h (n+1) E.y (cut h (n+2) z Z) = (1-b) • A := by
  rw [← D.W_X,ha,read_W,first,E.point_y,E.point_x,E.point_z,sub_zero,mul_one]

omit D in
lemma separated (ha : Begins E.a A T) (hn : T ≠ 0)
    {U : GS h (n+1)} (hw : cut h n (W E b) U = 0)
    (he : r • U = i • A) : r • U = 0 := by
  have hh := congrArg (cut h n (W E b)) he
  rw [map_smul,map_smul,hw,smul_zero,ha,read_W,E.ya,E.xa,E.za,mul_zero,sub_zero,
    sub_zero,one_smul] at hh
  rw [he,(smul_eq_zero.mp hh.symm).resolve_right hn,zero_smul]

lemma force_X (hp : p+σ b p q ≠ 0) (hy : cut h (n+2) E.y Z = 0)
    (ha : Begins (first E) (cut h (n+2) (X E s) Z) A)
    (ht : Begins E.a A T) (hn : T ≠ 0) : s = c := by
  have h₁ := D.gy hy ha
  have h₂ := D.gx ha
  have hh : p*s-1 ≠ 0 := by
    intro he
    rw [he,zero_smul] at h₁
    exact ht.nzero E.na hn (Mixed.cancel hp h₁.symm)
  have hu : ((p*s-1)*(c-s)) • cut h (n+1) E.x (cut h (n+2) z Z) =
      ((p*s-1)*(1-b)-s*(p+σ b p q)) • A := by
    linear_combination (norm := module) (p*s-1) • h₂ - s • h₁
  have h₃ := separated ht hn (D.W_binary (D.slots Z).zz) hu
  by_contra hs
  have hx := Mixed.cancel (U := GS h (n+1)) (mul_ne_zero hh (sub_ne_zero.mpr (Ne.symm hs))) h₃
  have hl := D.lam_binary (D.slots Z).zz
  rw [hx,map_zero] at hl
  have he := congrArg (cut h n E.y) h₁
  rw [map_smul,map_smul,← hl,smul_zero,ht,E.ya,one_smul] at he
  exact hn (Mixed.cancel hp he.symm)

lemma from_X (ha : Begins (first E) (cut h (n+2) (X E c) Z) A)
    (ht : Begins E.a A T) :
    cut h n (W E b) (cut h (n+1) E.x (cut h (n+2) z Z)) = 0 ∧
    c • cut h n (lam E p q) (cut h (n+1) E.x (cut h (n+2) z Z)) = (1-b) • T := by
  have h₂ := D.gx ha
  rw [sub_self,zero_smul,zero_add] at h₂
  refine ⟨D.W_binary (D.slots Z).zz,?_⟩
  rw [D.lam_binary (D.slots Z).zz,← map_smul,h₂,map_smul,ht,E.ya,one_smul]

lemma local_rank (ha : Begins (first E) (cut h (n+2) (X E c) Z) A)
    (ht : Begins E.a A T) (hn : T ≠ 0)
    (he : cut h (n+1) (W E b)
      (i • cut h (n+2) E.x Z + j • cut h (n+2) z Z) = 0) : i = 0 ∧ j = 0 := by
  have hh := (D.from_X ha ht).2
  have hg := D.gx ha
  rw [sub_self,zero_smul,zero_add] at hg
  rw [map_add,map_smul,map_smul,(D.slots Z).xw,cut_W,(D.slots Z).zz,smul_zero,sub_zero] at he
  have hl := congrArg (cut h n (lam E p q)) he
  have hk := congrArg (cut h n (lam E p q)) hg
  rw [map_smul,map_smul,ht,read_lam,E.xa,E.za,mul_zero,mul_zero,add_zero,
    zero_smul,smul_zero] at hk
  have hw := Mixed.cancel (U := GS h n) D.nc hk
  simp only [map_add,map_smul,map_sub,map_zero,hw,zero_sub] at hl
  have hdet : (i*c-j) • ((1-b) • T) = 0 := by
    rw [← hh]
    linear_combination (norm := module) c • hl
  have hne := sub_ne_zero.mpr D.tilt.symm
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp hdet).resolve_right (smul_ne_zero hne hn))
  subst j
  have hv : i • ((1-b) • A) = 0 := by
    rw [← hg]
    linear_combination (norm := module) he
  have hi := (smul_eq_zero.mp hv).resolve_right (smul_ne_zero hne (ht.nzero E.na hn))
  exact ⟨hi,by rw [hi,zero_mul]⟩

end Initial


/-! ## The constraint on the shorter word

Eliminate the first site of U directly. In particular no extension
of a linear inverse from the range of a singular map is required. -/

section Shorter
variable {U : GS h (n+3)} {T : GS h (n+2)}

lemma yz_relation (hw : cut h (n+2) (W E b) U = 0)
    (hl : c • cut h (n+2) (lam E p q) U = (1-b) • T)
    (hy : cut h (n+1) E.y T = 0) :
    (c*K b p q) • cut h (n+1) E.y (cut h (n+2) z U) =
      (σ b p q*(1-b)) • cut h (n+1) z T := by
  rw [cut_W] at hw
  have he : cut h (n+2) E.y U =
      cut h (n+2) E.x U + b • cut h (n+2) z U := by
    linear_combination (norm := module) hw
  have hh := (D.slots U).wy
  rw [he,map_sub,map_sub,map_add,map_smul,map_smul] at hh
  have h₁ := congrArg (cut h (n+1) E.y) hl
  have h₂ := congrArg (cut h (n+1) z) hl
  rw [cut_lam,map_smul,map_smul,map_add,map_smul,map_smul,hy,smul_zero] at h₁
  rw [cut_lam,map_smul,map_smul,map_add,map_smul,map_smul,(D.slots U).zz,
    smul_zero,add_zero] at h₂
  unfold K
  linear_combination (norm := module) (p*c) • hh + (p-1) • h₁ + σ b p q • h₂

lemma xz_relation (hl : c • cut h (n+2) (lam E p q) U = (1-b) • T)
    (hy : cut h (n+1) E.y T = 0) :
    (c*(p*c-q)) • cut h (n+1) E.x (cut h (n+2) z U) +
      (c*q) • cut h (n+1) E.y (cut h (n+2) z U) =
    (1-b) • (-cut h (n+1) E.x T - b • cut h (n+1) z T) := by
  have he := congrArg (cut h (n+1) (W E b)) hl
  rw [cut_lam,map_smul,map_smul,map_add,map_smul,map_smul,(D.slots U).xw,cut_W,
    (D.slots U).zz,smul_zero,sub_zero,cut_W,hy,zero_sub] at he
  linear_combination (norm := module) he

lemma Q_elimination (hw : cut h (n+2) (W E b) U = 0)
    (hl : c • cut h (n+2) (lam E p q) U = (1-b) • T)
    (hy : cut h (n+1) E.y T = 0) :
    cut h n (W E b) (K b p q • cut h (n+1) E.x T +
      (K b p q*b + q*σ b p q) • cut h (n+1) z T) = 0 := by
  have he : (1-b) • (K b p q • cut h (n+1) E.x T +
      (K b p q*b + q*σ b p q) • cut h (n+1) z T) =
      (-K b p q*c*(p*c-q)) • cut h (n+1) E.x (cut h (n+2) z U) := by
    linear_combination (norm := module) K b p q • D.xz_relation hl hy -
      q • D.yz_relation hw hl hy
  apply Mixed.cancel (sub_ne_zero.mpr D.tilt.symm)
  rw [← map_smul,he,map_smul,D.W_binary (D.slots U).zz,smul_zero]

end Shorter

/-- The last two sites on the projected word need not be specified.
It suffices that the shorter word T occurs as any nonzero last
slice of the long word after two further last contractions. -/
lemma shorter_obstruction {Z : GS h (n+6)} {A : GS h (n+4)} {T : GS h (n+3)}
    {B : GS h (n+1)} {S : GS h n}
    (ha : Begins (first E) (cut h (n+5) (X E c) Z) A) (ht : Begins E.a A T)
    (hy : cut h (n+2) E.y T = 0)
    (hb : Begins (first E) (cut h (n+2) (X E c) T) B) (hs : Begins E.a B S)
    (hn : S ≠ 0) : False := by
  obtain ⟨hw,hl⟩ := D.from_X ha ht
  have he := D.Q_elimination hw hl hy
  exact D.K_ne (D.local_rank hb hs hn he).1

lemma X_first {Z : GS h (n+3)} {A : GS h (n+1)} {T : GS h n}
    (hp : p+σ b p q ≠ 0) (hy : cut h (n+2) E.y Z = 0)
    (ha : Begins (first E) (cut h (n+2) x Z) A)
    (ht : Begins E.a A T) (hn : T ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧ cut h (n+2) (X E c) Z = d • cut h (n+2) x Z := by
  let i := ev E.b x
  let j := ev E.d x
  have h₀ : cut h (n+2) x Z =
      i • cut h (n+2) E.x Z + j • cut h (n+2) z Z := by
    rw [← head_val,E.expand x,map_add,map_add,map_smul,map_smul,map_smul,
      head_val,head_val,head_val,hy,smul_zero,add_zero]
  have hi : i ≠ 0 := by
    intro he
    have hh := ha z
    rw [h₀,he,zero_smul,zero_add,map_smul,(D.slots Z).zz,smul_zero,first,E.point_z,
      one_smul] at hh
    exact ht.nzero E.na hn hh.symm
  have he : cut h (n+2) (X E (i⁻¹*j)) Z = i⁻¹ • cut h (n+2) x Z := by
    rw [cut_X,h₀,smul_add,inv_smul_smul₀ hi,smul_smul]
  have hs := ha.scale i⁻¹
  rw [← he] at hs
  have hj := D.force_X hp hy hs (ht.scale i⁻¹) (smul_ne_zero (inv_ne_zero hi) hn)
  rw [hj] at he
  exact ⟨_,inv_ne_zero hi,he⟩

end Chart

/-! ## Double last contractions -/

def twice (h : TwoQuditOp 3) (n : ℕ) (x y : V) :
    GS h (n+2) →ₗ[ℂ] GS h n :=
  (rightCut h n y).comp (rightCut h (n+1) x)

lemma twice_cut (Φ : GS h (n+3)) (x y u : V) :
    cut h n u (twice h (n+1) x y Φ) = twice h n x y (cut h (n+2) u Φ) := by
  rw [twice,twice,LinearMap.comp_apply,LinearMap.comp_apply,cuts_commute,cuts_commute]

lemma Begins.twice_last {Φ : GS h (n+3)} {Ψ : GS h (n+2)}
    (he : Begins u Φ Ψ) (x y : V) :
    Begins u (twice h (n+1) x y Φ) (twice h n x y Ψ) := (he.later x).later y

lemma pair_last {Φ : GS h (n+2)} {Ψ : GS h (n+1)} {T : GS h n}
    (he : Ends u Φ Ψ) (hf : Ends v Ψ T) (x y : V) :
    twice h n x y Φ = (ev x u * ev y v) • T := by
  rw [twice,LinearMap.comp_apply,he,map_smul,hf,smul_smul]

lemma Chart.repeat {Z : GS h (n+7)} {A : GS h (n+5)} {T : GS h (n+4)}
    (D : Chart h z E b c p q)
    (ha : Begins (first E) (cut h (n+6) (X E c) Z) A) (ht : Begins E.a A T)
    (hn : T ≠ 0) (hy : cut h (n+3) E.y T = 0)
    (he : T = twice h (n+4) x y (rightCut h (n+6) w Z)) : False := by
  have hh := (ha.later w).twice_last x y
  rw [← cuts_commute,← twice_cut,← he] at hh
  have hg := (ht.later w).twice_last x y
  apply D.shorter_obstruction ha ht hy hh hg
  intro hz
  exact hn (D.X_injective hy (hh.zero (hg.zero hz)))


lemma twice_scale (Φ : GS h (n+3)) (x y w : V) (a : ℂ) :
    twice h n x y (rightCut h (n+2) (a • w) Φ) =
      a • twice h n x y (rightCut h (n+2) w Φ) := by
  rw [← tail_val,map_smul,map_smul,tail_val]

lemma twice_first_plane {Φ : GS h (n+4)} (hz : cut h (n+3) u Φ = 0) (w x y : V) :
    cut h n u (twice h (n+1) x y (rightCut h (n+3) w Φ)) = 0 := by
  rw [twice_cut,cuts_commute,hz,map_zero,map_zero]

/-- If a first contraction starts on the two special rays, its
remainder cannot come from three last contractions. -/
theorem Chart.exclusion {Z : GS h (n+7)} {A : GS h (n+5)} {T : GS h (n+4)}
    (D : Chart h z E b c p q) (hp : p+σ b p q ≠ 0)
    (hy : cut h (n+6) E.y Z = 0)
    (ha : Begins (first E) (cut h (n+6) u Z) A) (ht : Begins E.a A T)
    (he : T = twice h (n+4) x y (rightCut h (n+6) w Z)) : T = 0 := by
  by_contra hn
  obtain ⟨d,hd,hh⟩ := D.X_first hp hy ha ht hn
  have hg := ha.scale d
  rw [← hh] at hg
  have ht' : cut h (n+3) E.y (d • T) = 0 := by
    rw [he,map_smul,twice_first_plane hy,smul_zero]
  apply D.repeat hg (ht.scale d) (smul_ne_zero hd hn) ht' (w := d • w) (x := x) (y := y)
  rw [twice_scale,he]

theorem Chart.exclusion_scaled {Z : GS h (n+7)} {A : GS h (n+5)} {T : GS h (n+4)}
    (D : Chart h z E b c p q) (hp : p+σ b p q ≠ 0)
    (hy : cut h (n+6) E.y Z = 0) (d : ℂ)
    (ha : Begins (first E) (d • cut h (n+6) u Z) A) (ht : Begins E.a A T)
    (he : T = twice h (n+4) x y (rightCut h (n+6) w Z)) :
    d • cut h (n+6) u Z = 0 := by
  have hh : cut h (n+6) (d • u) Z = d • cut h (n+6) u Z :=
    (headCut Z).map_smul _ _
  rw [← hh] at ha ⊢
  exact ha.zero (ht.zero (D.exclusion hp hy ha ht he))

end Twin

namespace Twin
variable {E : Axes z} {b c p q d : ℂ}

/-- Projecting the two endpoint summands by the two final X
contractions gives disjoint images whenever the contraction of
the fixed right letters is invertible. No injectivity on the
initial summand is required. -/
theorem Chart.projected {Z : GS h (n+7)} {A : GS h (n+7)} {L : GS h (n+8)}
    (D : Chart h z E b c p q) (hp : p+σ b p q ≠ 0)
    (hy : cut h (n+6) E.y Z = 0) (hd : d ≠ 0)
    (ha : Begins (first E) L A) (ht : Begins E.a A (rightCut h (n+6) w Z))
    (he : twice h (n+6) x y L = d • cut h (n+6) u Z) :
    cut h (n+6) u Z = 0 := by
  have hh := ha.twice_last x y
  rw [he] at hh
  exact Mixed.cancel hd
    (D.exclusion_scaled hp hy d hh (ht.twice_last x y) rfl)

end Twin

end
end G10
end QR3
end PU2
