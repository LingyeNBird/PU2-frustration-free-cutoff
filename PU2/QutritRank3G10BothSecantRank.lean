module

public import PU2.QutritRank3G10BothSecantLines
public import PU2.QutritRank3G10BothKernelsException

@[expose] public section


/-!
# The five-site rank and the single surviving projection

The scalar projection is WR at an ordinary chord, and yR when the
pole is the fixed endpoint. If it vanishes the only possible row is
L, constrained to the terminal Q line. At positive additional length
this last freedom disappears as well.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Twin
open Secant Homogeneous
variable {E : Axes z} {b c p q i s l : ℂ} {θ : V}
local notation "x₁" => gen h E.x
local notation "y₁" => gen h E.y
local notation "z₁" => gen h z


structure Slice (h : TwoQuditOp 3) (z : V) (E : Axes z) (b c p q s i : ℂ) (θ : V) : Prop where
  chart : Chart h z E b c p q
  chord : Homogeneous.Chord b c p q s (slopeAt c p s i) i
  mode : (θ = W E b ∧ Independent b c p q s i) ∨ (s = 0 ∧ θ = E.y ∧ Pole b c p q i)

def take4 (h : TwoQuditOp 3) (n : ℕ) (E : Axes z) (u v : V) : GS h (n+4) →ₗ[ℂ] GS h n :=
  (cut h n v).comp ((cut h (n+1) u).comp ((cut h (n+2) z).comp (cut h (n+3) E.x)))

abbrev takeU (h : TwoQuditOp 3) (n : ℕ) (E : Axes z) := take4 h n E E.x z
abbrev takeT (h : TwoQuditOp 3) (n : ℕ) (E : Axes z) := take4 h n E E.y z
abbrev takeV (h : TwoQuditOp 3) (n : ℕ) (E : Axes z) := take4 h n E E.x E.x
abbrev takeR (h : TwoQuditOp 3) (n : ℕ) (E : Axes z) := take4 h n E E.y E.y
abbrev takeL (h : TwoQuditOp 3) (n : ℕ) (E : Axes z) := take4 h n E E.y E.x

def sample (h : TwoQuditOp 3) (n : ℕ) (E : Axes z) (θ : V) : GS h (n+5) →ₗ[ℂ] GS h n :=
  (cut h n θ).comp (takeR h (n+1) E)

def plane (E : Axes z) (c p s i : ℂ) := axis E s (slopeAt c p s i)

lemma sample_val (Φ : GS h (n+5)) (E : Axes z) (θ : V) :
    sample h n E θ Φ = cut h n θ (takeR h (n+1) E Φ) := rfl

lemma take_atom (Φ : GS h (n+4)) (u v : V) :
    atom h n (take4 h n E u v Φ) = atom h (n+4) Φ * x₁ * z₁ * gen h u * gen h v := by
  rw [atom_read,atom_read,atom_read,atom_read]
  rfl

lemma take_tail (Φ : GS h (n+5)) (u v w : V) :
    take4 h n E u v (rightCut h (n+4) w Φ) = rightCut h n w (take4 h (n+1) E u v Φ) := by
  simp only [take4,LinearMap.comp_apply,cuts_commute]

lemma sample_tail (Φ : GS h (n+6)) (E : Axes z) (θ w : V) :
    sample h n E θ (rightCut h (n+5) w Φ) = rightCut h n w (sample h (n+1) E θ Φ) := by
  rw [sample_val,sample_val,takeR,takeR,take_tail,cuts_commute]

lemma gen_lam : gen h (lam E p q) = Secant.lam x₁ z₁ p q := by
  rw [lam,map_add,map_smul,map_smul]
  rfl

lemma gen_W : gen h (W E b) = Secant.W x₁ y₁ z₁ 1 b := by
  rw [W,map_sub,map_sub,map_smul,Secant.W,one_smul]

section Algebra
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z U V T L R S : F}


lemma neutral (H : ScalarRows X Y Z U V T L R S b c p q)
    (hp : p*c-q ≠ 0) (hk : K b p q ≠ 0)
    (h₁ : TestsAt X Y Z T L R (b*s-q) b c p q (p-s) i)
    (h₂ : TestsAt X Y Z T L R (b*s-q) b c p q (p-s) 0)
    (he : (Independent b c p q s i ∧ R*Secant.W X Y Z 1 b = 0) ∨
         (s = 0 ∧ Pole b c p q i ∧ R*Y = 0)) :
    U*X = 0 ∧ U*Y = 0 ∧ T*X = 0 ∧ T*Y = 0 ∧ R*Y = 0 := by
  rcases he with ⟨J,hf⟩|⟨rfl,J,hy⟩
  · obtain ⟨hx,ht,hh,hy⟩ := Line.separate (H.line h₁) (H.line h₂) J hf
    exact ⟨(H.input hp hk hf hh).1,(H.input hp hk hf hh).2,hx,ht,hy⟩
  obtain ⟨hx,ht,hf,hh⟩ := line_pair J (H.line h₁) (H.line h₂) hy
  exact ⟨(H.input hp hk hf hh).1,(H.input hp hk hf hh).2,hx,ht,hy⟩

lemma last_vanish (hp : p ≠ 0) (hw : L*Secant.W X Y Z 1 b = 0)
    (hl : L*Secant.lam X Z p q = 0) (hz : L*Z = 0) : L*X = 0 ∧ L*Y = 0 := by
  rw [Secant.lam,mul_add,mul_smul_comm,mul_smul_comm,hz,smul_zero,add_zero] at hl
  have hx := Graded.Cubic.cancel_scale hp hl
  rw [Secant.W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,hx,hz,smul_zero,smul_zero,
    sub_zero,sub_zero] at hw
  exact ⟨hx,hw⟩

end Algebra

namespace Slice
variable (J : Slice h z E b c p q s i θ)
include J

lemma rows_zero {U V T L R S : WAlg h}
    (H : ScalarRows x₁ y₁ z₁ U V T L R S b c p q)
    (h₁ : TestsAt x₁ y₁ z₁ T L R (b*s-q) b c p q (p-s) i)
    (h₂ : TestsAt x₁ y₁ z₁ T L R (b*s-q) b c p q (p-s) 0)
    (hu : Grade h (n+1) U) (hv : Grade h (n+1) V) (ht : Grade h (n+1) T)
    (hf : R*gen h θ = 0) : U = 0 ∧ V = 0 ∧ T = 0 ∧
      L*Secant.W x₁ y₁ z₁ 1 b = 0 ∧ L*Secant.lam x₁ z₁ p q = 0 := by
  have H₀ : (Independent b c p q s i ∧ R*Secant.W x₁ y₁ z₁ 1 b = 0) ∨
      (s = 0 ∧ Pole b c p q i ∧ R*y₁ = 0) := by
    rcases J.mode with ⟨hθ,hj⟩|⟨hs,hθ,hj⟩
    · rw [hθ,gen_W] at hf
      exact Or.inl ⟨hj,hf⟩
    rw [hθ] at hf
    exact Or.inr ⟨hs,hj,hf⟩
  obtain ⟨ux,uy,tx,ty,ry⟩ := neutral H J.chart.pc J.chart.K_ne h₁ h₂ H₀
  have u₀ := hu.detect E ux uy (Rows.uz H)
  have t₀ := ht.detect E tx ty (Rows.tz H)
  obtain ⟨hW,hL,hy,hrest⟩ := H.remaining J.chart.np u₀ t₀ ry
  have hd : Secant.det 1 b p q ≠ 0 := by
    rw [Secant.det,one_mul]
    exact sub_ne_zero.mpr (sub_ne_zero.mp J.chart.sig).symm
  exact ⟨u₀,detect_three hv hd hW hL hy,t₀,hrest⟩

lemma silent {Φ : GS h (n+5)} (hΦ : Φ ∈ D h (n+5) (plane E c p s i))
    (he : sample h n E θ Φ = 0) :
    takeU h (n+1) E Φ = 0 ∧ takeV h (n+1) E Φ = 0 ∧ takeT h (n+1) E Φ = 0 ∧
    cut h n (W E b) (takeL h (n+1) E Φ) = 0 ∧ cut h n (lam E p q) (takeL h (n+1) E Φ) = 0 := by
  let A := atom h (n+5) Φ
  have hU := (((of_atom Φ).step E.x).step z).step E.x
  have hM := (((of_atom Φ).step E.x).step z).step E.y
  have ht : rowR A x₁ y₁ z₁ * gen h θ = 0 := by
    have hh := (atom_zero _).mpr he
    rw [sample_val,← atom_read,takeR,take_atom] at hh
    exact hh
  obtain ⟨h₁,h₂⟩ := actual J.chart J.chord hΦ
  obtain ⟨hu,hv,ht',hw,hl⟩ := J.rows_zero (sites J.chart.law.laws A) h₁ h₂
    (hU.step z) (hU.step E.x) (hM.step z) ht
  refine ⟨(atom_zero _).mp ?_,(atom_zero _).mp ?_,(atom_zero _).mp ?_,
    (atom_zero _).mp ?_,(atom_zero _).mp ?_⟩
  · rw [takeU,take_atom]
    exact hu
  · rw [takeV,take_atom]
    exact hv
  · rw [takeT,take_atom]
    exact ht'
  · rw [← atom_read,takeL,take_atom,gen_W]
    exact hw
  rw [← atom_read,takeL,take_atom,gen_lam]
  exact hl

lemma recover {Φ : GS h (n+4)} (hΦ : Φ ∈ D h (n+4) (plane E c p s i))
    (hu : takeU h n E Φ = 0) (hv : takeV h n E Φ = 0)
    (ht : takeT h n E Φ = 0) (hl : takeL h n E Φ = 0) : Φ = 0 := by
  apply actual_recover J.chart J.chord hΦ
  · rw [rowU,← take_atom,hu,map_zero]
  · rw [rowV,← take_atom,hv,map_zero]
  · rw [rowT,← take_atom,ht,map_zero]
  rw [rowL,← take_atom,hl,map_zero]

lemma injective_six {Φ : GS h (n+6)} (hΦ : Φ ∈ D h (n+6) (plane E c p s i))
    (he : sample h (n+1) E θ Φ = 0) : Φ = 0 := by
  obtain ⟨hu,hv,ht,hw,hl⟩ := J.silent hΦ he
  exact J.recover hΦ hu hv ht (J.chart.detect_Q hw hl)


lemma final_five {Φ : GS h 5} (hΦ : Φ ∈ D h 5 (plane E c p s i))
    (he : sample h 0 E θ Φ = 0) (hz : cut h 0 z (takeL h 1 E Φ) = 0) : Φ = 0 := by
  obtain ⟨hu,hv,ht,hw,hl⟩ := J.silent hΦ he
  apply J.recover hΦ hu hv ht
  have hw' := (atom_zero _).mpr hw
  have hl' := (atom_zero _).mpr hl
  have hz' := (atom_zero _).mpr hz
  rw [← atom_read,gen_W] at hw'
  rw [← atom_read,gen_lam] at hl'
  rw [← atom_read] at hz'
  obtain ⟨hx,hy⟩ := last_vanish (F := WAlg h) J.chart.np hw' hl' hz'
  exact (atom_zero _).mp ((of_atom _).detect E hx hy hz')

theorem bound : finrank ℂ (D h 5 (plane E c p s i)) ≤ 2 := by
  let g := (sample h 0 E θ).prod ((cut h 0 z).comp (takeL h 1 E))
  let f := g.domRestrict (D h 5 (plane E c p s i))
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro Φ he
    exact Subtype.ext (J.final_five Φ.property (congrArg Prod.fst he) (congrArg Prod.snd he))
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,QCert.degree_zero] at he
  exact he

end Slice

lemma unit_last (i : Fin 3) (M : Pair) (j : Fin 3) :
    lastEval (unitV i) M j = M (j,i) := by
  simp [lastEval,unitV,Pi.single_apply]

lemma last_product {u v : V} {Ψ : GS h 2} (he : ev u v = 1)
    (hz : ∀ w, ev w v = 0 → rightCut h 1 w Ψ = 0) :
    tensorVecQ (asLetter h (rightCut h 1 u Ψ)) v ∈ opKerQ h := by
  have hh (w : V) : rightCut h 1 w Ψ = ev w v • rightCut h 1 u Ψ := by
    have ht : tailCut Ψ (w - ev w v • u) = 0 := hz _ (by
      rw [ev_diff,ev_comm (_ • _),map_smul,ev_comm v u,he,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul,sub_eq_zero] at ht
    exact ht
  have hm : asPair h Ψ = tensorVecQ (asLetter h (rightCut h 1 u Ψ)) v := by
    funext p
    rw [← unit_last p.2 (asPair h Ψ) p.1,right_eval_last,hh,map_smul,unit_eval]
    exact mul_comm _ _
  rw [← hm]
  exact asPair_mem _ _

lemma first_scalar (Φ : GS h 1) (u : V) : (cut h 0 u Φ).val ![] = ev u (asLetter h Φ) := by
  rw [cut_apply,ev_apply]
  exact Finset.sum_congr rfl fun i _ => by
    have he : Fin.cons i (![] : Fin 0 → Fin 3) = ![i] := by ext j; fin_cases j; rfl
    rw [he]
    rfl

lemma ground_zero {Φ : GS h 0} (he : Φ.val ![] = 0) : Φ = 0 := by
  apply Subtype.ext
  funext s
  rw [Subsingleton.elim s ![]]
  exact he

lemma ground_one {Φ : GS h 1} (he : Φ ≠ 0) : asLetter h Φ ≠ 0 :=
  fun hh => he (asLetter_inj _ (hh.trans (map_zero _).symm))

namespace Slice
variable (J : Slice h z E b c p q s i θ)
include J

lemma sample_nonzero {Φ : GS h 6} (hΦ : Φ ∈ D h 6 (plane E c p s i)) (hn : Φ ≠ 0) :
    asLetter h (sample h 1 E θ Φ) ≠ 0 :=
  ground_one (fun he => hn (J.injective_six hΦ he))

lemma kills {Φ : GS h 6} (hΦ : Φ ∈ D h 6 (plane E c p s i))
    (he : ev w (asLetter h (sample h 1 E θ Φ)) = 0) :
    rightCut h 1 w (takeU h 2 E Φ) = 0 ∧ rightCut h 1 w (takeV h 2 E Φ) = 0 ∧
    rightCut h 1 w (takeT h 2 E Φ) = 0 := by
  have ht : sample h 0 E θ (rightCut h 5 w Φ) = 0 := by
    rw [sample_tail,← Binary.single_right]
    exact ground_zero (by rw [first_scalar]; exact he)
  obtain ⟨hu,hv,hw,_⟩ := J.silent (Secant.right_mem hΦ w) ht
  simp only [takeU,takeV,takeT,take_tail] at hu hv hw
  exact ⟨hu,hv,hw⟩

theorem preimage {Φ : GS h 6} (hΦ : Φ ∈ D h 6 (plane E c p s i)) (hn : Φ ≠ 0) :
    ∃ (v : V) (Ψ : GS h 5), v = asLetter h (sample h 1 E θ Φ) ∧ v ≠ 0 ∧
      Ψ ∈ D h 5 (plane E c p s i) ∧ (sample h 0 E θ Ψ).val ![] = 1 ∧
      asLetter h (takeU h 1 E Ψ) ∈ pred h v ∧ asLetter h (takeV h 1 E Ψ) ∈ pred h v ∧
        asLetter h (takeT h 1 E Ψ) ∈ pred h v := by
  have hv := J.sample_nonzero hΦ hn
  obtain ⟨u,hu⟩ := ev_surjective hv 1
  rw [ev_comm] at hu
  refine ⟨_,rightCut h 5 u Φ,rfl,hv,Secant.right_mem hΦ u,?_,?_,?_,?_⟩
  · rw [sample_tail,← Binary.single_right,first_scalar,hu]
  · rw [takeU,take_tail]
    exact last_product hu (fun w he => (J.kills hΦ he).1)
  · rw [takeV,take_tail]
    exact last_product hu (fun w he => (J.kills hΦ he).2.1)
  rw [takeT,take_tail]
  exact last_product hu (fun w he => (J.kills hΦ he).2.2)

end Slice

lemma generic_slice (D : Chart h z E b c p q) :
    ∀ᶠ s in Filter.cofinite, ∀ᶠ i in Filter.cofinite, Slice h z E b c p q s i (W E b) := by
  filter_upwards [D.ordinary_points,Secant.generic_ne p] with s hs hn
  filter_upwards [hs,Homogeneous.generic_chord D (sub_ne_zero.mpr hn.symm)] with i hj hi
  exact ⟨D,hi,Or.inl ⟨rfl,hj⟩⟩

lemma generic_pencil (D : Chart h z E b c p q) (he : edgeCost b c p q ≠ 0) :
    ∃ θ, ∀ᶠ i in Filter.cofinite, Slice h z E b c p q 0 i θ := by
  have hp : p - 0 ≠ 0 := by simpa using D.np
  by_cases hz : den b p q 0 0 = 0
  · refine ⟨E.y,?_⟩
    filter_upwards [D.generic_pole hz,Homogeneous.generic_chord D hp] with i hi hj
    exact ⟨D,hj,Or.inr ⟨rfl,rfl,hi⟩⟩
  refine ⟨W E b,?_⟩
  filter_upwards [Homogeneous.nondegenerate D 0,Homogeneous.generic_chord D hp] with i hn hi
  exact ⟨D,hi,Or.inl ⟨rfl,D.ordinary hp hz (by rw [at_zero]; exact neg_ne_zero.mpr he)
    hi.sep hi.moving.off hn⟩⟩

lemma five_bound (D : Chart h z E b c p q) : dim h 5 ≤ 2 := by
  obtain ⟨s,hs⟩ := (generic_slice D).exists
  obtain ⟨i,hi⟩ := hs.exists
  exact (dim_le _ _ _).trans hi.bound

end Twin


namespace Twin

def emptyState (h : TwoQuditOp 3) : GS h 0 := ⟨fun _ => 1,fun i => Fin.elim0 i⟩

def observe (h : TwoQuditOp 3) : WAlg h →ₗ[ℂ] ℂ where
  toFun A := (A.unop (singleton h 0 (emptyState h)) 0).val ![]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma observe_atom (Φ : GS h 0) : observe h (atom h 0 Φ) = Φ.val ![] := by
  change (((singleton h 0 (emptyState h) 0).val ![] • singleton h 0 Φ) 0).val ![] = _
  rw [singleton_at]
  change (((1 : ℂ) • singleton h 0 Φ) 0).val ![] = _
  rw [one_smul,singleton_at]

lemma observe_gen (Φ : GS h 1) (x : V) :
    observe h (atom h 1 Φ * gen h x) = ev x (asLetter h Φ) := by
  rw [atom_read,observe_atom,first_scalar]

lemma detect_letter {Φ Ψ : GS h 1} (x : V)
    (he : ∀ u, observe h (atom h 1 Φ * gen h u) = observe h (atom h 1 Ψ * gen h u)) :
    ev x (asLetter h Φ) = ev x (asLetter h Ψ) := by
  rw [← observe_gen,← observe_gen]
  exact he x

lemma eval4 (E : Axes z) (Φ : GS h 5) (u v w : V) :
    observe h (atom h 5 Φ * gen h E.x * gen h z * gen h u * gen h v * gen h w) =
      ev w (asLetter h (take4 h 1 E u v Φ)) := by
  rw [← take_atom,observe_gen]

lemma sample_at (E : Axes z) (θ : V) (Φ : GS h 5) :
    (sample h 0 E θ Φ).val ![] = ev θ (asLetter h (takeR h 1 E Φ)) := by
  rw [sample_val,first_scalar]

lemma sample_ends (E : Axes z) (θ : V) (Φ : GS h 7) (u : V) :
    asLetter h (sample h 1 E θ (rightCut h 6 u Φ)) =
      lastEval u (asPair h (sample h 2 E θ Φ)) := by
  rw [sample_tail,right_eval_last]

end Twin


namespace Twin
variable {E : Axes z} {b c p q s i : ℂ} {θ : V}

/-- Normalize the measured coordinate on one last contraction. -/
lemma Slice.last_letter (J : Slice h z E b c p q s i θ)
    {Φ : GS h 6} (hΦ : Φ ∈ D h 6 (plane E c p s i)) (hn : Φ ≠ 0) :
    ∃ Ψ : GS h 5, Ψ ∈ D h 5 (plane E c p s i) ∧ ev θ (asLetter h (takeR h 1 E Ψ)) = 1 := by
  obtain ⟨_,Ψ,_,_,hΨ,he,_⟩ := J.preimage hΦ hn
  exact ⟨Ψ,hΨ,(sample_at E θ Ψ).symm.trans he⟩
end Twin

end
end G10
end QR3
end PU2
