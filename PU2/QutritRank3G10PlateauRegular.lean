module

public import PU2.QutritRank3G10PlateauFull

@[expose] public section


/-!
# The last regular pencil

For two-dimensional columns, a pencil consisting only of singular
matrices has either a common kernel or a common image. A direct
polarization in a pair of bases proves the assertion. If the
preceding letters detect states and successors are unique, a common
image line is impossible on a two-dimensional output.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
open Module
namespace Band
variable {P : Band E F} {Q : Band F G} {a : E} {b : F} {c : G}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma eval_add (P : Band E F) (r s : V) : P.eval (r+s) = P.eval r + P.eval s := by
  simp only [eval,Pi.add_apply,add_smul,Finset.sum_add_distrib]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma eval_scale (P : Band E F) (k : ℂ) (r : V) : P.eval (k • r) = k • P.eval r := by
  simp only [eval,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma eval_unit (P : Band E F) (i : Fin 3) : P.eval (unitV i) = P.s i := by
  simp [eval,unitV,Pi.single_apply]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Detect.eval_ne (H : P.Detect) (hb : b ≠ 0) : ∃ z, P.eval z b ≠ 0 := by
  by_contra! he
  exact hb (H _ (fun i => by rw [← P.eval_unit,he]))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma dependent_image (L : F →ₗ[ℂ] E) (hn : ¬ Function.Injective L)
    (D : Duo F) (f g : Dual ℂ E) :
    f (L D.a) * g (L D.b) - g (L D.a) * f (L D.b) = 0 := by
  obtain ⟨c,hc,hc'⟩ : ∃ c, L c = 0 ∧ c ≠ 0 := by
    by_contra! he
    exact hn ((injective_iff_map_eq_zero _).mpr he)
  have aux (p : Dual ℂ E) : D.f c * p (L D.a) + D.g c * p (L D.b) = 0 := by
    have hh := congrArg (fun x => p (L x)) (D.expand c)
    simpa only [map_add,map_smul,hc,map_zero,smul_eq_mul] using hh
  by_cases h : D.f c = 0
  · have he : D.g c ≠ 0 := fun h₀ => hc' (by
      have hh := D.expand c
      rwa [h,h₀,zero_smul,zero_smul,add_zero,eq_comm] at hh)
    apply (mul_eq_zero.mp (show D.g c * _ = 0 from ?_)).resolve_left he
    linear_combination f (L D.a) * aux g - g (L D.a) * aux f
  apply (mul_eq_zero.mp (show D.f c * _ = 0 from ?_)).resolve_left h
  linear_combination g (L D.b) * aux f - f (L D.b) * aux g

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma polar (hn : ∀ r, ¬ Function.Injective (P.eval r))
    (D : Duo F) (f g : Dual ℂ E) (r s : V) :
    f (P.eval r D.a) * g (P.eval s D.b) + f (P.eval s D.a) * g (P.eval r D.b) =
      g (P.eval r D.a) * f (P.eval s D.b) + g (P.eval s D.a) * f (P.eval r D.b) := by
  have hh := dependent_image _ (hn (r+s)) D f g
  rw [eval_add,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,map_add,map_add] at hh
  linear_combination hh - dependent_image _ (hn r) D f g - dependent_image _ (hn s) D f g

lemma pencil_invertible (hd : P.Detect) (hw : P.Wide) (hf : finrank ℂ F = 2) :
    ∃ r, Function.Injective (P.eval r) := by
  by_contra! hn
  obtain ⟨D₀⟩ := Duo.exists_of_rank hf
  obtain ⟨r,hr⟩ := hd.eval_ne D₀.na
  obtain ⟨b,hb,hb'⟩ : ∃ b, P.eval r b = 0 ∧ b ≠ 0 := by
    by_contra! he
    exact hn r ((injective_iff_map_eq_zero _).mpr he)
  have hi := pair_of_outside D₀.na (show b ∉ Submodule.span ℂ {D₀.a} from by
    intro hmem
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [map_smul] at hb
    exact hb' (by rw [(smul_eq_zero.mp hb).resolve_right hr,zero_smul]))
  obtain ⟨D,h₁,h₂⟩ := Duo.of_pair hf hi
  rw [← h₁] at hr
  rw [← h₂] at hb
  obtain ⟨f,hf'⟩ := unit_dual hr
  obtain ⟨g,hg,c,hc⟩ := hw _ hr
  have aux (q : Dual ℂ E) (hq : q (P.eval r D.a) = 0) (s : V) :
      q (P.eval s D.b) = 0 := by
    have he := polar hn D f q r s
    simpa only [hb,hf',hq,map_zero,zero_mul,mul_zero,add_zero,zero_add,one_mul] using he
  obtain ⟨s,hs⟩ := hd.eval_ne (distinct_right D.li)
  have hs' : f (P.eval s D.b) ≠ 0 := by
    intro h₀
    apply hs
    apply dual_detect
    intro q
    have hh := aux (q - q (P.eval r D.a) • f) (by simp [hf']) s
    simpa only [LinearMap.sub_apply,LinearMap.smul_apply,h₀,smul_zero,sub_zero,map_zero] using hh
  have g₀ : g (P.eval s D.a) = 0 := by
    have he := dependent_image _ (hn s) D f g
    rw [aux g hg,mul_zero,zero_sub,neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hs'
  have g₁ (t : V) : g (P.eval t D.a) = 0 := by
    have he := polar hn D f g s t
    rw [aux g hg,aux g hg,g₀,mul_zero,mul_zero,zero_mul,zero_add,zero_add] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hs'
  apply hc
  funext i
  change g (P.s i c) = 0
  rw [← P.eval_unit,← D.expand c,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
    g₁,aux g hg,smul_zero,smul_zero,zero_add]

omit [FiniteDimensional ℂ G] in
lemma Join.wide_of_unique (H : Join h P Q) (hs : NoSucc h) (hd : P.Detect)
    (hq : Q.Detect) (hg : 2 ≤ finrank ℂ G) : Q.Wide := by
  by_contra hn
  unfold Wide at hn
  push Not at hn
  obtain ⟨b,hb,he⟩ := hn
  obtain ⟨f,hf⟩ := unit_dual hb
  have hl (c : G) (i : Fin 3) : Q.s i c = Q.col f c i • b :=
    collinear hb (fun g ht => he g ht c) hf i
  have hi : Function.Injective (Q.col f) := by
    rw [injective_iff_map_eq_zero]
    exact fun c hc => hq _ fun i => by rw [hl,hc,Pi.zero_apply,zero_smul]
  obtain ⟨g,hg'⟩ := hd.some hb
  have ht : LinearMap.range (Q.col f) ≤ succ h (P.col g b) := by
    rintro _ ⟨c,rfl⟩
    exact H.into (hl c) g
  have hr := (Submodule.finrank_mono ht).trans (hs _ hg')
  rw [LinearMap.finrank_range_of_inj hi] at hr
  omega

lemma Join.invertible (H : Join h P Q) (hs : NoSucc h) (hd : P.Detect)
    (hq : Q.Detect) (hg : finrank ℂ G = 2) : ∃ r, Function.Injective (Q.eval r) :=
  pencil_invertible hq (H.wide_of_unique hs hd hq hg.ge) hg

omit [FiniteDimensional ℂ E] in
lemma inj_open (P : Band E F) (hex : ∃ r, Function.Injective (P.eval r)) :
    Good fun r => Function.Injective (P.eval r) := by
  refine ⟨Stable.inj (L := P.eval) ?_,hex⟩
  intro z hz b
  let L : V →ₗ[ℂ] E :=
    { toFun := fun r => P.eval r b
      map_add' := fun r s => by rw [eval_add]; rfl
      map_smul' := fun c r => by rw [eval_scale]; rfl }
  exact hz.map L

end Band


end
end G10
end QR3
end PU2
