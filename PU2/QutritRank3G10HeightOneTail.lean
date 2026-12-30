module

public import PU2.QutritRank3G10HeightOneTailPlane

@[expose] public section


/-!
# Last-difference test with one branch

Quotient the space of prefixes by the common line of the three
tests. No nonzero penultimate word can disappear, since a single
last letter forces a product path. The final state now has two
successors to a single letter, contradicting height one.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {a b p q r s : V} {k : ℕ}

def finalBand (Φ : GS h (n+2)) : Band (backs Φ) ℂ where
  s i := ((dropLast h (n+1) i).comp (LinearMap.toSpanSingleton ℂ _ Φ)).codRestrict
    (backs Φ) fun c => by
      change dropLast h (n+1) i (c • Φ) ∈ _
      rw [map_smul]
      exact (backs Φ).smul_mem _ ⟨unitV i,tail_at Φ i⟩

lemma final_act (Φ : GS h (n+2)) (i : Fin 3) (c : ℂ) :
    ((finalBand Φ).s i c).val = dropLast h (n+1) i (c • Φ) := rfl

lemma final_active (Φ : GS h (n+2)) : (finalBand Φ).Active := by
  intro f hf
  apply LinearMap.ext
  rintro ⟨_,r,rfl⟩
  let Ψ := ∑ i, (finalBand Φ).s i (r i)
  have he : Ψ.val = tailCut Φ r := by
    unfold Ψ
    simp only [Submodule.coe_sum,final_act,map_smul,tail_val,rightCut,LinearMap.sum_apply,
      LinearMap.smul_apply]
  have ht : f Ψ = 0 := by simp only [Ψ,map_sum,hf,Finset.sum_const_zero]
  exact (congrArg f (Subtype.ext he)).symm.trans ht

def prefixBand (Φ : GS h (n+2)) (U : Submodule ℂ (GS h n)) :
    Band (GS h n ⧸ U) (backs Φ) where
  s i := U.mkQ.comp ((dropLast h n i).comp (backs Φ).subtype)

lemma prefix_act (Φ : GS h (n+2)) (U : Submodule ℂ (GS h n)) (b : backs Φ) (i : Fin 3) :
    (prefixBand Φ U).s i b = U.mkQ (dropLast h n i b.val) := rfl

lemma prefix_eval (Φ : GS h (n+2)) (U : Submodule ℂ (GS h n)) (b : backs Φ) (r : V) :
    (prefixBand Φ U).eval r b = U.mkQ (rightCut h n r b.val) := by
  simp only [Band.eval,LinearMap.sum_apply,LinearMap.smul_apply,prefix_act,rightCut,map_sum,map_smul]

lemma prefix_join (Φ : GS h (n+2)) (U : Submodule ℂ (GS h n)) :
    Band.Join h (prefixBand Φ U) (finalBand Φ) := by
  intro f c
  apply LinearMap.mem_ker.mpr
  funext j
  have he := congrArg (f.comp U.mkQ) (last_row (c • Φ) j)
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at he
  change ∑ p, h j p * f ((prefixBand Φ U).s p.1 ((finalBand Φ).s p.2 c)) = 0
  simpa only [prefix_act,final_act,map_smul,smul_eq_mul,LinearMap.comp_apply] using he

lemma prefix_detect (hp : NoPred h) (hl : NoPath h (n+1)) (Φ : GS h (n+2))
    {U : Submodule ℂ (GS h n)} (hu : finrank ℂ U ≤ 1) : (prefixBand Φ U).Detect := by
  intro b hb
  apply Subtype.ext
  by_contra hn
  have ht : backs b.val ≤ U := by
    rintro _ ⟨r,rfl⟩
    rw [tail_val,← Submodule.Quotient.mk_eq_zero]
    change U.mkQ (rightCut h n r b.val) = 0
    rw [← prefix_eval]
    simp only [Band.eval,LinearMap.sum_apply,LinearMap.smul_apply,hb,smul_zero,Finset.sum_const_zero]
  exact (by decide : ¬ 2 ≤ 1)
    ((tail_two hp hl hn).trans ((Submodule.finrank_mono ht).trans hu))

theorem ImageLine.impossible (hp : NoPred h) (hl : NoPath h (n+1)) (hb : HeightBound h 1)
    (hw : Long h p) {Φ : GS h (n+2)} (hd : finrank ℂ (backs Φ) = 2)
    (H : ImageLine (backs Φ) p) : False := by
  obtain ⟨r,s,U,hi,hr,hs,hu,hf⟩ := H
  have hh (w : V) (he : ∀ Ψ ∈ backs Φ, rightCut h n w Ψ ∈ U) :
      (prefixBand Φ U).eval w = 0 :=
    LinearMap.ext fun b => (prefix_eval _ _ _ _).trans ((Submodule.Quotient.mk_eq_zero _).mpr
      (he _ b.property))
  have h₁ := hh r fun _ h => (hf _ h).1
  have h₂ := hh s fun _ h => (hf _ h).2
  apply Band.single_support (prefix_join Φ U) (prefix_detect hp hl Φ hu) _ (final_active Φ)
    hd (finrank_self ℂ) hi h₁ h₂
  intro b v a H
  have hv (w : V) (he : (prefixBand Φ U).eval w = 0) : ev w v = 0 := by
    have h₀ := H.eval_eq w
    rw [he,LinearMap.zero_apply,eq_comm,smul_eq_zero] at h₀
    exact h₀.resolve_right H.1
  have he := ray_of_mem H.2.1 (two_cuts_line hw.nz hr hs hi (hv _ h₁) (hv _ h₂))
  rw [succ_ray_eq h he]
  exact le_of_not_gt fun hh => hb p hw.nz hh (starts_mono (by decide) hw)


theorem Stair.height_one (S : Stair h z (n+5) n) (R : Ready h m k (n+5) z)
    (hb : HeightBound h 1) (hf : Few (Zone h)) (H : Probed h (n+3) z)
    (hg : hilb h (n+5) = 1) (hl : NoPath h (n+4))
    (ha : a ≠ 0) (hh : Branches h a) (hv : v ≠ 0) (he : tensorVecQ v a ∈ opKerQ h) :
    False := by
  obtain ⟨ψ,hψ,hψ'⟩ := R.last.alive
  let Φ : GS h (n+5) := ⟨ψ,hψ'⟩
  have hn : Φ ≠ 0 := fun hh => hψ (congrArg Subtype.val hh)
  have hd := (terminal_planes R.base R.hp R.big hn
    (show hilb h (n+4) = 3 from R.toRun.last_sizes.1.trans (by rw [hg]))
    (show hilb h (n+3) ≤ 5 from R.toRun.last_sizes.2.le.trans (by rw [hg]))).1
  obtain ⟨p,hp,hw,hx,hy⟩ := S.choice R.base
  have hc : ray S.c ≠ ray p := fun h =>
    hx fun j hj => earlier_edge S.fourth.nx S.left.cd j (starts_ray S.third.nx h.symm hj)
  have hy' : ray S.g ≠ ray p := fun h =>
    hy fun j hj => earlier_edge S.fourth.ny S.right.cd j (starts_ray S.third.ny h.symm hj)
  have G := S.gate H hp hc hy' R.end_two.2
  exact (G.back_tests R hb hf hg hl ha hh hv he hn).impossible R.hp hl hb hw hd

/-- Last-difference lemma in the one-sided stratum. -/
theorem height_one_tail (A : Square h z) (B : Branch h a y) (ha : ev z a = 0)
    (hb : HeightBound h 1) (hd : dim h 6 = 0) (hh : hilb h 6 ≤ 16) :
    ¬ IsFF1DOpenQ h 14 := by
  intro hf
  obtain ⟨N,hn,H⟩ := A.base.last_ge hf
  have R := Run.height_one A.base B.hp hb H hn hd hh
  have hs : ¬ NoSucc h := fun hs => (by decide : ¬ 2 ≤ 1) (B.rank.ge.trans (hs _ B.na))
  have he := few_zone A B.hp hb
  rcases R.small_end with hg | hg
  · obtain ⟨n,rfl⟩ : ∃ n, N = n+5 := ⟨N-5,by omega⟩
    obtain ⟨u,T,hT⟩ := R.ready.meet (general_left A B.hp hb (n+3))
    obtain ⟨S⟩ := T.height_stair hb hs (by omega : 8 < n) (by omega) T.end_two.1 T.end_one.1
    obtain ⟨v,hv,hv'⟩ := A.factor.pred ha
    exact S.height_one T hb he hT hg ((side_thirteen A B ha).later (by omega)) B.na B.rank.ge hv hv'
  obtain ⟨n,rfl⟩ : ∃ n, N = n+4 := ⟨N-4,by omega⟩
  obtain ⟨u,T,hT⟩ := R.ready.meet (general_left A B.hp hb (n+3))
  obtain ⟨S⟩ := T.height_stair hb hs (by omega : 8 < n) (by omega) T.end_one.1 (T.top.trans hg)
  exact S.height_two T hb he hT hg

end
end G10
end QR3
end PU2
