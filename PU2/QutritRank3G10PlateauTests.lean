module

public import PU2.QutritRank3G10PlateauSingular

@[expose] public section


/-!
# Finite endpoint lists and simultaneous tests

Four vertices suffice to give a finite list of last rays, including
in the height-one case. We also keep up to three predecessors of
each listed ray. For each prospective diagonal p choose a last cut
vanishing on p, avoiding the other listed rays and minimizing a
specified last kernel. The first cut can meet all the reversed
rank tests at once. This avoids any generic choice of matrix bases.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {k : ℕ}

def Long (h : TwoQuditOp 3) (v : V) : Prop := Starts (revOp h) 3 v

lemma Long.nz (H : Long h v) : v ≠ 0 := by
  obtain ⟨p,rfl⟩ := H
  exact p.nz _

lemma binary_followers (A : Square h z) (hp : NoPred h) :
    Few fun v => Mid h v ∧ ∃ u, u ≠ 0 ∧ Mid h u ∧ tensorVecQ u v ∈ opKerQ h := by
  have hi := simple_of_no_pred hp z
  have ho := (A.off_binary hi).few
  apply (ho.union ((A.two_targets hi A.nz).few.union (A.factor.few_targets hi ho))).mono
  rintro v _ ⟨hv,u,hu,hm,he⟩
  by_cases hx : ev z v = 0
  · by_cases hy : ev z u = 0
    · exact Or.inr (Or.inl ⟨hx,u,hu,hy,he⟩)
    exact Or.inr (Or.inr ⟨hx,u,hu,⟨hm,hy⟩,he⟩)
  exact Or.inl ⟨hv,hx⟩

lemma few_long (A : Square h z) (hp : NoPred h) (B : HeightBound h 1) : Few (Long h) := by
  have hq : Few fun x => Starts (revOp h) 2 x ∧ HasSucc h x := by
    apply (binary_followers A hp).mono
    rintro v hv ⟨hh,hs⟩
    obtain ⟨u,hu,hu',he⟩ := starts_next hh
    have ht := (edge_rev _ _ _).mp he
    exact ⟨⟨hs,u,hu,ht⟩,u,hu,⟨⟨_,hv,ht⟩,(hasSucc_rev h _).mp (starts_source hu')⟩,ht⟩
  apply (hq.from_sources (h := h) (fun x hx hh => le_of_not_gt (fun hb => B x hx hb hh.1))).mono
  intro v hv hl
  obtain ⟨x,hx,hu,he⟩ := starts_next hl
  have ht := (edge_rev _ _ _).mp he
  exact ⟨x,hx,⟨hu,v,hv,ht⟩,ht⟩

def earlier (h : TwoQuditOp 3) (P : V → Prop) (x : V) :=
  ∃ v, v ≠ 0 ∧ P v ∧ tensorVecQ x v ∈ opKerQ h

def Zone (h : TwoQuditOp 3) (x : V) :=
  Long h x ∨ earlier h (Long h) x ∨ earlier h (earlier h (Long h)) x ∨
    earlier h (earlier h (earlier h (Long h))) x

lemma few_zone (A : Square h z) (hp : NoPred h) (B : HeightBound h 1) : Few (Zone h) := by
  have h₁ := few_long A hp B
  have h₂ := Few.from_targets hp h₁
  have h₃ := Few.from_targets hp h₂
  exact h₁.union (h₂.union (h₃.union (Few.from_targets hp h₃)))

def lineAt (x : V) := LinearMap.ker (ev x)

lemma kills {x : V} (r : lineAt x) : ev r.val x = 0 :=
  (ev_comm _ _).trans (LinearMap.mem_ker.mp r.property)

lemma avoids (hx : x ≠ 0) (hv : v ≠ 0) (hr : ray v ≠ ray x) :
    Good fun r : lineAt x => ev r.val v ≠ 0 := by
  obtain ⟨z,hv',hx'⟩ := sep_eval (li_of_ne_ray hv hx hr)
  exact ⟨fun _ he _ hn => (curve_ev (he.map (lineAt x).subtype) v).generic_ne hn,
    ⟨z,LinearMap.mem_ker.mpr ((ev_comm _ _).trans hx')⟩,hv'⟩

lemma Avoid.on_line {P : V → Prop} (H : Few P) (hx : x ≠ 0) :
    ∃ A : lineAt x → Prop, Good A ∧ ∀ r, A r →
      ∀ v, v ≠ 0 → P v → ray v ≠ ray x → ev r.val v ≠ 0 := by
  have hf : Few fun v => P v ∧ ray v ≠ ray x := H.mono fun _ _ h => h.1
  obtain ⟨s,hs,hm,he⟩ := finite_reps hf
  refine ⟨_,Good.finite (P := fun v (r : lineAt x) => ev r.val v ≠ 0) hs
    (fun v hv => avoids hx (hm v hv).1 (hm v hv).2.2),?_⟩
  intro r hr v hv hp hi hh
  obtain ⟨w,hw,hw'⟩ := he v hv ⟨hp,hi⟩
  obtain ⟨c,rfl⟩ := scalar_of_ray hw'
  exact hr _ hw (by rw [map_smul,hh,smul_zero])

lemma right_family {r : ℂ → V} (hr : Curve r) :
    Family fun t => rightCut h n (r t) := by
  intro Φ
  exact hr.map (tailCut Φ)

lemma minimum_on_line (h : TwoQuditOp 3) (n : ℕ) (x : V) :
    ∃ k, Good (fun r : lineAt x => endDim h n r.val ≤ k) ∧
      ∀ r, ev r x = 0 → k ≤ endDim h n r := by
  classical
  have hex : ∃ k, ∃ r : lineAt x, endDim h n r.val ≤ k := ⟨_,0,le_rfl⟩
  refine ⟨Nat.find hex,⟨Stable.nullity (L := fun r : lineAt x => rightCut h n r.val)
    (fun hr => right_family (hr.map (lineAt x).subtype)) _,Nat.find_spec hex⟩,?_⟩
  intro r hr
  exact Nat.find_min' hex ⟨⟨r,LinearMap.mem_ker.mpr ((ev_comm _ _).trans hr)⟩,le_rfl⟩

structure Test (h : TwoQuditOp 3) (n : ℕ) (x r : V) : Prop where
  nz : r ≠ 0
  zero : ev r x = 0
  guard : ∀ v, v ≠ 0 → Zone h v → ray v ≠ ray x → ev r v ≠ 0
  minimal : ∀ w, ev w x = 0 → endDim h n r ≤ endDim h n w

variable {r s : V}

lemma Test.change (T : Test h n x r) (he : ray x = ray y) : Test h n y r := by
  have hv {a b c : V} (hr : ray a = ray b) (h : ev c a = 0) : ev c b = 0 := by
    obtain ⟨d,rfl⟩ := scalar_of_ray hr
    rw [map_smul,h,smul_zero]
  exact ⟨T.nz,hv he T.zero,fun v hv h₁ hh => T.guard v hv h₁ (fun h₂ => hh (h₂.trans he)),
    fun w hw => T.minimal w (hv he.symm hw)⟩

lemma Test.same (T : Test h n x r) (S : Test h n x s) : endDim h n r = endDim h n s :=
  le_antisymm (T.minimal s S.zero) (S.minimal r T.zero)

lemma tests (H : Few (Zone h)) (hx : x ≠ 0) (n : ℕ) :
    ∃ A : lineAt x → Prop, Good A ∧ ∀ r, A r → Test h n x r.val := by
  have : Nontrivial (lineAt x) := Module.nontrivial_of_finrank_pos
    (show 0 < finrank ℂ (lineAt x) by rw [lineAt,plane_dim hx]; decide)
  obtain ⟨k,hk,he⟩ := minimum_on_line h n x
  obtain ⟨B,hB,hg⟩ := Avoid.on_line H hx
  refine ⟨_,Good.nonzero.both (hB.both hk),?_⟩
  rintro r ⟨hr,hb,hk'⟩
  exact ⟨fun he => hr (Subtype.ext he),kills r,hg r hb,fun w hw => hk'.trans (he w hw)⟩


/-- A finite union of rays misses every nonempty open subset of a
two-dimensional plane. -/
lemma many_on_line (hx : x ≠ 0) {P : V → Prop} {C : lineAt x → Prop}
    (H : Good C) (hc : ∀ r, C r → P r.val) : ¬ Few P := by
  intro hf
  obtain ⟨s,hs,hm,he⟩ := finite_reps hf
  have hp (v : V) (hv : v ∈ s) : Good fun r : lineAt x => r.val ∉ ray v := by
    let L := (ray v).mkQ.comp (lineAt x).subtype
    have hh : Good fun r => L r ≠ 0 := by
      refine ⟨Stable.pull Stable.nonzero (fun h => h.map L),?_⟩
      by_contra! hn
      have hl : lineAt x ≤ ray v := fun a ha => (Submodule.Quotient.mk_eq_zero _).mp (hn ⟨a,ha⟩)
      have ht := Submodule.finrank_mono hl
      rw [lineAt,plane_dim hx,ray,finrank_span_singleton (hm _ hv).1] at ht
      omega
    exact (show (fun r => L r ≠ 0) = (fun r : lineAt x => r.val ∉ ray v) from
      funext fun _ => propext (not_congr (Submodule.Quotient.mk_eq_zero _))) ▸ hh
  have : Nontrivial (lineAt x) := Module.nontrivial_of_finrank_pos
    (show 0 < finrank ℂ (lineAt x) by rw [lineAt,plane_dim hx]; decide)
  obtain ⟨r,⟨hr,hr'⟩,ha⟩ := (H.both Good.nonzero).meet (Good.finite hs hp)
  obtain ⟨v,hv,hv'⟩ := he r.val (fun h₀ => hr' (Subtype.ext h₀)) (hc r hr)
  exact ha v hv (by rw [← hv']; exact ray_mem _)

lemma Test.three (H : Few (Zone h)) (hx : x ≠ 0) (n : ℕ) {C : lineAt x → Prop}
    (hc : Good C) :
    ∃ r s t : lineAt x, Test h n x r.val ∧ C r ∧ Test h n x s.val ∧ C s ∧
      Test h n x t.val ∧ C t ∧ LinearIndependent ℂ ![r.val,s.val] ∧
      LinearIndependent ℂ ![r.val,t.val] ∧ LinearIndependent ℂ ![s.val,t.val] := by
  obtain ⟨A,hA,he⟩ := tests H hx n
  have h₁ : ¬ Few fun v => ∃ r : lineAt x, v = r.val ∧ Test h n x r.val ∧ C r :=
    many_on_line hx (hA.both hc) (fun r hr => ⟨r,rfl,he _ hr.1,hr.2⟩)
  obtain ⟨_,_,_,_,⟨r,rfl,h₂⟩,_,⟨s,rfl,h₃⟩,_,⟨t,rfl,h₄⟩,hi⟩ := Few.exists_three h₁
  exact ⟨r,s,t,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,hi⟩

def Probed (h : TwoQuditOp 3) (n : ℕ) (z : V) : Prop :=
  ∀ x, Long h x → ∃ r, Test h n x r ∧ GenericLeft h r n z

theorem general_left (A : Square h t) (hp : NoPred h) (B : HeightBound h 1) (n : ℕ) :
    Often (Probed h n) := by
  obtain ⟨s,hs,hm,he⟩ := finite_reps (few_long A hp B)
  have hh (v : V) (hv : v ∈ s) : Often fun z => ∃ r, Test h n v r ∧ GenericLeft h r n z := by
    obtain ⟨C,hC,hf⟩ := tests (few_zone A hp B) (hm _ hv).1 n
    obtain ⟨r,hr⟩ := hC.exists_point
    exact (generic_left h r.val n).mono fun _ hz => ⟨_,hf r hr,hz⟩
  apply (Often.finite hs hh).mono
  intro z hz x hx
  obtain ⟨v,hv,hr⟩ := he _ hx.nz hx
  obtain ⟨r,h₁,h₂⟩ := hz _ hv
  exact ⟨_,h₁.change hr.symm,h₂⟩

end
end G10
end QR3
end PU2
