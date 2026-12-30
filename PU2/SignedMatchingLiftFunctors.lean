module

public import PU2.SignedMatchingLiftShort
public import PU2.SignedMatchingLiftTrim
public import PU2.Wave4Records

@[expose] public section


/-!
# Composed open and cyclic matching lifts

In particular the output on a finite signed presentation of size a has
32a+16 letters. For the periodic construction first use the PU2 seam on
a positive presentation, giving 96a+80 letters.
-/
namespace PU2

open scoped ComplexOrder

noncomputable section

/-- Every computational pair has a nonzero coordinate functional on the
two-site kernel. The normalization to one is harmless. -/
def NoForbiddenBigram {d : ℕ} (h : TwoQuditOp d) :=
  ∀ p, ∃ v ∈ opKerQ h, v p = 1

namespace MatchLift

variable {X : Type} {K : Law X} {n m d : ℕ}

def ofOp (h : TwoQuditOp d) : Law (Fin d) where
  ok v := v ∈ opKerQ h
  zero := (opKerQ h).zero_mem

lemma ofOp_realizes (h : TwoQuditOp d) : Realizes (Equiv.refl _) (ofOp h) h :=
  fun _ => Iff.rfl

/-- The projector comes from an explicitly paired, signed alphabet. -/
def Full (h : TwoQuditOp d) : Prop :=
  ∃ (A : Type) (M : Matching A) (e : A ≃ Fin d), M.Complete ∧ h = M.op e

lemma Full.properties {h : TwoQuditOp d} (hf : Full h) :
    h.PosSemidef ∧ NoForbiddenBigram h ∧
    (∀ p, Pi.single p (1:ℂ) ∉ rowSpaceQ h) ∧
    2 * Module.finrank ℂ (rowSpaceQ h) = d*d := by
  obtain ⟨A,M,e,hc,rfl⟩ := hf
  exact ⟨M.psd e,hc.overlap e,hc.no_row e,hc.rank e⟩

lemma cyclic_one (K : Law X) [Nonempty X] : K.Cyclic 1 := by
  obtain ⟨f,hf,w,hw,hn⟩ := Law.Live.of_one K
  let g := fun u : List X => if u.length = 1 then f u else 0
  refine ⟨g,⟨?_,?_⟩,w,hw,by simpa [g,hw] using hn⟩
  · intro l r
    simp only [g,List.length_append,List.length_cons,ite_eq_right
      (by omega : ¬ l.length+(r.length+1+1)=1)]
    exact K.zero
  · intro r
    simp only [g,List.length_append,List.length_cons,List.length_nil,ite_eq_right
      (by omega : ¬ r.length+(0+1)+1=1)]
    exact K.zero

namespace Selectors

variable (S : Selectors K) [Nonempty X] {c : Fin 3} {b : Bool}

theorem complete_cut (hc : c ≠ 0) (hp : K.Positive ∨ b = false) (h : K.Cut m) :
    (S.blocks.child c b).law.Cut (2*m+2) := by
  have hm := h.at_least_two
  have he := S.blocks.child_cut hc (hp.imp_left S.blocks_pos) (S.blocks_cut h)
  rwa [max_eq_right (by omega : 4 ≤ 2*m+1+1)] at he

omit [Nonempty X] in
theorem complete_all (hc : c ≠ 0) (hp : K.Positive ∨ b = false) :
    (∀ n, (S.blocks.child c b).law.Live n) ↔ ∀ n, K.Live n := by
  rw [S.blocks.all_iff hc (hp.imp_left S.blocks_pos)]
  constructor
  · intro h n
    exact (upper (by omega : 2 ≤ n+2) (h _)).mono (by omega)
  · intro h n
    exact (S.lift_live (h n)).mono (by omega)

theorem complete_periodic (hc : c ≠ 0) (hp : K.Positive) (hn : 2 ≤ n) :
    (S.blocks.child c b).law.Cyclic n ↔ K.Cyclic (n/2) := by
  by_cases h4 : 4 ≤ n
  · rw [Matching.cyclic_iff (S.blocks_pos hp) hc h4]
    constructor
    · rintro (h|h)
      · have he := ring_even hp hn h
        have h' : S.blocks.law.Cyclic (2*(n/2)) := he ▸ h
        exact ring_upper hp (by omega) h'
      · have he := ring_even hp (by omega : 2 ≤ n-1) h
        rw [show n-1=2*(n/2) by omega] at h
        exact ring_upper hp (by omega) h
    · intro h
      have he := S.lift_ring hp h
      by_cases hh : n%2 = 0
      · left; rwa [show 2*(n/2)=n by omega] at he
      · right; rwa [show 2*(n/2)=n-1 by omega] at he
  have he : n/2 = 1 := by omega
  rw [he]
  refine iff_of_true ?_ (cyclic_one K)
  have hh := S.lift_ring hp (cyclic_one K)
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · exact Matching.cyclic_flat c b (S.blocks_pos hp) hh
  · exact Matching.cyclic_aux c b (S.blocks_pos hp) hh

end Selectors

abbrev outDim (d : ℕ) := 32*d+16

def label [Fintype X] : Letter (Cell X) ≃ Fin (outDim (Fintype.card X)) :=
  Fintype.equivFinOfCardEq (by rw [card_letter,card_cell]; unfold outDim;ring)

theorem realize_complete [Fintype X] [Nonempty X] (S : Selectors K) (c : Fin 3) (b : Bool) :
    ∃ h : TwoQuditOp (outDim (Fintype.card X)), Full h ∧
      (∀ n, IsFF1DOpenQ h n ↔ (S.blocks.child c b).law.Live n) ∧
      (∀ n ≥ 2, IsFF1DPeriodicQ h n ↔ (S.blocks.child c b).law.Cyclic n) := by
  have he := S.blocks.child_complete c b
  have hr := he.realizes label
  exact ⟨_,⟨_,_,label,he,rfl⟩,hr.open_iff,fun _ hn => hr.periodic_iff hn⟩

theorem lift_signed [Fintype X] [Nonempty X] (hs : K.Signed) :
    ∃ h : TwoQuditOp (outDim (Fintype.card X)), Full h ∧
      ((∀ n, IsFF1DOpenQ h n) ↔ ∀ n, K.Live n) ∧
      ∀ m, K.Cut m → IsFF1DOpenQ h (2*m+1) ∧ ¬ IsFF1DOpenQ h (2*m+2) := by
  obtain ⟨S⟩ := hs.selectors
  obtain ⟨h,hf,ho,_⟩ := realize_complete S 2 false
  refine ⟨h,hf,(forall_congr' ho).trans (S.complete_all (by decide) (.inr rfl)),?_⟩
  intro m hm
  have he := S.complete_cut (by decide : (2 : Fin 3) ≠ 0) (.inr rfl) hm
  exact ⟨(ho _).mpr he.1,fun ht => he.2 ((ho _).mp ht)⟩

theorem lift_positive [Fintype X] [Nonempty X] (hp : K.Positive) (c : Fin 3) (hc : c ≠ 0) :
    ∃ h : TwoQuditOp (outDim (Fintype.card X)), Full h ∧
      ((∀ n, IsFF1DOpenQ h n) ↔ ∀ n, K.Live n) ∧
      (∀ m, K.Cut m → IsFF1DOpenQ h (2*m+1) ∧ ¬ IsFF1DOpenQ h (2*m+2)) ∧
      ∀ n ≥ 2, IsFF1DPeriodicQ h n ↔ K.Cyclic (n/2) := by
  obtain ⟨S⟩ := hp.signed.selectors
  obtain ⟨h,hf,ho,hr⟩ := realize_complete S c true
  refine ⟨h,hf,(forall_congr' ho).trans (S.complete_all hc (.inl hp)),?_,
    fun n hn => (hr n hn).trans (S.complete_periodic hc hp hn)⟩
  intro m hm
  have he := S.complete_cut (b := true) hc (.inl hp) hm
  exact ⟨(ho _).mpr he.1,fun ht => he.2 ((ho _).mp ht)⟩

/-- Pulling a positive presentation back along a pair map preserves its
defining equalities whenever all old solutions project to new ones. -/
lemma restrict_pos {Y : Type} {L : Law Y} (hp : K.Positive)
    (v : Pair Y → ℂ) (hz : ∀ p, L.Van p → v p = 0)
    (he : ∀ p q, (∀ w, L.ok w → w p = w q) → v p = v q)
    (i : Pair X → Pair Y) (ht : ∀ w, L.ok w → K.ok (w ∘ i)) : K.ok (v ∘ i) := by
  refine hp _ (fun p h => hz _ (fun w hw => h _ (ht w hw))) ?_
  exact fun p q h => he _ _ (fun w hw => h _ (ht w hw))

lemma seam_positive {h : TwoQuditOp d} (hh : h.PosSemidef) (hp : (ofOp h).Positive) :
    (ofOp (seamLiftOp h)).Positive := by
  intro v hz he
  change v ∈ opKerQ (seamLiftOp h)
  rw [mem_opKerQ_seamLiftOp_iff hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun a b h0 => hz _ (fun w hw => ((mem_opKerQ_seamLiftOp_iff hh w).mp hw).1 a b h0)
  · exact fun x => he _ _ (fun w hw => ((mem_opKerQ_seamLiftOp_iff hh w).mp hw).2.1 x)
  · exact fun x y => he _ _ (fun w hw => ((mem_opKerQ_seamLiftOp_iff hh w).mp hw).2.2.1 x y)
  · exact restrict_pos hp v hz he (fun p => (slC0 p.1,slC0 p.2))
      (fun w hw => ((mem_opKerQ_seamLiftOp_iff hh w).mp hw).2.2.2.1)
  · exact restrict_pos hp v hz he (fun p => (slC1 p.1,slC1 p.2))
      (fun w hw => ((mem_opKerQ_seamLiftOp_iff hh w).mp hw).2.2.2.2.1)
  · exact restrict_pos hp v hz he (fun p => (slC1 p.1,slC2 p.2))
      (fun w hw => ((mem_opKerQ_seamLiftOp_iff hh w).mp hw).2.2.2.2.2.1)
  · exact restrict_pos hp v hz he (fun p => (slC2 p.1,slC0 p.2))
      (fun w hw => ((mem_opKerQ_seamLiftOp_iff hh w).mp hw).2.2.2.2.2.2)

end MatchLift

open MatchLift

theorem signed_matching_lift_open {d : ℕ} (hd : 0 < d) {h : TwoQuditOp d}
    (hs : (ofOp h).Signed) :
    ∃ H : TwoQuditOp (32*d+16), Full H ∧
      ((∀ n, IsFF1DOpenQ H n) ↔ ∀ n, IsFF1DOpenQ h n) ∧
      ∀ m, IsFF1DOpenQ h (m-1) → ¬ IsFF1DOpenQ h m →
        IsFF1DOpenQ H (2*m+1) ∧ ¬ IsFF1DOpenQ H (2*m+2) := by
  let : NeZero d := ⟨hd.ne'⟩
  have he := lift_signed hs
  rw [Fintype.card_fin] at he
  obtain ⟨H,hc,ha,hb⟩ := he
  have hr := (ofOp_realizes h).open_iff
  exact ⟨H,hc,ha.trans (forall_congr' fun n => (hr n).symm),
    fun m hl hn => hb m ⟨(hr _).mp hl,fun e => hn ((hr _).mpr e)⟩⟩

theorem signed_matching_lift_periodic {d : ℕ} (hd : 0 < d) {h : TwoQuditOp d}
    (hh : h.PosSemidef) (hp : (ofOp h).Positive) :
    ∃ H : TwoQuditOp (96*d+80), Full H ∧
      (∀ n, 2 ≤ n → n < 4 → IsFF1DPeriodicQ H n) ∧
      ∀ n ≥ 4, IsFF1DPeriodicQ H n ↔ IsFF1DOpenQ h (n/2-1) := by
  let : NeZero (3*d+2) := ⟨by omega⟩
  have he := lift_positive (seam_positive hh hp) 2 (by decide)
  rw [Fintype.card_fin,show outDim (3*d+2)=96*d+80 by unfold outDim;ring] at he
  obtain ⟨H,hc,_,_,hr⟩ := he
  refine ⟨H,hc,?_,?_⟩
  · intro n h2 h4
    rw [hr n h2,show n/2=1 by omega]
    exact cyclic_one _
  · intro n hn
    exact (hr n (by omega)).trans
      (((ofOp_realizes _).periodic_iff (by omega : 2 ≤ n/2)).symm.trans
        (isFF1DPeriodicQ_seamLiftOp_iff hd (by omega) hh))

end

end PU2
