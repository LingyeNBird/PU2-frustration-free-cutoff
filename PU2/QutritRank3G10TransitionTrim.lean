module

public import PU2.QutritRank3G10TransitionRule

@[expose] public section


/-!
# Trimming a chain of slice quotients

The states in degree j are the images of all final states under the
last slices down to j. This is the dual of removing elements with no
continuation to the top. Every restricted transition is active and
remains jointly injective after the first cut becomes injective.
The full and trimmed chains obey the same relations.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]

namespace Band

def below (P : Band E F) (T : Submodule ℂ F) : Submodule ℂ E :=
  ⨆ i, T.map (P.s i)

variable {P : Band E F} {Q : Band F G} {S : Submodule ℂ E}
  {T : Submodule ℂ F} {U : Submodule ℂ G}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma below_le : P.below T ≤ S ↔ ∀ i b, b ∈ T → P.s i b ∈ S := by
  rw [below,iSup_le_iff]
  constructor
  · exact fun h i b hb => h i ⟨b,hb,rfl⟩
  · rintro h i _ ⟨b,hb,rfl⟩
    exact h i b hb

def trim (P : Band E F) {S : Submodule ℂ E} {T : Submodule ℂ F}
    (h : P.below T ≤ S) : Band S T :=
  ⟨fun i => ((P.s i).comp T.subtype).codRestrict S (fun b => below_le.mp h i b.val b.property)⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma trim_act (h : P.below T ≤ S) (i : Fin 3) (b : T) :
    ((P.trim h).s i b).val = P.s i b.val := rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma trim_eval (h : P.below T ≤ S) (z : V) (b : T) :
    ((P.trim h).eval z b).val = P.eval z b.val := by
  simp only [eval,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,trim_act]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma trim_detect (hd : P.Detect) (hh : P.below T ≤ S) : (P.trim hh).Detect := by
  intro b hb
  exact Subtype.ext (hd b.val fun i => congrArg Subtype.val (hb i))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma trim_regular (hr : P.RegularAt h) (hh : P.below T ≤ S) : (P.trim hh).RegularAt h := by
  rintro b v a ⟨ha,hv,he⟩
  exact hr b.val v a.val ⟨fun he => ha (Subtype.ext he),hv,fun i => congrArg Subtype.val (he i)⟩

omit [FiniteDimensional ℂ E] in
lemma extend_dual (f : Dual ℂ S) : ∃ g : Dual ℂ E, ∀ x : S, g x = f x := by
  obtain ⟨L,hL⟩ := S.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  exact ⟨f.comp L,fun x => congrArg f (DFunLike.congr_fun hL x)⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma trim_active (hh : P.below T ≤ S) (he : S ≤ P.below T) : (P.trim hh).Active := by
  intro f hf
  obtain ⟨g,hg⟩ := extend_dual f
  have hl : P.below T ≤ LinearMap.ker g := by
    apply below_le.mpr
    intro i b hb
    rw [LinearMap.mem_ker]
    exact (hg ((P.trim hh).s i ⟨b,hb⟩)).trans (hf _ _)
  exact LinearMap.ext fun a => (hg a).symm.trans (LinearMap.mem_ker.mp (hl (he a.property)))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma trim_join (hj : Join h P Q) (hh : P.below T ≤ S) (hk : Q.below U ≤ T) :
    Join h (P.trim hh) (Q.trim hk) := by
  intro f c
  obtain ⟨g,hg⟩ := extend_dual f
  simp only [← hg]
  exact hj g c.val

end Band

variable {N : ℕ}

/-- The full transition with lower degree n. -/
def rho (h : TwoQuditOp 3) (z : V) (n : ℕ) : Band (W h n z) (W h (n+1) z) :=
  ⟨step h n z⟩

lemma rho_detect (hm : 2 ≤ m) (hz : D h m z = ⊥) (hn : m ≤ n) : (rho h z n).Detect :=
  steps_detect (by omega) (D_vanish_of_le h hm hn hz)

lemma rho_join (h : TwoQuditOp 3) (z : V) (n : ℕ) :
    Band.Join h (rho h z n) (rho h z (n+1)) := fun f u => step_pair _ _ _ u f

lemma rho_tail {a : W h n z} {b : W h (n+1) z} (he : (rho h z n).Pure b v a) :
    TailAt h n z v :=
  ⟨he.2.1,b,he.nz,fun f => Submodule.mem_span_singleton.mpr ⟨_,(he.col_eq f).symm⟩⟩

lemma rho_regular (hp : NoPred h) {k : ℕ} (B : HeightBound h k)
    (hm : 2 ≤ m) (hz : D h m z = ⊥) (hn : m+k < n) :
    (rho h z n).RegularAt h := by
  intro b v a he
  by_contra! hh
  obtain ⟨p,h₀,_⟩ := (rho_tail he).path hp hm hz (by omega)
  exact B v he.2.1 hh (starts_mono (by omega : k+1 ≤ n-m) ⟨p,h₀⟩)

/-- The part of the full quotient reached from degree N. -/
def state (h : TwoQuditOp 3) (z : V) (N n : ℕ) : Submodule ℂ (W h n z) :=
  if _ : n < N then (rho h z n).below (state h z N (n+1)) else ⊤
termination_by N-n

lemma state_last (hl : N ≤ n) : state h z N n = ⊤ := by
  rw [state,dite_eq_right (not_lt.mpr hl)]

lemma state_exact (hl : n < N) :
    state h z N n = (rho h z n).below (state h z N (n+1)) := by rw [state,dite_eq_left hl]

lemma state_closed (h : TwoQuditOp 3) (z : V) (N n : ℕ) :
    (rho h z n).below (state h z N (n+1)) ≤ state h z N n := by
  rcases lt_or_ge n N with hl | hl
  · exact (state_exact hl).ge
  rw [state_last hl]
  exact le_top

def red (h : TwoQuditOp 3) (z : V) (N n : ℕ) :
    Band (state h z N n) (state h z N (n+1)) :=
  (rho h z n).trim (state_closed h z N n)

lemma red_active (hl : n < N) : (red h z N n).Active :=
  Band.trim_active _ (state_exact hl).le

lemma red_detect (hm : 2 ≤ m) (hz : D h m z = ⊥) (hn : m ≤ n) :
    (red h z N n).Detect := Band.trim_detect (rho_detect hm hz hn) _

lemma red_join (h : TwoQuditOp 3) (z : V) (N n : ℕ) :
    Band.Join h (red h z N n) (red h z N (n+1)) :=
  Band.trim_join (rho_join _ _ _) _ _

lemma red_regular (hr : (rho h z n).RegularAt h) :
    (red h z N n).RegularAt h := Band.trim_regular hr _

def size (h : TwoQuditOp 3) (z : V) (N n : ℕ) := finrank ℂ (state h z N n)

lemma states_le (hm : 2 ≤ m) (hz : D h m z = ⊥) (hn : m ≤ n) :
    size h z N n ≤ diff h n := by
  rw [size,diff_eq (by omega) (D_vanish_of_le h hm hn hz)]
  exact Submodule.finrank_le _

lemma states_top (hm : 2 ≤ m) (hz : D h m z = ⊥) (hn : m ≤ n)
    (he : diff h n ≤ size h z N n) : state h z N n = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [finrank_top,← diff_eq (by omega) (D_vanish_of_le h hm hn hz)]
  exact le_antisymm (states_le hm hz hn) he

lemma last_size (H : Last h N) (hm : 2 ≤ m) (hz : D h m z = ⊥) (hn : m ≤ N) :
    size h z N N = hilb h N := by
  rw [size,state_last le_rfl,finrank_top,← diff_eq (by omega) (D_vanish_of_le h hm hn hz),
    diff,H.after (Nat.lt_succ_self _),Nat.sub_zero]

lemma size_zero (hm : 2 ≤ m) (hz : D h m z = ⊥) (hn : m ≤ n)
    (he : size h z N n = 0) : size h z N (n+1) = 0 := by
  have ht := Submodule.finrank_eq_zero.mp he
  have hx : state h z N (n+1) = ⊥ := by
    apply le_bot_iff.mp
    intro b hb
    apply rho_detect hm hz hn b
    intro i
    have hh := Band.below_le.mp (state_closed h z N n) i b hb
    rwa [ht,Submodule.mem_bot] at hh
  rw [size,hx,finrank_bot]


lemma size_pos (H : Last h N) (hm : 2 ≤ m) (hz : D h m z = ⊥) (hn : m ≤ n) (hle : n ≤ N) :
    0 < size h z N n := by
  by_contra! he
  have hx (k : ℕ) (hk : n ≤ k) : size h z N k = 0 := by
    induction k, hk using Nat.le_induction with
    | base => exact Nat.eq_zero_of_le_zero he
    | succ k hk ih => exact size_zero hm hz (hn.trans hk) ih
  have hh := hx N hle
  rw [last_size H hm hz (hn.trans hle)] at hh
  exact (hilb_positive.mpr H.alive).ne' hh

lemma size_one (hp : NoPred h) (hm : 2 ≤ m) (hz : D h m z = ⊥) (hn : m ≤ n)
    (hr : (rho h z n).RegularAt h) (he : size h z N (n+1) = 1) :
    size h z N (n+2) ≤ 1 :=
  (red_join h z N n).same_line hp (red_detect hm hz hn) (red_regular hr)
    (red_detect hm hz (by omega)) he

/-- The transition rule applied to the untrimmed differences. -/
theorem diff_two_states (F : FinCase h) (hp : NoPred h) (hm : 2 ≤ m)
    (hz : D h m z = ⊥) (hn : m ≤ n)
    (hr : (rho h z n).RegularAt h) (hr' : (rho h z (n+1)).RegularAt h)
    (he : diff h (n+2) = 2) : diff h (n+3) ≤ 2 := by
  rw [diff_eq (by omega) (D_vanish_of_le h hm (by omega) hz)] at he ⊢
  have hw : (rho h z (n+1)).Wide := by
    by_contra hh
    have ht := (rho_join h z n).narrow hp (rho_detect hm hz hn) hr (rho_detect hm hz (by omega)) hh
    exact (by decide : ¬ 2 ≤ 1) (he.ge.trans ht)
  exact (rho_join h z (n+1)).two_states hp F (rho_detect hm hz (by omega)) hr' hw
    (rho_detect hm hz (by omega)) he

end
end G10
end QR3
end PU2
