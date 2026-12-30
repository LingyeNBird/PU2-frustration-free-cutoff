module

public import PU2.QutritRank3G10PlateauTwist

@[expose] public section


/-!
# Five full transitions would give words of every length

The invariant conic pair provides an infinite sequence of adjacent
symmetric matrices. Recursively construct two actual ground tensors
from those rows. The first ground tensor is nonzero since its first
letter can be projected onto the preceding nonzero one.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QEnd
variable {e f g i j : Frame} {L : V ≃ₗ[ℂ] V}

def combine (x y : V) (Φ Ψ : QState 3 (Fin n)) : QState 3 (Fin (n+1)) :=
  prepend x Φ + prepend y Ψ

lemma combine_front (x y : V) (Φ Ψ : QState 3 (Fin n)) (a : Fin 3) :
    front (combine x y Φ Ψ) a = x a • Φ + y a • Ψ := by
  funext s
  simp only [combine,front,Pi.add_apply,prepend_cons,Pi.smul_apply,smul_eq_mul]

lemma combine_letter (x y : V) (Φ Ψ : QState 3 (Fin n)) (s : Fin n → Fin 3) :
    letter (combine x y Φ Ψ) s = Φ s • x + Ψ s • y := by
  funext a
  simp only [combine,letter,Pi.add_apply,prepend_cons,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma combine_ne (hi : LinearIndependent ℂ ![x,y]) {Φ Ψ : QState 3 (Fin n)}
    (hn : Φ ≠ 0) : combine x y Φ Ψ ≠ 0 := by
  intro he
  apply hn
  funext s
  have ht := (combine_letter x y Φ Ψ s).symm
  rw [he] at ht
  exact (LinearIndependent.pair_iff.mp hi (Φ s) (Ψ s) ht).1

lemma combine_ground {Φ Ψ : QState 3 (Fin n)}
    (hu : combine f.a f.b Φ Ψ ∈ GroundSpace1DOpenQ h (n+1))
    (hv : combine f.b f.c Φ Ψ ∈ GroundSpace1DOpenQ h (n+1))
    (ha : tensorVecQ x f.a + tensorVecQ y f.b ∈ opKerQ h)
    (hb : tensorVecQ x f.b + tensorVecQ y f.c ∈ opKerQ h) :
    combine x y (combine f.a f.b Φ Ψ) (combine f.b f.c Φ Ψ) ∈ GroundSpace1DOpenQ h (n+2) := by
  apply ground_of_firstPair
  · intro k
    rw [combine_front]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)
  · intro s
    unfold combine at *
    rw [firstPair_add,prepend_first,prepend_first]
    have e₁ := combine_letter f.a f.b Φ Ψ s
    have e₂ := combine_letter f.b f.c Φ Ψ s
    unfold combine at e₁ e₂
    rw [e₁,e₂,tensor_add_right,tensor_add_right,tensor_scale_right,tensor_scale_right,
      tensor_scale_right,tensor_scale_right,add_add_add_comm,← smul_add,← smul_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)

/-- A two-row continuation, retaining a nonzero first entry. -/
def Columns (h : TwoQuditOp 3) (e : Frame) (n : ℕ) : Prop :=
  ∃ Φ Ψ : QState 3 (Fin n), Φ ≠ 0 ∧
    combine e.a e.b Φ Ψ ∈ GroundSpace1DOpenQ h (n+1) ∧
    combine e.b e.c Φ Ψ ∈ GroundSpace1DOpenQ h (n+1)

lemma Tile.extend_columns (H : Tile h e f) (hc : Columns h f n) : Columns h e (n+1) := by
  obtain ⟨Φ,Ψ,hn,hu,hv⟩ := hc
  exact ⟨_,_,combine_ne f.ab hn,combine_ground hu hv H.aa H.ab,combine_ground hu hv H.ba H.bb⟩

theorem all_lengths (ht : Twist h L) (he : conePair L e ∈ stablePart h L 3)
    (hp : ∀ M ∈ stablePart h L 3, onBoth L M ∈ stablePart h L 3) :
    ∀ n, IsFF1DOpenQ h n := by
  have hc (n : ℕ) : ∀ f : Frame, conePair L f ∈ stablePart h L 3 → Columns h f n := by
    induction n with
    | zero =>
      intro _ _
      exact ⟨fun _ => 1,0,fun hh => one_ne_zero (congrFun hh ![]),fun k hk => by omega,
        fun k hk => by omega⟩
    | succ n ih =>
      intro f hf
      have hg : conePair L (turn L f) ∈ stablePart h L 3 := by
        rw [turn_cone]
        exact hp _ (Submodule.add_mem _ hf (stable_alt ht 3 (alt_mem _ _ _)))
      exact (turn_tile ht (stable_le _ hf)).extend_columns (ih _ hg)
  intro n
  obtain ⟨Φ,Ψ,hΦ,hΨ,_⟩ := hc n e he
  exact isFF1DOpenQ_mono (Nat.le_succ n) ⟨_,combine_ne e.ab hΦ,hΨ⟩

theorem no_five (A : FinCase h) (hp : NoPred h)
    (H : Tile h e f) (I : Tile h f g) (J : Tile h g i) (K : Tile h i j) : False := by
  have he := H.four I J K hp
  exact A.finite (all_lengths H.twist he (persistent_three A H.twist he))


variable {k N r : ℕ}

namespace Ready

variable (R : Ready h m k N z)
include R

lemma full_block (hs : NoSucc h) (hr : k < r) (hl : r+1 < N)
    (hn : ¬ (red h z N r).Thin) (D : Duo (state h z N r)) :
    ∃ (A : Duo (state h z N (r+1))) (e : Frame), (red h z N r).Sym D A e :=
  (R.det (R.order.trans hr.le)).full_frame D hn (R.plain hs (by omega) hl)

lemma thin_in_five (hs : NoSucc h) (hr : k < r) (hl : r+5 < N) :
    ∃ n, r ≤ n ∧ n < r+5 ∧ (red h z N n).Thin := by
  by_contra! hn
  obtain ⟨D⟩ := Duo.exists_of_rank (E := ↥(state h z N r)) (R.plain hs hr (by omega))
  obtain ⟨A,e,he⟩ := R.full_block hs hr (by omega) (hn r le_rfl (by omega)) D
  obtain ⟨B,f,hf⟩ := R.full_block hs (by omega) (by omega) (hn (r+1) (by omega) (by omega)) A
  obtain ⟨C,g,hg⟩ := R.full_block hs (by omega) (by omega) (hn (r+2) (by omega) (by omega)) B
  obtain ⟨D',i,hi⟩ := R.full_block hs (by omega) (by omega) (hn (r+3) (by omega) (by omega)) C
  obtain ⟨_,j,hj⟩ := R.full_block hs (by omega) (by omega) (hn (r+4) (by omega) (by omega)) D'
  exact no_five R.base R.hp (of_sym (red_join _ _ _ _) he hf) (of_sym (red_join _ _ _ _) hf hg)
    (of_sym (red_join _ _ _ _) hg hi) (of_sym (red_join _ _ _ _) hi hj)

theorem thin_exists (hs : NoSucc h) (hl : k+6 < N) :
    ∃ n, k < n ∧ n+1 < N ∧ (red h z N n).Thin := by
  obtain ⟨n,hn,h₁,h₂⟩ := R.thin_in_five hs (Nat.lt_succ_self _) hl
  exact ⟨n,hn,by omega,h₂⟩

end Ready

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
open Module
namespace Band
variable {P : Band E F} {Q : Band F G} {a : E} {b : F} {c : G}

/-- A zero entry of a two by two matrix propagates to the right
whenever its second diagonal letter has at most one successor. -/
lemma Join.next (H : Join h P Q) (hs : NoSucc h) (hw : P.Wide)
    (hq : Q.Detect) (hf : finrank ℂ F = 2) (hg : 2 ≤ finrank ℂ G)
    (ht : P.Thin) : Q.Thin := by
  obtain ⟨b,v,a,ha⟩ := ht
  obtain ⟨D,rfl⟩ := Duo.of_first hf ha.nz
  obtain ⟨f,hf',hn⟩ := wide_pair hw D ha
  have hl : LinearMap.range (Q.col D.g) ≤ succ h (P.col f D.b) := by
    rintro _ ⟨c,rfl⟩
    exact H.project D ha hf' c
  have hr := (Submodule.finrank_mono hl).trans (hs _ hn)
  have h₁ := LinearMap.finrank_range_add_finrank_ker (Q.col D.g)
  obtain ⟨c,hc,hc'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank ℂ (LinearMap.ker (Q.col D.g))))
  exact ⟨c,_,_,hq.pure_ker D hc' (LinearMap.mem_ker.mp hc)⟩

end Band

lemma Ready.thin_all (R : Ready h m k N z) (hs : NoSucc h) (hk : k+6 < N)
    (hr : k < r) (hl : r+1 < N) : (red h z N r).Thin := by
  obtain ⟨n,hn,he,ht⟩ := R.thin_exists hs hk
  rcases le_total n r with hh | hh
  · induction r, hh using Nat.le_induction with
    | base => exact ht
    | succ r h ih =>
      have hu := R.lower (i := r) (by omega) (by omega)
      exact (red_join _ _ _ r).next hs ((red_active (by omega)).wide hu)
        (R.det (R.order.trans (by omega))) (R.plain hs (by omega) (by omega))
        (R.lower (by omega) hl) (ih (by omega) (by omega))
  induction n, hh using Nat.le_induction with
  | base => exact ht
  | succ n h ih =>
    obtain ⟨c,v,b,hc⟩ := ht
    obtain ⟨u,a,ha,_⟩ := Band.propagate (red_join _ _ _ n) R.hp (R.det (R.order.trans (by omega))) hc
    exact ih (by omega) (by omega) ⟨b,u,a,ha⟩

end
end G10
end QR3
end PU2
