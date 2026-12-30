module

public import PU2.QutritRank3FirstBond

@[expose] public section


/-!
# Hilbert bounds in the square stratum

The first-bond maps give exact rank identities at arbitrary degree.
The unrestricted estimates use the next restricted space directly,
so no syzygy resolution is required. The quartic upper bound and the
degree-six lower bound follow from the same surjectivity test on one
orientation. The degree-five lower bound needs no such test.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {R S : Pair}

namespace Head

/-- Image of the two equations with a binary first letter. -/
def output (h : TwoQuditOp 3) (n : ℕ) (z : V) (R S : Pair) :=
  (first h (n+1) z).map (both h n R S)

def midOutput (h : TwoQuditOp 3) (n : ℕ) (z : V) (R S : Pair) :=
  (allSlices h (n+1) z).map (both h n R S)

lemma double_rank (h : TwoQuditOp 3) (n : ℕ) :
    Module.finrank ℂ (GS h n × GS h n) = 2 * hilb h n := by
  rw [Module.finrank_prod,two_mul,hilb_eq]

lemma cost (T : Table h z R S) (n : ℕ) :
    Module.finrank ℂ ((allowed h (n+1) z).map (both h n R S)) + hilb h (n+2) =
      2 * hilb h (n+1) + Module.finrank ℂ (D h (n+1) z) := by
  have he := rank_map_ker (allowed h (n+1) z) (both h n R S)
  rw [← range_pieces T,LinearMap.finrank_range_of_inj (pieces_inj _ _),
    allowed_rank _ _ T.sq.nz] at he
  exact he

lemma cost_first (T : Table h z R S) (n : ℕ) :
    Module.finrank ℂ (output h n z R S) + Module.finrank ℂ (D h (n+2) z) =
      2 * hilb h (n+1) := by
  have he := rank_map_ker (first h (n+1) z) (both h n R S)
  have hr := ((D h (n+2) z).equivMapOfInjective _ (pieces_inj h (n+1))).finrank_eq
  rw [← restricted_range T,← hr,first_rank _ _ T.sq.nz] at he
  exact he

lemma cost_middle (T : Table h z R S) (n : ℕ) :
    Module.finrank ℂ (midOutput h n z R S) + Module.finrank ℂ (middle h (n+1) z) =
      3 * Module.finrank ℂ (D h (n+1) z) := by
  have he := rank_map_ker (allSlices h (n+1) z) (both h n R S)
  have hr := ((middle h (n+1) z).equivMapOfInjective _ (pieces_inj h (n+1))).finrank_eq
  rw [← middle_range T,← hr,mid_rank] at he
  exact he

lemma mid_two (T : Table h z R S) (he : midOutput h 1 z R S = ⊤) :
    Module.finrank ℂ (middle h 2 z) = 6 := by
  have hr := cost_middle T 1
  have h₁ : hilb h 1 = 3 := QCert.degree_one h
  change Module.finrank ℂ (midOutput h 1 z R S) + Module.finrank ℂ (middle h 2 z) =
    3 * Module.finrank ℂ (D h 2 z) at hr
  rw [he,finrank_top,double_rank,h₁,T.sq.D2] at hr
  exact Nat.add_left_cancel (show 2*3 + Module.finrank ℂ (middle h 2 z) = 2*3 + 6 from hr)

lemma output_pair {u : V} (hu : ev z u = 0) (Φ : GS h (n+1)) (R S : Pair) :
    (cut h n (firstEval u R) Φ,cut h n (firstEval u S) Φ) ∈ output h n z R S := by
  refine ⟨place u Φ,LinearMap.mem_ker.mpr ?_,?_⟩
  · rw [read_place,hu,zero_smul]
  · rw [both_apply,bond_place,bond_place]

lemma mid_pair (u : V) {Φ : GS h (n+1)} (hΦ : Φ ∈ D h (n+1) z) (R S : Pair) :
    (cut h n (firstEval u R) Φ,cut h n (firstEval u S) Φ) ∈ midOutput h n z R S := by
  refine ⟨place u Φ,?_,?_⟩
  · exact fun _ => (D h (n+1) z).smul_mem _ hΦ
  · rw [both_apply,bond_place,bond_place]

end Head

open Head

lemma Square.last_binary (A : Square h z) {u : V} (L : LastSource h u) : ev z u = 0 := by
  obtain ⟨v,hv,he⟩ := L.source
  exact (A.factor.edge he).resolve_right (fun hz => L.terminal _ hv he (A.factor.source hz))

lemma Square.last_free (A : Square h z) {u : V} (L : LastSource h u) : FreeOut h z u := by
  intro v hv he
  by_contra hn
  exact L.terminal v hn he (A.factor.source hv)

lemma Square.cut_bound (A : Square h z) {n : ℕ} (hn : 1 ≤ n) :
    hilb h (n+1) ≤ Module.finrank ℂ (D h n z) + Module.finrank ℂ (D h (n+1) z) :=
  (cut_rank_nullity h n z).ge.trans
    (Nat.add_le_add_right (Submodule.finrank_mono (A.vanish.range hn)) _)

lemma Square.g2 (A : Square h z) : hilb h 2 = 6 :=
  (finrank_groundSpace1DOpenQ_two_eq_opKerQ h).trans A.base.dimK

lemma Square.g3 (A : Square h z) : hilb h 3 = 10 := A.ten

theorem Square.D3 (A : Square h z) : Module.finrank ℂ (D h 3 z) = 6 := by
  obtain ⟨u,L⟩ := A.base.last_source
  have hu := A.last_binary L
  obtain ⟨w,hw,hi⟩ := Pencil.second_normal L.nz A.nz hu
  have hj := joint_of_fiber L.nz hu hw hi (L.fiber_bot A.base)
  have h₁ : Module.finrank ℂ (D h 3 z) ≤ hilb h 2 :=
    (rank_inj (n := 2) hj).ge.trans (Submodule.finrank_le _)
  have h₂ := A.cut_bound (by decide : 1 ≤ 2)
  simp only [Nat.reduceAdd,A.g3,A.D2] at h₂
  rw [A.g2] at h₁
  omega

theorem Square.restricted_lower (A : Square h z) (n : ℕ) :
    2 * hilb h (n+1) ≤ 2 * hilb h n + Module.finrank ℂ (D h (n+2) z) := by
  obtain ⟨R,S,T⟩ := A.table
  rw [← cost_first T n]
  exact Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq (double_rank h n)) _

theorem Square.lower (A : Square h z) (n : ℕ) :
    2 * hilb h (n+1) + Module.finrank ℂ (D h (n+1) z) ≤ 2 * hilb h n + hilb h (n+2) := by
  obtain ⟨R,S,T⟩ := A.table
  rw [← cost T n]
  exact Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq (double_rank h n)) _

theorem Square.g4_lower (A : Square h z) : 14 ≤ hilb h 4 := by
  have he := A.lower 2
  simp only [Nat.reduceAdd,A.g2,A.g3,A.D3] at he
  omega

theorem Square.D4_lower (A : Square h z) : 8 ≤ Module.finrank ℂ (D h 4 z) := by
  have he := A.restricted_lower 2
  simp only [Nat.reduceAdd,A.g2,A.g3] at he
  omega

theorem Square.g5_lower (A : Square h z) : 16 ≤ hilb h 5 := by
  have he := A.lower 3
  simp only [Nat.reduceAdd,A.g3] at he
  have h₄ := A.g4_lower
  have h₄' := A.D4_lower
  omega


/-- A lower bound at every degree derived from the square row. -/
theorem Square.lower_next (A : Square h z) (hn : 1 ≤ n) :
    3 * hilb h (n+1) ≤ 2 * hilb h n + Module.finrank ℂ (D h n z) + hilb h (n+2) := by
  have h₁ := A.lower n
  have h₂ := A.cut_bound hn
  omega

theorem Square.g4_of_D4 (A : Square h z) (he : Module.finrank ℂ (D h 4 z) ≤ 8) :
    hilb h 4 = 14 := by
  have h₁ := A.cut_bound (by decide : 1 ≤ 3)
  simp only [Nat.reduceAdd,A.D3] at h₁
  exact le_antisymm (by omega) A.g4_lower

theorem Square.g6_lower (A : Square h z) (he : Module.finrank ℂ (D h 4 z) ≤ 8) :
    3 * hilb h 5 ≤ 36 + hilb h 6 := by
  have h₁ := A.lower_next (by decide : 1 ≤ 4)
  simp only [Nat.reduceAdd,A.g4_of_D4 he] at h₁
  omega

/-- All three universal Hilbert conclusions in a reversal-invariant form. -/
structure SquareBounds (h : TwoQuditOp 3) : Prop where
  g4 : hilb h 4 = 14
  g5 : 16 ≤ hilb h 5
  g6 : 3 * hilb h 5 ≤ 36 + hilb h 6

lemma SquareBounds.reverse (H : SquareBounds (revOp h)) : SquareBounds h := by
  obtain ⟨a,b,c⟩ := H
  rw [hilb_reverse] at a b
  rw [hilb_reverse,hilb_reverse] at c
  exact ⟨a,b,c⟩

lemma SquareBounds.g6' (H : SquareBounds h) :
    12 ≤ 3 * hilb h 5 - 36 ∧ 3 * hilb h 5 - 36 ≤ hilb h 6 := by
  have he := H.g5
  have hf := H.g6
  omega

lemma SquareBounds.twelve (H : SquareBounds h) : 12 ≤ hilb h 6 :=
  H.g6'.1.trans H.g6'.2

/-- The first-bond surjectivity test (S1) in the physical spaces. -/
def Full (h : TwoQuditOp 3) (z : V) (R S : Pair) : Prop :=
  output h 2 z R S = ⊤

theorem Table.full_iff (T : Table h z R S) :
    Full h z R S ↔ Module.finrank ℂ (D h 4 z) = 8 := by
  have he := cost_first T 2
  simp only [Nat.reduceAdd,T.sq.g3] at he
  have hh := double_rank h 2
  rw [T.sq.g2] at hh
  constructor
  · intro hf
    unfold Full at hf
    rw [hf,finrank_top,hh] at he
    omega
  · intro hd
    apply Submodule.eq_top_of_finrank_eq
    rw [hh]
    omega

theorem Square.estimate (A : Square h z) (he : Module.finrank ℂ (D h 4 z) ≤ 8) :
    SquareBounds h := ⟨A.g4_of_D4 he,A.g5_lower,A.g6_lower he⟩

theorem Table.estimate (T : Table h z R S) (hf : Full h z R S) :
    SquareBounds h := T.sq.estimate (T.full_iff.mp hf).le

theorem Square.g4_and_g5 (A : Square h z) :
    14 ≤ hilb h 4 ∧ 16 ≤ hilb h 5 := ⟨A.g4_lower,A.g5_lower⟩

end
end QR3

theorem qutrit_rank_three_g3_ten_g4_g5_lower (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    14 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4) ∧
    16 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 5) := by
  obtain ⟨z,A⟩ := (QR3.FinCase.mk hk hn).ten_square hg
  exact A.g4_and_g5

end PU2
