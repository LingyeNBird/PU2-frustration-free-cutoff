module

public import PU2.QutritRank3TwelveA
public import PU2.QutritRank3TwelveB
public import PU2.QutritRank3TwelveC

@[expose] public section


/-!
# Rank three, high cubic dimensions and the length-twelve lower bound

The imports prove the high-cubic obstruction, uniqueness of the dual
square and the two-sided generic cut dimensions for arbitrary complex
interactions. Here we give a single finite-case dichotomy and three
distinct integral positive semidefinite examples on the nine stratum.
The certificates include every intermediate dimension and the full tail.
-/

namespace PU2
open scoped BigOperators Matrix ComplexOrder
open QBoundary

lemma qutrit_rank_three_iff_dimK_six (h : TwoQuditOp 3) :
    Module.finrank ℂ (rowSpaceQ h) = 3 ↔ Module.finrank ℂ (opKerQ h) = 6 := by
  have he := finrank_opKerQ_add_rowSpaceQ h
  omega

theorem qutrit_rank_three_g3_ge_eleven_ff (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3)
    (hg : 11 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) :
    ∀ L, IsFF1DOpenQ h L :=
  qutrit_dimK_six_g3_ge_eleven_ff h ((qutrit_rank_three_iff_dimK_six h).mp hr) hg

namespace QR3

variable {h : TwoQuditOp 3}

lemma FinCase.square_iff (F : FinCase h) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10 ↔
      ∃ z : Qudit 3, z ≠ 0 ∧ tensorVecQ z z ∈ rowSpaceQ h := by
  constructor
  · intro hg
    obtain ⟨z,S⟩ := F.ten_square hg
    exact ⟨z,S.nz,S.row⟩
  · rintro ⟨_,hz,hs⟩
    exact (F.from_square hz hs).ten

lemma FinCase.nine_iff (F : FinCase h) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9 ↔
      ∀ z : Qudit 3, z ≠ 0 → tensorVecQ z z ∉ rowSpaceQ h := by
  refine ⟨fun he _ hz => F.no_square he hz,?_⟩
  intro hn
  rcases F.window with he | he
  · exact he
  obtain ⟨z,hz,hs⟩ := F.square_iff.mp he
  exact (hn z hz hs).elim

lemma FinCase.dual_dies (F : FinCase h)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9) {n : ℕ} (hn : 3 ≤ n) :
    GroundSpace1DOpenQ (koszulDualOp h) n = ⊥ := by
  have h₃ : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3) = 0 := by
    rw [F.duality] at hg
    exact Nat.add_left_cancel (hg.trans (Nat.add_zero 9).symm)
  symm
  apply Submodule.eq_of_le_of_finrank_eq bot_le
  rw [finrank_bot]
  by_contra hu
  have hf := (isFF1DOpenQ_iff_finrank_pos _ _).mpr (Nat.pos_of_ne_zero (Ne.symm hu))
  have hh := (isFF1DOpenQ_iff_finrank_pos _ _).mp (isFF1DOpenQ_mono hn hf)
  exact (Nat.ne_of_gt hh) h₃

end QR3

theorem qutrit_rank_three_finite_dichotomy (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    dim h 2 = 3 ∧ dim (revOp h) 2 = 3 ∧
      ((Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9 ∧
        dim h 3 = 3 ∧ dim (revOp h) 3 = 3 ∧
        (∀ z : Qudit 3, z ≠ 0 → tensorVecQ z z ∉ rowSpaceQ h) ∧
        ∀ n, 3 ≤ n → GroundSpace1DOpenQ (koszulDualOp h) n = ⊥) ∨
       (Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10 ∧
        dim h 3 = 4 ∧ dim (revOp h) 3 = 4 ∧
        ∃ z : Qudit 3, z ≠ 0 ∧ tensorVecQ z z ∈ rowSpaceQ h ∧
          (∀ y : Qudit 3, y ≠ 0 → tensorVecQ y y ∈ rowSpaceQ h →
            ∃ c : ℂ, c ≠ 0 ∧ y = c • z) ∧
          ∀ n, 3 ≤ n → GroundSpace1DOpenQ (koszulDualOp h) n =
            Submodule.span ℂ {QR3.power z n})) := by
  have hk := (qutrit_rank_three_iff_dimK_six h).mp hr
  let F : QR3.FinCase h := ⟨hk,hn⟩
  obtain ⟨e,f,he⟩ := qutrit_dimK_six_generic_d2_d3 h hk hn
  refine ⟨e,f,?_⟩
  rcases he with ⟨hg,a,b⟩ | ⟨hg,a,b⟩
  · exact Or.inl ⟨hg,a,b,F.nine_iff.mp hg,fun _ => F.dual_dies hg⟩
  · exact Or.inr ⟨hg,a,b,qutrit_dimK_six_g3_ten_unique_square h hk hg hn⟩

namespace QCert

def entry {m : ℕ} (R : Rows m) (i j : Fin 3 × Fin 3) : ℤ := ∑ k, R k i * R k j

lemma op_entry {m : ℕ} (R : Rows m) (i j : Fin 3 × Fin 3) : op R i j = (entry R i j : ℂ) := by
  simp [op,sumRankOneOpQ,rankOneOpQ,Matrix.sum_apply,row,entry]

lemma op_ne {m : ℕ} {R S : Rows m} {i j : Fin 3 × Fin 3} (he : entry R i j ≠ entry S i j) :
    op R ≠ op S := by
  intro hh
  have e := congrArg (fun h : TwoQuditOp 3 => h i j) hh
  change op R i j = op S i j at e
  rw [op_entry,op_entry] at e
  exact he (Int.cast_injective (α := ℂ) e)

abbrev twelveDims : List ℕ := [1,3,6,9,11,12,12,11,9,6,3,1,0]

structure Twelve (h : TwoQuditOp 3) : Prop where
  psd : h.PosSemidef
  integer : ∀ i j, ∃ k : ℤ, h i j = (k : ℂ)
  rank : Module.finrank ℂ (rowSpaceQ h) = 3
  kernel : Module.finrank ℂ (opKerQ h) = 6
  cubic : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9
  dims : Profile h twelveDims
  alg : ∀ n, (hn : n < twelveDims.length) →
    Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = twelveDims[n]
  tail : ∀ n, 12 ≤ n → Module.finrank ℂ (GroundSpace1DOpenQ h n) = 0
  survives : IsFF1DOpenQ h 11
  dies : ¬ IsFF1DOpenQ h 12

lemma twelve_of_profile (R : Rows 3) (hp : Profile (op R) twelveDims) : Twelve (op R) := by
  have hk : Module.finrank ℂ (opKerQ (op R)) = 6 := profile_kernel hp (by decide)
  exact ⟨psd R,fun i j => ⟨_,op_entry R i j⟩,(qutrit_rank_three_iff_dimK_six _).mpr hk,
    hk,profile_apply hp 3 (by decide),hp,profile_quadAlg hp,
    fun _ hn => profile_tail hp 12 (by decide) (by decide) hn,
    profile_ff hp 11 (by decide) (by decide),profile_dies hp 12 (by decide) (by decide)⟩

theorem TwelveA.exact_length : Twelve (op TwelveA.R) := twelve_of_profile _ TwelveA.profile
theorem TwelveB.exact_length : Twelve (op TwelveB.R) := twelve_of_profile _ TwelveB.profile
theorem TwelveC.exact_length : Twelve (op TwelveC.R) := twelve_of_profile _ TwelveC.profile

lemma Twelve.iff_length {h : TwoQuditOp 3} (H : Twelve h) (n : ℕ) :
    IsFF1DOpenQ h n ↔ n < 12 := by
  constructor
  · intro hn
    by_contra! hle
    exact H.dies (isFF1DOpenQ_mono hle hn)
  · intro hn
    exact isFF1DOpenQ_mono (by omega) H.survives

end QCert

open QCert

theorem qutrit_rank_three_three_integer_examples :
    ∃ a b c : TwoQuditOp 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Twelve a ∧ Twelve b ∧ Twelve c := by
  refine ⟨op TwelveA.R,op TwelveB.R,op TwelveC.R,?_,?_,?_,
    TwelveA.exact_length,TwelveB.exact_length,TwelveC.exact_length⟩
  all_goals exact op_ne (i := (0,0)) (j := (2,2)) (by decide +kernel)

theorem qutrit_rank_three_g3_nine_1d_open_lower_twelve :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 6 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9 ∧
      IsFF1DOpenQ h 11 ∧ ¬ IsFF1DOpenQ h 12 :=
  ⟨_,psd TwelveA.R,TwelveA.kernel,TwelveA.cubic,TwelveA.survives,TwelveA.dies⟩

theorem qutrit_rank_three_g3_nine_cutoff_ge_twelve {n : ℕ}
    (ht : ∀ h : TwoQuditOp 3, h.PosSemidef → Module.finrank ℂ (opKerQ h) = 6 →
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9 →
      IsFF1DOpenQ h n → ∀ L, IsFF1DOpenQ h L) : 12 ≤ n := by
  by_contra! hlt
  exact TwelveA.dies (ht _ (psd _) TwelveA.kernel TwelveA.cubic
    (TwelveA.exact_length.iff_length n |>.mpr hlt) 12)

end PU2
