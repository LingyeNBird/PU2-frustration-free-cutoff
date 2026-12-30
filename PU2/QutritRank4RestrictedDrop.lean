module

public import PU2.QutritRank4Disjoint

@[expose] public section


/-!
# Strict descent within a restricted family

An equation w ⊗ z among the local relations means that cutting by w
always yields a word restricted by z. If the joint kernel at length
m is zero, the restricted dimensions strictly decrease from m until
death in a finite system. A plateau would let every last slice be
lifted within the restricted family. The last-bond residual is then
in the joint kernel, hence zero.
-/

namespace PU2
namespace QFront
open QBoundary QBranch
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z w : V} {m n : ℕ}

/-- The word w z vanishes in the quadratic algebra. -/
def Vanishes (h : TwoQuditOp 3) (w z : V) : Prop :=
  ∀ M ∈ opKerQ h, ev w (lastEval z M) = 0

def Onto (h : TwoQuditOp 3) (n : ℕ) (z w : V) : Prop :=
  ∀ Φ ∈ D h n z, ∃ Ψ ∈ D h (n+1) z, cut h n w Ψ = Φ

lemma Vanishes.first (hv : Vanishes h w z) (M : Pair) (hm : M ∈ opKerQ h) :
    ev z (firstEval w M) = 0 := (ev_swap_pair _ _ _).symm.trans (hv M hm)

lemma Vanishes.reverse (hv : Vanishes h w z) : Vanishes (revOp h) z w := by
  intro M hm
  exact hv.first (flipPair M) ((flip_mem _ _).mp hm)

lemma Vanishes.cut_D (hv : Vanishes h w z) (Φ : GroundSpace1DOpenQ h (n+2)) :
    cut h (n+1) w Φ ∈ D h (n+1) z := by
  rw [← restrict_plane,mem_first]
  intro t
  rw [cut_letter]
  exact LinearMap.mem_ker.mpr (hv.first _ (firstPair_mem Φ.property _))

lemma Vanishes.range (hv : Vanishes h w z) (hn : 1 ≤ n) :
    LinearMap.range (cut h n w) ≤ D h n z := by
  obtain ⟨l,rfl⟩ : ∃ l, n = l+1 := ⟨n-1,by omega⟩
  rintro _ ⟨Φ,rfl⟩
  exact hv.cut_D Φ

lemma Vanishes.image (hv : Vanishes h w z) (hn : 1 ≤ n) :
    (D h (n+1) z).map (cut h n w) ≤ D h n z := by
  rintro _ ⟨Φ,_,rfl⟩
  exact hv.range hn (LinearMap.mem_range_self _ _)

lemma restricted_rank (h : TwoQuditOp 3) (n : ℕ) (z w : V) :
    Module.finrank ℂ ((D h (n+1) z).map (cut h n w)) +
      Module.finrank ℂ (joint h (n+1) z w) = Module.finrank ℂ (D h (n+1) z) :=
  rank_map_ker _ _

lemma rank_inj (he : joint h (n+1) z w = ⊥) :
    Module.finrank ℂ ((D h (n+1) z).map (cut h n w)) = Module.finrank ℂ (D h (n+1) z) := by
  have hh := restricted_rank h n z w
  rwa [he,finrank_bot,add_zero] at hh

lemma restricted_le (hv : Vanishes h w z) (hn : 1 ≤ n) (he : joint h (n+1) z w = ⊥) :
    Module.finrank ℂ (D h (n+1) z) ≤ Module.finrank ℂ (D h n z) :=
  (rank_inj he).ge.trans (Submodule.finrank_mono (hv.image hn))

lemma onto_of_rank (hv : Vanishes h w z) (hn : 1 ≤ n)
    (he : joint h (n+1) z w = ⊥)
    (hle : Module.finrank ℂ (D h n z) ≤ Module.finrank ℂ (D h (n+1) z)) :
    Onto h n z w := by
  have hh := Submodule.eq_of_le_of_finrank_eq (hv.image hn)
    (le_antisymm (Submodule.finrank_mono (hv.image hn)) (hle.trans (rank_inj he).ge))
  intro Φ hΦ
  exact (show Φ ∈ (D h (n+1) z).map (cut h n w) by rw [hh]; exact hΦ)

lemma restricted_defect (hjoint : joint h (n+1) z w = ⊥)
    {Φ : GroundSpace1DOpenQ h (n+2)}
    {f : Fin 3 → GroundSpace1DOpenQ h (n+2)}
    (hf : ∀ b, f b ∈ D h (n+2) z)
    (he : ∀ b, cut h (n+1) w (f b) = dropLast h (n+1) b Φ)
    (j : Fin 3 × Fin 3) : defect h (n+1) j f = 0 := by
  have h₁ : defect h (n+1) j f ∈ D h (n+1) z :=
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      ((D_slices h n z _).mp (hf p.2) p.1)
  have h₂ : defect h (n+1) j f ∈ D h (n+1) w := by
    rw [D_succ,LinearMap.mem_ker,defect]
    simp only [map_sum,map_smul,cut_dropLast,he]
    exact last_row Φ j
  have hh : defect h (n+1) j f ∈ joint h (n+1) z w := ⟨h₁,h₂⟩
  rwa [hjoint,Submodule.mem_bot] at hh

/-- A right extension of a restricted lift is still a restricted lift.
No extra rank condition on the assembled tensor is used. -/
lemma Onto.step_succ (hs : Onto h (n+1) z w) (he : joint h (n+1) z w = ⊥) :
    Onto h (n+2) z w := by
  intro Φ hΦ
  choose f hf hh using (fun b => hs _ ((D_slices _ _ _ _).mp hΦ b))
  have hm := assemble_gs _ (restricted_defect he hf hh)
  refine ⟨⟨assemble f,hm⟩,(D_slices h (n+1) z _).mpr ?_,eq_of_drop_eq ?_⟩
  · intro b
    rw [assemble_drop]
    exact hf b
  · intro b
    rw [← cut_dropLast,assemble_drop,hh]

lemma Onto.step (hs : Onto h n z w) (hn : 1 ≤ n) (he : joint h n z w = ⊥) :
    Onto h (n+1) z w := by
  obtain ⟨l,rfl⟩ : ∃ l, n = l+1 := ⟨n-1,by omega⟩
  exact hs.step_succ he

lemma Onto.later (hs : Onto h m z w) (hm : 1 ≤ m) (he : joint h m z w = ⊥)
    (hle : m ≤ n) : Onto h n z w := by
  induction n, hle using Nat.le_induction with
  | base => exact hs
  | succ n hn ih => exact ih.step (hm.trans hn) (joint_later hm hn he)

lemma Onto.rank (hs : Onto h n z w) :
    Module.finrank ℂ (D h n z) ≤ Module.finrank ℂ (D h (n+1) z) := by
  have hl : D h n z ≤ (D h (n+1) z).map (cut h n w) := fun Φ hΦ => hs Φ hΦ
  exact (Submodule.finrank_mono hl).trans (Submodule.finrank_map_le _ _)

theorem Onto.ff (hs : Onto h m z w) (hm : 1 ≤ m) (he : joint h m z w = ⊥)
    (hp : 0 < Module.finrank ℂ (D h m z)) : ∀ L, IsFF1DOpenQ h L := by
  have hpos (n : ℕ) (hle : m ≤ n) : 0 < Module.finrank ℂ (D h n z) := by
    induction n, hle using Nat.le_induction with
    | base => exact hp
    | succ n hn ih => exact lt_of_lt_of_le ih (hs.later hm he hn).rank
  intro L
  have hg : IsFF1DOpenQ h (m+L) :=
    (isFF1DOpenQ_iff_finrank_pos _ _).mpr
      (lt_of_lt_of_le (hpos _ (by omega)) (Submodule.finrank_le _))
  exact isFF1DOpenQ_mono (by omega) hg

theorem restricted_drop (hv : Vanishes h w z) (hm : 1 ≤ m)
    (he : joint h m z w = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hp : 0 < Module.finrank ℂ (D h m z)) :
    Module.finrank ℂ (D h (m+1) z) < Module.finrank ℂ (D h m z) := by
  by_contra! hle
  have hs := onto_of_rank hv hm (joint_later hm (Nat.le_succ m) he) hle
  exact hn (hs.ff hm he hp)

lemma restricted_pos_of_later (hm : 2 ≤ m) (hle : m ≤ n)
    (hp : 0 < Module.finrank ℂ (D h n z)) :
    0 < Module.finrank ℂ (D h m z) := by
  by_contra! he
  have hh := (Submodule.eq_of_le_of_finrank_eq
    (bot_le : (⊥ : Submodule ℂ (GroundSpace1DOpenQ h m)) ≤ D h m z)
    (by rw [finrank_bot]; omega)).symm
  have hv := D_vanish_of_le h hm hle hh
  rw [hv,finrank_bot] at hp
  omega

theorem restricted_cost (hv : Vanishes h w z) (hm : 2 ≤ m) (hle : m ≤ n)
    (he : joint h m z w = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hp : 0 < Module.finrank ℂ (D h n z)) :
    Module.finrank ℂ (D h n z) + n ≤ Module.finrank ℂ (D h m z) + m := by
  induction n, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ n hle ih =>
    have h₁ := restricted_pos_of_later (m := n) (by omega) (by omega) hp
    have h₂ := restricted_drop hv (by omega) (joint_later (by omega) hle he) hn h₁
    specialize ih h₁
    omega

lemma restricted_bot (hv : Vanishes h w z) (hm : 2 ≤ m) (hle : m ≤ n)
    (he : joint h m z w = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hc : Module.finrank ℂ (D h m z) + m ≤ n) : D h n z = ⊥ := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq bot_le
  rw [finrank_bot]
  by_contra hh
  have hpos : 0 < Module.finrank ℂ (D h n z) := Nat.pos_of_ne_zero (Ne.symm hh)
  have hcost := restricted_cost hv hm hle he hn hpos
  omega

/-- Vanishing of a square relation transfers restricted death to the full chain. -/
lemma no_ff_of_restricted_vanish (hv : Vanishes h z z) (hn : 2 ≤ n)
    (he : D h n z = ⊥) (hf : IsFF1DOpenQ h (n+1)) : False := by
  obtain ⟨ψ,hne,hψ⟩ := hf
  let Φ : GroundSpace1DOpenQ h (n+1) := ⟨ψ,hψ⟩
  have hh := hv.range (by omega : 1 ≤ n) (LinearMap.mem_range_self (cut h n z) Φ)
  rw [he,Submodule.mem_bot] at hh
  have hm : Φ ∈ D h (n+1) z := LinearMap.mem_ker.mpr hh
  rw [D_vanish_step h hn he,Submodule.mem_bot] at hm
  exact hne (congrArg Subtype.val hm)

/-- If z z also vanishes, the full chain dies at most one step after
the restricted sequence does. -/
theorem restricted_cutoff (hv : Vanishes h w z) (hz : Vanishes h z z)
    (hm : 2 ≤ m) (hle : m ≤ n) (he : joint h m z w = ⊥)
    (hc : Module.finrank ℂ (D h m z) + m ≤ n)
    (hf : IsFF1DOpenQ h (n+1)) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact no_ff_of_restricted_vanish hz (hm.trans hle) (restricted_bot hv hm hle he hn hc) hf

/-- The dual inequality from a known first direction with an entire
successor plane. -/
lemma plane_lower {u : V} (hu : ev z u = 1) (hy : LinearMap.ker (ev z) ≤ succ h u)
    (n : ℕ) :
    Module.finrank ℂ (D h (n+1) z) + Module.finrank ℂ (D h (n+2) z) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h (n+2)) := by
  have hle : D h (n+1) z ≤ LinearMap.range (cut h (n+1) z) := by
    intro Φ hΦ
    have hh : Φ ∈ restrictFirst h (n+1) (succ h u) :=
      restrict_mono hy _ ((restrict_plane _ _ _).symm ▸ hΦ)
    refine ⟨⟨prepend u Φ.val,prepend_mem hh⟩,?_⟩
    apply Subtype.ext
    funext t
    change (∑ i, z i * prepend u Φ.val (Fin.cons i t)) = Φ.val t
    simp only [prepend_cons,← mul_assoc,← Finset.sum_mul]
    change ev z u * Φ.val t = Φ.val t
    rw [hu,one_mul]
  rw [← cut_rank_nullity h (n+1) z]
  exact Nat.add_le_add_right (Submodule.finrank_mono hle) _

lemma plane_exact {u : V} (hu : ev z u = 1) (hy : LinearMap.ker (ev z) ≤ succ h u)
    (hz : Vanishes h z z) (n : ℕ) :
    Module.finrank ℂ (D h (n+1) z) + Module.finrank ℂ (D h (n+2) z) =
      Module.finrank ℂ (GroundSpace1DOpenQ h (n+2)) := by
  apply le_antisymm (plane_lower hu hy n)
  rw [← cut_rank_nullity h (n+1) z]
  exact Nat.add_le_add_right (Submodule.finrank_mono (hz.range (by omega))) _

lemma joint_restrict (h : TwoQuditOp 3) (n : ℕ) (z w : V) :
    joint h n z w = restrictFirst h n (LinearMap.ker (ev z) ⊓ LinearMap.ker (ev w)) := by
  rw [restrict_inf,restrict_plane,restrict_plane]
  rfl

lemma joint_le_fiber {z w u : V} (hu : u ≠ 0) (hz : ev z u = 0) (hw : ev w u = 0)
    (hi : LinearIndependent ℂ ![z,w]) (h : TwoQuditOp 3) (n : ℕ) :
    joint h n z w ≤ fiber h n u := by
  rw [joint_restrict]
  apply restrict_mono
  exact fun _ he => two_cuts_line hu hz hw hi (LinearMap.mem_ker.mp he.1)
    (LinearMap.mem_ker.mp he.2)

lemma joint_of_fiber {z w u : V} (hu : u ≠ 0) (hz : ev z u = 0) (hw : ev w u = 0)
    (hi : LinearIndependent ℂ ![z,w]) {h : TwoQuditOp 3} {n : ℕ}
    (he : fiber h n u = ⊥) : joint h n z w = ⊥ :=
  le_bot_iff.mp ((joint_le_fiber hu hz hw hi _ _).trans he.le)

lemma four_step_bound (hv : Vanishes h w z) (hz : Vanishes h z z)
    (he : joint h 4 z w = ⊥) (h3 : Module.finrank ℂ (D h 3 z) ≤ 3)
    (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  have h4 := (restricted_le hv (by decide : 1 ≤ 3) he).trans h3
  simp only [Nat.reduceAdd] at h4
  exact restricted_cutoff hv hz (by decide) (by decide : 4 ≤ 7) he (by omega) hf

lemma four_step_sharp (hv : Vanishes h w z) (hz : Vanishes h z z)
    (he : joint h 4 z w = ⊥) (h3 : Module.finrank ℂ (D h 3 z) ≤ 2)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L := by
  have h4 := (restricted_le hv (by decide : 1 ≤ 3) he).trans h3
  simp only [Nat.reduceAdd] at h4
  exact restricted_cutoff hv hz (by decide) (by decide : 4 ≤ 6) he (by omega) hf


lemma D_one (h : TwoQuditOp 3) {z : V} (hz : z ≠ 0) :
    Module.finrank ℂ (D h 1 z) = 2 := by
  rw [← restrict_plane,restrict_one,plane_dim hz]

lemma D_two {u : V} (hu : ev z u = 1) (hy : LinearMap.ker (ev z) ≤ succ h u)
    (hz : Vanishes h z z) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    Module.finrank ℂ (D h 2 z) = 3 := by
  have hne : z ≠ 0 := Pencil.nonzero_ev (by rw [hu]; exact one_ne_zero : ev z u ≠ 0)
  have he := plane_exact hu hy hz 0
  simp only [Nat.reduceAdd,D_one _ hne,finrank_groundSpace1DOpenQ_two_eq_opKerQ,hk] at he
  omega

lemma D_three {u : V} (hu : ev z u = 1) (hy : LinearMap.ker (ev z) ≤ succ h u)
    (hz : Vanishes h z z) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    3 + Module.finrank ℂ (D h 3 z) = Module.finrank ℂ (GroundSpace1DOpenQ h 3) := by
  have he := plane_exact hu hy hz 1
  simpa only [Nat.reduceAdd,D_two hu hy hz hk] using he

lemma D_three_le {u : V} (hu : ev z u = 1) (hy : LinearMap.ker (ev z) ≤ succ h u)
    (hz : Vanishes h z z) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (D h 3 z) ≤ 3 := by
  by_contra! hlt
  apply hn
  apply qutrit_dimK_five_g3_ge_seven_ff h hk
  rw [← D_three hu hy hz hk]
  omega

lemma D_four_le {u : V} (hu : ev z u = 1) (hy : LinearMap.ker (ev z) ≤ succ h u)
    (hz : Vanishes h z z) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hw : Vanishes h w z) (he : joint h 4 z w = ⊥) :
    Module.finrank ℂ (D h 4 z) ≤ 3 :=
  (restricted_le hw (by decide : 1 ≤ 3) he).trans (D_three_le hu hy hz hk hn)

lemma restricted_cutoff_eight {u : V} (hu : ev z u = 1) (hy : LinearMap.ker (ev z) ≤ succ h u)
    (hz : Vanishes h z z) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hw : Vanishes h w z) (he : joint h 4 z w = ⊥)
    (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact hn (four_step_bound hw hz he (D_three_le hu hy hz hk hn) hf)

end
end QFront
end PU2
