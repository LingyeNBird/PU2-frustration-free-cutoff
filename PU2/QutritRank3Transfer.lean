module

public import PU2.QutritRank3Square

@[expose] public section


/-!
# Moving the first-site restriction

For a terminal edge out of u, restrict the first site to the plane
spanned by u and w. The w-coordinate T of the suffix satisfies another
first-site restriction. Two letters of T recover three letters of the
original tensor. This inverse is uniform in the length and in the tail.

If the map is onto at one length at least four, it stays onto at every
greater length. The proof glues inverse images along their last letters.
The obstruction on the new last bond belongs to the joint kernel, which
vanishes already at length three. For strict descent we need the two
plane equations generic only at one prescribed degree each.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

/-- The cut at t takes the z-restriction to the y-restriction,
and is injective on the restricted space starting in degree three. -/
structure Transfer (h : TwoQuditOp 3) (z t y : V) : Prop where
  joint_zero : joint h 3 z t = ⊥
  pair : ∀ M ∈ pencil h z, ev y (firstEval t M) = 0

/-- A relation killed on the left by a given source. -/
structure Incident (h : TwoQuditOp 3) (u : V) (J : Pair) : Prop where
  mem : J ∈ rowSpaceQ h
  nz : J ≠ 0
  kill : firstEval u J = 0

lemma FinCase.incident (F : FinCase h) (hs : HasSucc h u) :
    ∃ J, Incident h u J := by
  have he : succ h u ≠ ⊥ := fun h0 => (terminal_iff _ _).mpr h0 hs
  have hn := (Submodule.one_le_finrank_iff.mpr he)
  rw [← F.out_rank] at hn
  obtain ⟨J,hJ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hn)
  exact ⟨J.val,J.property,fun he => hne (Subtype.ext he),LinearMap.mem_ker.mp hJ⟩

lemma LastSource.fiber_bot (H : LastSource h u) (F : FinCase h) :
    fiber h 3 u = ⊥ := by
  obtain ⟨b,hb,he⟩ := H.source
  exact fiber_one_step h H.nz (line_rank (H.rank F).le hb he).le hb (H.terminal b hb he) 0

lemma split_columns {M : Pair} (hz : z ≠ 0) (hi : LinearIndependent ℂ ![u,w])
    (hzu : ev z u = 0) (hzw : ev z w = 0)
    (htu : ev t u = 0) (htw : ev t w = 1) (hm : firstEval z M = 0) :
    ∃ a, M = tensorVecQ u a + tensorVecQ w (firstEval t M) := by
  have hcol (j : Fin 3) : colAt j M ∈ LinearMap.ker (ev z) :=
    LinearMap.mem_ker.mpr (congrFun hm j)
  choose a b hab using fun j => mix_of_mem hi (plane_dim hz)
    (LinearMap.mem_ker.mpr hzu) (LinearMap.mem_ker.mpr hzw) (hcol j)
  have ht (j : Fin 3) : firstEval t M j = b j := by
    rw [← col_eval,hab,map_add,map_smul,map_smul,htu,htw,smul_zero,zero_add,smul_eq_mul,mul_one]
  refine ⟨a,?_⟩
  funext p
  change colAt p.2 M p.1 = u p.1 * a p.2 + w p.1 * firstEval t M p.2
  rw [hab,ht,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_comm (a _),mul_comm (b _)]

variable {J : Pair}

lemma Incident.independent (H : Incident h u J) (hu : u ≠ 0)
    (hy : firstEval w J ≠ 0) : LinearIndependent ℂ ![u,w] := by
  apply li_of_not_smul hu
  rintro c rfl
  exact hy (by rw [first_eval_smul,H.kill,smul_zero])

lemma Incident.pair (H : Incident h u J) (hz : z ≠ 0)
    (hi : LinearIndependent ℂ ![u,w]) (hzu : ev z u = 0) (hzw : ev z w = 0)
    (htu : ev t u = 0) (htw : ev t w = 1) {M : Pair} (hm : M ∈ pencil h z) :
    ev (firstEval w J) (firstEval t M) = 0 := by
  rw [pencil_eq_first,Submodule.mem_inf,LinearMap.mem_ker] at hm
  obtain ⟨a,ha⟩ := split_columns hz hi hzu hzw htu htw hm.2
  have e := (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp hm.1 J H.mem
  have dot (x b : V) : J ⬝ᵥ tensorVecQ x b = ev b (firstEval x J) :=
    (pair_left _ _ _ (⟨J,H.mem⟩ : rowSpaceQ h)).symm
  rw [ha,dotProduct_add,dot,dot,H.kill,map_zero,zero_add,ev_comm] at e
  exact e

/-- Only a nonzero evaluation at w is needed. No condition on the
outgoing determinant at w occurs in the construction. -/
theorem Incident.transfer (H : Incident h u J) (F : FinCase h) (L : LastSource h u)
    (hz : z ≠ 0) (hzu : ev z u = 0) (hzw : ev z w = 0) (hy : firstEval w J ≠ 0) :
    ∃ t, ev t u = 0 ∧ ev t w = 1 ∧ Transfer h z t (firstEval w J) := by
  have hi := H.independent L.nz hy
  obtain ⟨t,hw,hu⟩ := dual_left (pairLI_flip hi)
  have ht : LinearIndependent ℂ ![z,t] := by
    apply li_of_not_smul hz
    rintro c rfl
    rw [ev_comm,map_smul,ev_comm w z,hzw,smul_zero] at hw
    exact zero_ne_one hw
  exact ⟨t,hu,hw,joint_of_fiber L.nz hzu hu ht (L.fiber_bot F),
    fun _ hm => H.pair hz hi hzu hzw hu hw hm⟩

theorem Incident.move (H : Incident h u J) (F : FinCase h) (L : LastSource h u)
    (hy : firstEval w J ≠ 0) :
    ∃ t, Transfer h (normal u w) t (firstEval w J) := by
  obtain ⟨t,_,_,T⟩ := H.transfer F L (normal_ne (H.independent L.nz hy))
    (normal_left _ _) (normal_right _ _) hy
  exact ⟨t,T⟩

namespace Transfer

lemma joint_late (T : Transfer h z t y) (hn : 3 ≤ n) : joint h n z t = ⊥ :=
  joint_later (by decide) hn T.joint_zero

lemma image (T : Transfer h z t y) (hn : 1 ≤ n) :
    (D h (n+1) z).map (cut h n t) ≤ D h n y := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  rintro _ ⟨Φ,hΦ,rfl⟩
  rw [← restrict_plane,mem_first]
  intro s
  rw [cut_letter]
  exact LinearMap.mem_ker.mpr (T.pair _ (D_first_pair hΦ s))

lemma bound (T : Transfer h z t y) (hn : 2 ≤ n) :
    Module.finrank ℂ (D h (n+1) z) ≤ Module.finrank ℂ (D h n y) :=
  (rank_inj (T.joint_late (by omega : 3 ≤ n+1))).ge.trans
    (Submodule.finrank_mono (T.image (by omega)))

/-- Restriction to a prefix by fixing a suffix, from the right end. -/
def front (h : TwoQuditOp 3) (k : ℕ) :
    (r : ℕ) → (Fin r → Fin 3) → GS h (k+r) →ₗ[ℂ] GS h k
  | 0,_ => LinearMap.id
  | r+1,s => (front h k r (Fin.init s)).comp (dropLast h (k+r) (s (Fin.last r)))

/-- Same fixing of a suffix, with one extra site on the left. -/
def frontPlus (h : TwoQuditOp 3) (k : ℕ) :
    (r : ℕ) → (Fin r → Fin 3) → GS h (k+r+1) →ₗ[ℂ] GS h (k+1)
  | 0,_ => LinearMap.id
  | r+1,s => (frontPlus h k r (Fin.init s)).comp (dropLast h (k+r+1) (s (Fin.last r)))

lemma front_mem (s : Fin n → Fin 3) {Φ : GS h (m+n+1)}
    (hd : Φ ∈ D h (m+n+1) z) : frontPlus h m n s Φ ∈ D h (m+1) z := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    exact ih (Fin.init s) ((D_slices h (m+n) z Φ).mp hd _)

lemma front_cut (s : Fin n → Fin 3) (Φ : GS h (m+n+1)) :
    cut h m t (frontPlus h m n s Φ) = front h m n s (cut h (m+n) t Φ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frontPlus,front,LinearMap.comp_apply,LinearMap.comp_apply,ih,cut_dropLast]
    rfl

lemma invert_linear {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (L : E →ₗ[ℂ] F) (hi : LinearMap.ker L = ⊥) :
    ∃ g : F →ₗ[ℂ] E, g.comp L = LinearMap.id :=
  L.exists_leftInverse_of_injective hi

/-- A fixed linear inverse on two letters, extended arbitrarily off
the image. It reconstructs all three initial sites of every source
tensor, at every length, slice by slice. -/
theorem two_letter_inverse (T : Transfer h z t y) :
    ∃ I : GS h 2 →ₗ[ℂ] GS h 3, ∀ r (s : Fin r → Fin 3) (Φ : GS h (2+r+1)),
      Φ ∈ D h (2+r+1) z →
      I (front h 2 r s (cut h (2+r) t Φ)) = frontPlus h 2 r s Φ := by
  let A : D h 3 z →ₗ[ℂ] GS h 2 := (cut h 2 t).comp (D h 3 z).subtype
  have hk : LinearMap.ker A = ⊥ := by
    apply eq_bot_iff.mpr
    intro Φ hΦ
    have he : Φ.val ∈ joint h 3 z t := ⟨Φ.property,hΦ⟩
    rw [T.joint_zero,Submodule.mem_bot] at he
    rw [Submodule.mem_bot]
    exact Subtype.ext he
  have inv : ∃ g : GS h 2 →ₗ[ℂ] ↥(D h 3 z), g.comp A = LinearMap.id := by
    exact invert_linear (E := ↥(D h 3 z)) (F := GS h 2) A hk
  obtain ⟨g,hg⟩ := inv
  refine ⟨(D h 3 z).subtype.comp g,?_⟩
  intro r s Φ hd
  rw [← front_cut]
  let Ψ : D h 3 z := ⟨_,front_mem s hd⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hg Ψ)

/-- The target plane can differ from the source plane. -/
def Filled (h : TwoQuditOp 3) (n : ℕ) (z t y : V) : Prop :=
  ∀ Φ ∈ D h n y, ∃ Ψ ∈ D h (n+1) z, cut h n t Ψ = Φ

lemma filled_of_rank (T : Transfer h z t y) (hn : 2 ≤ n)
    (hle : Module.finrank ℂ (D h n y) ≤ Module.finrank ℂ (D h (n+1) z)) :
    Filled h n z t y := by
  have he := T.image (by omega : 1 ≤ n)
  have hj := T.joint_late (by omega : 3 ≤ n+1)
  have hh := Submodule.eq_of_le_of_finrank_eq he
    (le_antisymm (Submodule.finrank_mono he) (hle.trans (rank_inj hj).ge))
  intro Φ hΦ
  exact (show Φ ∈ (D h (n+1) z).map (cut h n t) by rw [hh]; exact hΦ)

lemma Filled.step (hs : Filled h (n+1) z t y) (he : joint h (n+1) z t = ⊥) :
    Filled h (n+2) z t y := by
  intro Φ hΦ
  choose f hf hh using (fun b => hs _ ((D_slices _ _ _ _).mp hΦ b))
  have hm := assemble_gs _ (restricted_defect he hf hh)
  refine ⟨⟨assemble f,hm⟩,(D_slices h (n+1) z _).mpr ?_,eq_of_drop_eq ?_⟩
  · intro b
    rw [assemble_drop]
    exact hf b
  · intro b
    rw [← cut_dropLast,assemble_drop,hh]

lemma filled_later (T : Transfer h z t y) (hm : 3 ≤ m) (hs : Filled h m z t y)
    (hle : m ≤ n) : Filled h n z t y := by
  induction n, hle using Nat.le_induction with
  | base => exact hs
  | succ n hn ih =>
    obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
    exact ih.step (T.joint_late (hm.trans hn))

lemma Filled.rank (hs : Filled h n z t y) :
    Module.finrank ℂ (D h n y) ≤ Module.finrank ℂ (D h (n+1) z) := by
  have hl : D h n y ≤ (D h (n+1) z).map (cut h n t) := fun Φ hΦ => hs Φ hΦ
  exact (Submodule.finrank_mono hl).trans (Submodule.finrank_map_le _ _)

end Transfer

/-- The two independent degree tests needed for the moving boundary.
Their planes can be chosen afresh at each induction step. -/
def CanMove (h : TwoQuditOp 3) : Prop :=
  ∀ m n : ℕ, 3 ≤ m → m ≤ n → ∃ z t y, Transfer h z t y ∧
    Module.finrank ℂ (D h (n+1) z) = dim h (n+1) ∧ Module.finrank ℂ (D h m y) = dim h m

lemma CanMove.later (H : CanMove h) (hm : 3 ≤ m)
    (hle : dim h m ≤ dim h (m+1)) (hn : m ≤ n) : dim h n ≤ dim h (n+1) := by
  obtain ⟨z,t,y,T,hz,hy⟩ := H m n hm hn
  have hs := T.filled_of_rank (by omega : 2 ≤ m) (hy.le.trans
    (hle.trans (dim_le h (m+1) z)))
  exact (dim_le h n y).trans ((T.filled_later hm hs hn).rank.trans hz.le)

theorem CanMove.drop (H : CanMove h) (hf : ¬ ∀ L, IsFF1DOpenQ h L)
    (hm : 3 ≤ m) (hp : 0 < dim h m) : dim h (m+1) < dim h m := by
  by_contra! hle
  apply hf
  have hh (n : ℕ) (hn : m ≤ n) : 0 < dim h n := by
    induction n, hn using Nat.le_induction with
    | base => exact hp
    | succ n hn ih => exact lt_of_lt_of_le ih (H.later hm hle hn)
  intro L
  have hg : IsFF1DOpenQ h (m+L) := (isFF1DOpenQ_iff_finrank_pos _ _).mpr
    (lt_of_lt_of_le (hh _ (by omega))
      ((dim_le _ _ 0).trans (Submodule.finrank_le _)))
  exact isFF1DOpenQ_mono (by omega) hg

end
end QR3
end PU2
