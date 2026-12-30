module

public import PU2.QutritRank3MoveAndThmS

@[expose] public section


/-!
# A three-letter inverse on the square stratum

A last source v is on the binary plane. Infinitely many such v have
predecessor u outside that plane with a single successor, and the
incident relation at u has rank two. Two independent finite exceptions
suffice for moving the cut. A lift of the projected suffix needs only
its first three letters. The obstruction to gluing lies in a joint
kernel that vanishes at four.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

namespace Move3

variable {a b : V} {J : Pair}

structure Prefix (h : TwoQuditOp 3) (u : V) : Prop where
  nz : u ≠ 0
  dead : fiber h 4 u = ⊥
  row : ∃ J, Incident h u J ∧ Nonproduct J

lemma build (A : Square h z) (hp : NoPred h) (L : LastSource h v)
    (hu : u ≠ 0) (hz : ev z u ≠ 0) (hb : ¬ Branches h u)
    (he : tensorVecQ u v ∈ opKerQ h) : Prefix h u := by
  have hs : succ h u = ray v := line_rank (by unfold Branches at hb; omega) L.nz he
  obtain ⟨J,H⟩ := A.base.incident ⟨v,L.nz,he⟩
  refine ⟨hu,?_,J,H,?_⟩
  · have hh := fiber_step h 2 hu hs
    rw [L.fiber_bot A.base,finrank_bot] at hh
    exact (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; exact hh.symm)).symm
  · rintro ⟨c,d,rfl⟩
    have hc : c ≠ 0 := fun hh => H.nz (by rw [hh,tensor_zero_l])
    have hd : d ≠ 0 := fun hh => H.nz (by rw [hh,tensor_zero_r])
    have hr := (A.factor.unique_product (simple_of_no_pred hp z)
      (show Factor h c d from ⟨A.base,hc,hd,H.mem⟩)).1
    have hh := H.kill
    rw [firstEval_tensor] at hh
    exact hz (ray_ev_zero hr.symm ((ev_comm _ _).trans ((smul_eq_zero.mp hh).resolve_right hd)))

theorem many (A : Square h z) (hp : NoPred h) : ¬ Few (Prefix h) := by
  intro hf
  have hi := simple_of_no_pred hp z
  have bad := (A.factor.predecessors_span hi A.nz).union
    (A.factor.few_targets hi ((few_branches hp).union hf))
  apply A.base.many_last hp
  apply bad.mono
  intro v _ L
  have hv := A.last_binary L
  obtain ⟨u,hu,he⟩ := A.factor.pred hv
  by_cases hz : ev z u = 0
  · exact Or.inl ⟨hv,u,hu,hz,he⟩
  exact Or.inr ⟨hv,u,hu,or_iff_not_imp_left.mpr (fun hb => build A hp L hu hz hb he),he⟩

def Root (h : TwoQuditOp 3) (v u : V) : Prop :=
  ∃ J, Incident h u J ∧ Nonproduct J ∧ lastEval v J = 0

lemma bad_root (F : FinCase h) (hp : NoPred h) {C : V → Prop} (hc : Few C) :
    Few fun u => ∃ v, v ≠ 0 ∧ C v ∧ Root h v u := by
  apply hc.transfer (Root h) (fun _ _ he => he)
  rintro v v' u u' hv _ hu hu' _ _ ⟨J,A,_,he⟩ ⟨K,B,hk,hf⟩ hr
  obtain ⟨c,hc⟩ := F.incoming_line hp hv A.mem A.nz he B.mem (last_ray hr.symm hf)
  exact (B.left_unique hu' hk hu (by rw [← hc,map_smul,A.kill,smul_zero])).symm

theorem select (A : Square h z) (hp : NoPred h) (m n : ℕ) :
    ∃ u w J, Prefix h u ∧ Incident h u J ∧ firstEval w J ≠ 0 ∧
      Module.finrank ℂ (D h n (normal u w)) = dim h n ∧
      Module.finrank ℂ (D h m (firstEval w J)) = dim h m := by
  have bad := (Pencil.bad_normal_finite (Good.nonzero.both (good_cut h n))).union
    (bad_root A.base hp (Pencil.bad_normal_finite (Good.nonzero.both (good_cut h m))))
  obtain ⟨u,hu,P,he⟩ := Few.outside (many A hp) bad
  obtain ⟨J,H,hj⟩ := P.row
  obtain ⟨v,hv,hv'⟩ := H.right_exists hu hj
  obtain ⟨a,⟨ha,ha'⟩,hau⟩ := not_not.mp
    (show ¬ ¬ ∃ a : V, (a ≠ 0 ∧ Module.finrank ℂ (D h n a) = dim h n) ∧ ev a u = 0
      from fun hn => he (Or.inl hn))
  obtain ⟨b,⟨hb,hb'⟩,hbv⟩ := not_not.mp
    (show ¬ ¬ ∃ b : V, (b ≠ 0 ∧ Module.finrank ℂ (D h m b) = dim h m) ∧ ev b v = 0
      from fun hn => he (Or.inr ⟨v,hv,hn,J,H,hj,hv'⟩))
  obtain ⟨w,hn,hw,hm⟩ := (normal_min hu ha hau ha').meet
    (H.row_min hu hj hv hv' hb hbv hb')
  exact ⟨u,w,J,P,H,hw,hn,hm⟩

structure Data (h : TwoQuditOp 3) (a t y : V) : Prop where
  zero : joint h 4 a t = ⊥
  pair : ∀ M ∈ pencil h a, ev y (firstEval t M) = 0

theorem choose (A : Square h z) (hp : NoPred h) (m n : ℕ) :
    ∃ a t y, Data h a t y ∧ Module.finrank ℂ (D h n a) = dim h n ∧
      Module.finrank ℂ (D h m y) = dim h m := by
  obtain ⟨u,w,J,P,H,hw,hn,hm⟩ := select A hp m n
  have hi := H.independent P.nz hw
  have ha := normal_ne hi
  obtain ⟨t,ht,hu⟩ := dual_left (pairLI_flip hi)
  have hl : LinearIndependent ℂ ![normal u w,t] := by
    apply li_of_not_smul ha
    rintro c rfl
    rw [ev_comm,map_smul,ev_comm w _,normal_right,smul_zero] at ht
    exact zero_ne_one ht
  exact ⟨_,_,_,⟨joint_of_fiber P.nz (normal_left _ _) hu hl P.dead,
    fun _ hh => H.pair ha hi (normal_left _ _) (normal_right _ _) hu ht hh⟩,hn,hm⟩

open Transfer

theorem inverse (T : Data h a t y) :
    ∃ I : GS h 3 →ₗ[ℂ] GS h 4, ∀ r (s : Fin r → Fin 3) (Φ : GS h (3+r+1)),
      Φ ∈ D h (3+r+1) a →
      I (front h 3 r s (cut h (3+r) t Φ)) = frontPlus h 3 r s Φ := by
  let L : D h 4 a →ₗ[ℂ] GS h 3 := (cut h 3 t).comp (D h 4 a).subtype
  have hk : LinearMap.ker L = ⊥ := by
    apply eq_bot_iff.mpr
    intro Φ hΦ
    have he : Φ.val ∈ joint h 4 a t := ⟨Φ.property,hΦ⟩
    rw [T.zero,Submodule.mem_bot] at he
    rw [Submodule.mem_bot]
    exact Subtype.ext he
  obtain ⟨g,hg⟩ := invert_linear (E := ↥(D h 4 a)) (F := GS h 3) L hk
  refine ⟨(D h 4 a).subtype.comp g,?_⟩
  intro r s Φ hd
  rw [← front_cut]
  let Ψ : D h 4 a := ⟨_,front_mem s hd⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hg Ψ)

lemma Data.image (T : Data h a t y) (hn : 1 ≤ n) :
    (D h (n+1) a).map (cut h n t) ≤ D h n y := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  rintro _ ⟨Φ,hΦ,rfl⟩
  rw [← restrict_plane,mem_first]
  intro s
  rw [cut_letter]
  exact LinearMap.mem_ker.mpr (T.pair _ (D_first_pair hΦ s))

lemma Data.inj (T : Data h a t y) (hn : 3 ≤ n) :
    Module.finrank ℂ (D h (n+1) a) =
      Module.finrank ℂ ((D h (n+1) a).map (cut h n t)) :=
  (rank_inj (joint_later (by decide) (by omega : 4 ≤ n+1) T.zero)).symm

lemma weak (A : Square h z) (hp : NoPred h) (hm : 3 ≤ m) : dim h (m+1) ≤ dim h m := by
  obtain ⟨a,t,y,T,hn,hy⟩ := choose A hp m (m+1)
  rw [← hn,← hy,T.inj hm]
  exact Submodule.finrank_mono (T.image (by omega))

theorem later (A : Square h z) (hp : NoPred h) (hm : 4 ≤ m)
    (hle : dim h m ≤ dim h (m+1)) (hn : m ≤ n) : dim h n ≤ dim h (n+1) := by
  obtain ⟨a,t,y,T,ha,hy⟩ := choose A hp m (n+1)
  have hs : Filled h m a t y := by
    have he := T.image (by omega : 1 ≤ m)
    have hh := Submodule.eq_of_le_of_finrank_eq he
      (le_antisymm (Submodule.finrank_mono he) (by rw [← T.inj (by omega),hy]; exact hle.trans (dim_le _ _ _)))
    intro Φ hΦ
    exact (show Φ ∈ (D h (m+1) a).map (cut h m t) by rw [hh]; exact hΦ)
  have hf : Filled h n a t y := by
    clear ha
    induction n, hn using Nat.le_induction with
    | base => exact hs
    | succ k hk ih =>
      obtain ⟨r,rfl⟩ : ∃ r, k = r+1 := ⟨k-1,by omega⟩
      exact ih.step (joint_later (by decide) (hm.trans hk) T.zero)
  exact (dim_le h n y).trans (hf.rank.trans ha.le)


theorem drop (A : Square h z) (hp : NoPred h) (hm : 4 ≤ m) (hd : 0 < dim h m) :
    dim h (m+1) < dim h m := by
  by_contra! he
  apply A.base.finite
  have hh (n : ℕ) (hn : m ≤ n) : 0 < dim h n := by
    induction n, hn using Nat.le_induction with
    | base => exact hd
    | succ n hn ih => exact lt_of_lt_of_le ih (later A hp hm he hn)
  intro L
  have hg : IsFF1DOpenQ h (m+L) := (isFF1DOpenQ_iff_finrank_pos _ _).mpr
    (lt_of_lt_of_le (hh _ (by omega)) ((dim_le _ _ 0).trans (Submodule.finrank_le _)))
  exact isFF1DOpenQ_mono (by omega) hg

lemma descend (A : Square h z) (hp : NoPred h) (hm : 4 ≤ m) :
    dim h (m+1) ≤ dim h m - 1 := by
  by_cases he : dim h m = 0
  · rw [dim_zero_of_le h (by omega : 2 ≤ m) (Nat.le_succ m) he]
    exact Nat.zero_le _
  exact Nat.le_sub_one_of_lt (drop A hp hm (Nat.pos_of_ne_zero he))

theorem first_bounds (A : Square h z) (hp : NoPred h) :
    dim h 4 = 4 ∧ dim h 5 ≤ 3 ∧ dim h 6 ≤ 2 ∧ dim h 7 ≤ 1 ∧ dim h 8 = 0 := by
  have h₃ : dim h 3 = 4 := by rw [A.base.cubic_dim,A.ten]
  have hl := hilb_growth h 3
  rw [A.g3,show 3+1 = 4 by decide,A.bounds.g4] at hl
  have h₄ := weak A hp (by decide : 3 ≤ 3)
  have h₅ := descend A hp (by decide : 4 ≤ 4)
  have h₆ := descend A hp (by decide : 4 ≤ 5)
  have h₇ := descend A hp (by decide : 4 ≤ 6)
  have h₈ := descend A hp (by decide : 4 ≤ 7)
  simp only [Nat.reduceAdd] at h₄ h₅ h₆ h₇ h₈
  omega

theorem seven (A : Square h z) (hp : NoPred h) (hd : dim h 5 ≤ 2) :
    hilb h 5 = 16 ∧ dim h 5 = 2 ∧ dim h 6 ≤ 1 ∧ dim h 7 = 0 ∧
    hilb h 6 ≤ 17 ∧ hilb h 7 ≤ 17 := by
  have h₆ := descend A hp (by decide : 4 ≤ 5)
  have h₇ := descend A hp (by decide : 4 ≤ 6)
  have e₅ := hilb_growth h 4
  have e₆ := hilb_growth h 5
  have e₇ := hilb_growth h 6
  have hg := A.bounds.g4
  have hv := A.bounds.g5
  simp only [Nat.reduceAdd] at h₆ h₇ e₅ e₆ e₇
  omega

end Move3

end
end G10
end QR3
end PU2
