module

public import PU2.QutritRank3GenericCubic

@[expose] public section


/-!
# Genericity of the two moving planes

Every last source has a unique incident relation up to scaling. A
non-product incident relation has rank two, hence a unique right kernel
direction. Infinitely many such right kernels suffice. The source and
the right kernel are required to avoid separate finite sets of rays.

Without a predecessor plane the right kernel determines the source too.
In that case infinitely many last sources with non-product relations
already suffice.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open QPoly

variable {J K : Pair}

lemma first_ray (hr : ray x = ray y) (he : firstEval x J = 0) : firstEval y J = 0 := by
  obtain ⟨c,rfl⟩ := scalar_of_ray hr
  rw [first_eval_smul,he,smul_zero]

lemma last_ray (hr : ray x = ray y) (he : lastEval x J = 0) : lastEval y J = 0 := by
  rw [← first_flip] at he ⊢
  exact first_ray hr he

lemma D_ray (h : TwoQuditOp 3) (n : ℕ) (hr : ray x = ray y) : D h n x = D h n y := by
  cases n with
  | zero => rfl
  | succ n =>
    apply le_antisymm
    · obtain ⟨c,rfl⟩ := scalar_of_ray hr
      intro Φ hΦ
      rw [D_succ,LinearMap.mem_ker,QSkew.cut_smul,LinearMap.mem_ker.mp hΦ,smul_zero]
    · obtain ⟨c,rfl⟩ := scalar_of_ray hr.symm
      intro Φ hΦ
      rw [D_succ,LinearMap.mem_ker,QSkew.cut_smul,LinearMap.mem_ker.mp hΦ,smul_zero]

lemma Incident.right_ker (H : Incident h u J) (hu : u ≠ 0) (hp : Nonproduct J)
    (hv : v ≠ 0) (he : lastEval v J = 0) :
    perp (LinearMap.range (rows J)) = ray v := by
  have hr := perp_rank (LinearMap.range (rows J))
  rw [H.rank_two hu hp] at hr
  exact line_rank (by omega) hv ((rows_perp _ _).mpr he)

lemma Incident.right_unique (H : Incident h u J) (hu : u ≠ 0) (hp : Nonproduct J)
    (hv : v ≠ 0) (hw : w ≠ 0) (he : lastEval v J = 0) (he' : lastEval w J = 0) :
    ray v = ray w :=
  (H.right_ker hu hp hv he).symm.trans (H.right_ker hu hp hw he')

lemma Incident.left_unique (H : Incident h u J) (hu : u ≠ 0) (hp : Nonproduct J)
    (hw : w ≠ 0) (he : firstEval w J = 0) : ray u = ray w :=
  (ray_of_mem hw ((H.left_ker hu hp) ▸
    (show w ∈ LinearMap.ker (rows J) from LinearMap.mem_ker.mpr he))).symm

lemma LastSource.line (L : LastSource h u) (F : FinCase h) (H : Incident h u J)
    (H' : Incident h u K) : ∃ c : ℂ, c • J = K := by
  have hJ : J ∈ pencil (koszulDualOp h) u := by
    rw [pencil_eq_first,opKerQ_koszulDualOp]
    exact ⟨H.mem,LinearMap.mem_ker.mpr H.kill⟩
  have hK : K ∈ pencil (koszulDualOp h) u := by
    rw [pencil_eq_first,opKerQ_koszulDualOp]
    exact ⟨H'.mem,LinearMap.mem_ker.mpr H'.kill⟩
  have hr := (F.dual_restriction u).trans (L.rank F)
  rw [line_rank hr.le H.nz hJ] at hK
  exact Submodule.mem_span_singleton.mp hK

lemma FinCase.incoming_line (F : FinCase h) (hp : NoPred h) (hv : v ≠ 0)
    (hJ : J ∈ rowSpaceQ h) (hn : J ≠ 0) (he : lastEval v J = 0)
    (hK : K ∈ rowSpaceQ h) (he' : lastEval v K = 0) : ∃ c : ℂ, c • J = K := by
  let j : rowSpaceQ h := ⟨J,hJ⟩
  let k : rowSpaceQ h := ⟨K,hK⟩
  have hj : j ∈ LinearMap.ker (incoming h v) :=
    LinearMap.mem_ker.mpr ((incoming_eq _ _ _).trans he)
  have hk : k ∈ LinearMap.ker (incoming h v) :=
    LinearMap.mem_ker.mpr ((incoming_eq _ _ _).trans he')
  have hj' : j ≠ 0 := fun h₀ => hn (congrArg Subtype.val h₀)
  have hr := (F.in_rank v).le.trans (hp v hv)
  rw [line_rank hr hj' hj] at hk
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hk
  exact ⟨c,congrArg Subtype.val hc⟩

/-- A terminal edge with a rank-two relation and specified right kernel. -/
def Link (h : TwoQuditOp 3) (u v : V) : Prop :=
  LastSource h u ∧ v ≠ 0 ∧ ∃ J, Incident h u J ∧ Nonproduct J ∧ lastEval v J = 0

def Movers (h : TwoQuditOp 3) (u : V) : Prop :=
  LastSource h u ∧ ∃ J, Incident h u J ∧ Nonproduct J

def Ends (h : TwoQuditOp 3) (v : V) : Prop := ∃ u, Link h u v

lemma Movers.link (H : Movers h u) : ∃ v, Link h u v := by
  obtain ⟨L,J,H,hp⟩ := H
  obtain ⟨v,hv,he⟩ := H.right_exists L.nz hp
  exact ⟨v,L,hv,J,H,hp,he⟩

lemma Link.mover (H : Link h u v) : Movers h u := by
  obtain ⟨L,_,J,H,hp,_⟩ := H
  exact ⟨L,J,H,hp⟩

lemma Link.unique_end (H : Link h u v) (H' : Link h x y) (F : FinCase h) (hr : ray u = ray x) :
    ray v = ray y := by
  obtain ⟨L,hv,J,A,_,he⟩ := H
  obtain ⟨L',hy,K,B,hp,he'⟩ := H'
  obtain ⟨c,hc⟩ := L.line F A ⟨B.mem,B.nz,first_ray hr.symm B.kill⟩
  exact B.right_unique L'.nz hp hv hy (by rw [← hc,map_smul,he,smul_zero]) he'

lemma Link.unique_start (H : Link h u v) (H' : Link h x y) (F : FinCase h)
    (hp : NoPred h) (hr : ray v = ray y) : ray u = ray x := by
  obtain ⟨L,hv,J,A,_,he⟩ := H
  obtain ⟨L',_,K,B,hk,he'⟩ := H'
  obtain ⟨c,hc⟩ := F.incoming_line hp hv A.mem A.nz he B.mem (last_ray hr.symm he')
  exact (B.left_unique L'.nz hk L.nz (by rw [← hc,map_smul,A.kill,smul_zero])).symm

lemma FinCase.ends_many (F : FinCase h) (hp : NoPred h) (hm : ¬ Few (Movers h)) :
    ¬ Few (Ends h) := by
  intro hf
  apply hm
  apply hf.transfer (fun v u => Link h u v)
  · intro u _ H
    obtain ⟨v,hv⟩ := H.link
    exact ⟨v,hv.2.1,⟨u,hv⟩,hv⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ H H' => H.unique_start H' F hp


lemma FinCase.few_from (F : FinCase h) {A : V → Prop} (ha : Few A) :
    Few fun v => ∃ u, A u ∧ Link h u v := by
  apply ha.transfer (Link h)
  · rintro _ _ ⟨u,hu,H⟩
    exact ⟨u,H.1.nz,hu,H⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ H H' => H.unique_end H' F

theorem FinCase.simultaneous (F : FinCase h) (H : ¬ Few (Ends h))
    {A B : V → Prop} (ha : Good A) (hb : Good B) :
    ∃ u v, Link h u v ∧ (∃ z, z ≠ 0 ∧ A z ∧ ev z u = 0) ∧
      ∃ y, y ≠ 0 ∧ B y ∧ ev y v = 0 := by
  have h₁ := F.few_from (Pencil.bad_normal_finite (Good.nonzero.both ha))
  have h₂ := Pencil.bad_normal_finite (Good.nonzero.both hb)
  obtain ⟨v,_,⟨u,H⟩,he⟩ := Few.outside H (h₁.union h₂)
  have hx := not_or.mp he
  obtain ⟨z,⟨hz,ha⟩,hu⟩ := not_not.mp (show ¬ ¬ ∃ z, (z ≠ 0 ∧ A z) ∧ ev z u = 0
    from fun hn => hx.1 ⟨u,hn,H⟩)
  obtain ⟨y,⟨hy,hb⟩,hv⟩ := not_not.mp hx.2
  exact ⟨u,v,H,⟨z,hz,ha,hu⟩,y,hy,hb,hv⟩

lemma normal_min (hu : u ≠ 0) (hz : z ≠ 0) (he : ev z u = 0)
    (hr : Module.finrank ℂ (D h n z) = dim h n) :
    Good fun w => Module.finrank ℂ (D h n (normal u w)) = dim h n := by
  obtain ⟨w,hw,hi⟩ := second_of_two (plane_dim hz).ge hu
  have hh := normal_unique hi hz he (LinearMap.mem_ker.mp hw)
  exact ⟨Stable.pull (good_cut h n).stable (fun hc => normal_curve (Curve.const u) hc),
    w,(congrArg (fun S : Submodule ℂ (GS h n) => Module.finrank ℂ S)
      (D_ray h n hh).symm).trans hr⟩

lemma Incident.row_min (H : Incident h u J) (hu : u ≠ 0) (hp : Nonproduct J)
    (hv : v ≠ 0) (he : lastEval v J = 0)
    (hy : y ≠ 0) (hyv : ev y v = 0) (hr : Module.finrank ℂ (D h n y) = dim h n) :
    Good fun w => firstEval w J ≠ 0 ∧ Module.finrank ℂ (D h n (firstEval w J)) = dim h n := by
  have hm : y ∈ LinearMap.range (rows J) := by
    rw [H.range_eq hu hp hv he,LinearMap.mem_ker,ev_comm]
    exact hyv
  obtain ⟨w,rfl⟩ := hm
  exact ⟨Stable.pull (Good.nonzero.both (good_cut h n)).stable (fun hc => hc.map (rows J)),w,hy,hr⟩

/-- Choose both boundaries by a single w. The two rank tests can
refer to unrelated degrees. -/
theorem FinCase.moving_minima (F : FinCase h) (H : ¬ Few (Ends h)) (m n : ℕ) :
    ∃ z t y, Transfer h z t y ∧ Module.finrank ℂ (D h n z) = dim h n ∧
      Module.finrank ℂ (D h m y) = dim h m := by
  obtain ⟨u,v,⟨L,hv,J,A,hp,he⟩,⟨z,hz,hr,hu⟩,y,hy,hs,hw⟩ :=
    F.simultaneous H (good_cut h n) (good_cut h m)
  obtain ⟨w,hn,hne,hm⟩ := (normal_min L.nz hz hu hr).meet
    (A.row_min L.nz hp hv he hy hw hs)
  obtain ⟨t,T⟩ := A.move F L hne
  exact ⟨_,_,_,T,hn,hm⟩

theorem FinCase.canMove (F : FinCase h) (H : ¬ Few (Ends h)) : CanMove h :=
  fun m n _ _ => F.moving_minima H m (n+1)

theorem FinCase.move_of_no_pred (F : FinCase h) (hp : NoPred h) (H : ¬ Few (Movers h)) :
    CanMove h := F.canMove (F.ends_many hp H)

theorem FinCase.strict_move (F : FinCase h) (H : ¬ Few (Ends h)) (hm : 3 ≤ m)
    (hp : 0 < dim h m) : dim h (m+1) < dim h m :=
  (F.canMove H).drop F.finite hm hp

lemma CanMove.descend (H : CanMove h) (hf : ¬ ∀ L, IsFF1DOpenQ h L) (hm : 3 ≤ m) :
    dim h (m+1) ≤ dim h m - 1 := by
  by_cases he : dim h m = 0
  · rw [dim_zero_of_le h (by omega : 2 ≤ m) (Nat.le_succ m) he]
    exact Nat.zero_le _
  have hh := H.drop hf hm (Nat.pos_of_ne_zero he)
  omega

theorem CanMove.cost (H : CanMove h) (hf : ¬ ∀ L, IsFF1DOpenQ h L)
    (hm : 3 ≤ m) (hn : m ≤ n) : dim h n ≤ dim h m - (n-m) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have he := H.descend hf (hm.trans hn)
    omega

theorem CanMove.zero (H : CanMove h) (hf : ¬ ∀ L, IsFF1DOpenQ h L)
    (hm : 3 ≤ m) (hn : m + dim h m ≤ n) : dim h n = 0 := by
  have he := H.cost hf hm (by omega : m ≤ n)
  omega

end
end QR3

/-- The move lemma, using the right kernels of rank-two incident
relations at last sources. The finite hypothesis is the negation of
survival at every length. -/
theorem qutrit_rank_three_move (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hm : ¬ QBranch.Few (QR3.Ends h))
    {n : ℕ} (hl : 4 ≤ n) (hp : 0 < QBoundary.dim h (n-1)) :
    QBoundary.dim h n < QBoundary.dim h (n-1) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  exact (QR3.FinCase.mk hk hn).strict_move hm (by omega : 3 ≤ m) hp

end PU2
