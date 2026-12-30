module

public import PU2.QutritRank3G9FreeConic

@[expose] public section


/-!
# Moving two restrictions through the same terminal point

Minimize the dimension over planes through b. Away from finitely
many directions on the conic of sources, the first plane is cut by
the normal to the source and b. The second is cut by the value at b
of the incident relation. The first choice has finite fibers by the
line test. The second determines the source because b is terminal.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

open QPoly MvPolynomial Forms

def Through (b z : V) := z ≠ 0 ∧ ev z b = 0

def throughDim (h : TwoQuditOp 3) (b : V) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ z, Through b z ∧ Module.finrank ℂ (D h n z) = k}

lemma Through.lower (hz : Through b z) (h : TwoQuditOp 3) (n : ℕ) :
    throughDim h b n ≤ Module.finrank ℂ (D h n z) :=
  Nat.sInf_le (show _ ∈ {k : ℕ | ∃ v, Through b v ∧ Module.finrank ℂ (D h n v) = k}
    from ⟨z,hz,rfl⟩)

lemma through_eq (hb : b ≠ 0) (h : TwoQuditOp 3) (n : ℕ) :
    ∃ z, Through b z ∧ Module.finrank ℂ (D h n z) = throughDim h b n := by
  obtain ⟨v,hv,hn⟩ := (Plane.mk _ (plane_dim hb)).exists_point
  exact Nat.sInf_mem (s := {k : ℕ | ∃ z, Through b z ∧ Module.finrank ℂ (D h n z) = k})
    ⟨_,v,⟨hn,(ev_comm _ _).trans (LinearMap.mem_ker.mp hv)⟩,rfl⟩

lemma through_le (hb : b ≠ 0) (h : TwoQuditOp 3) (n : ℕ) : dim h n ≤ throughDim h b n := by
  obtain ⟨z,_,hz⟩ := through_eq hb h n
  exact (dim_le h n z).trans_eq hz

def AboveMin (h : TwoQuditOp 3) (b : V) (n : ℕ) (z : V) :=
  Through b z ∧ throughDim h b n < Module.finrank ℂ (D h n z)

lemma few_above (hb : b ≠ 0) (h : TwoQuditOp 3) (n : ℕ) : Few (AboveMin h b n) := by
  obtain ⟨z,hz,hd⟩ := through_eq hb h n
  obtain ⟨w,hw,hi⟩ := second_of_two (plane_dim hb).ge hz.1
  let f : ℂ → V := fun c => z + c • w
  have hf : Curve f := (Curve.const z).add (Curve.smul Scalar.param (Curve.const w))
  let bad := {c : ℂ | ¬ Module.finrank ℂ (D h n (f c)) ≤ throughDim h b n}
  have h₀ : Module.finrank ℂ (D h n (f 0)) ≤ throughDim h b n := by
    have hf₀ : f 0 = z := by unfold f; rw [zero_smul,add_zero]
    rw [hf₀,hd]
  have ht : bad.Finite := stable_cut_le h n _ hf 0 h₀
  refine ⟨insert (ray w) ((fun c => ray (f c)) '' bad),(ht.image _).insert _,?_⟩
  rintro v hv ⟨hm,hg⟩
  obtain ⟨s,t,he⟩ := mix_of_mem hi (plane_dim hb)
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans hz.2)) hw
    (LinearMap.mem_ker.mpr ((ev_comm _ _).trans hm.2))
  by_cases hs : s = 0
  · rw [hs,zero_smul,zero_add] at he
    exact Set.mem_insert_iff.mpr (Or.inl
      (ray_of_mem hv (Submodule.mem_span_singleton.mpr ⟨t,he.symm⟩)))
  have hr : ray v = ray (f (t/s)) := by
    have hh : v = s • f (t/s) := by
      rw [he,show f (t/s) = z + _ from rfl,smul_add,smul_smul,mul_div_cancel₀ _ hs]
    rw [hh,ray_scale hs]
  have hbad : t/s ∈ bad := by
    rw [D_ray h n hr] at hg
    exact not_le.mpr hg
  exact Set.mem_insert_of_mem _ ⟨t/s,hbad,hr.symm⟩

variable {q r : Pol} {J : Pair}

lemma few_planes (C : Conic q) {A : V → Prop} (ha : Few A) :
    Few fun u => eval u q = 0 ∧ ∃ z, z ≠ 0 ∧ A z ∧ ev z u = 0 := by
  obtain ⟨s,hs,hn,hc⟩ := finite_reps ha
  apply (Few.finite_union (A := fun z u => eval u q = 0 ∧ ev z u = 0) hs
    (fun z hz => (C.2.2 z (hn z hz).1).few)).mono
  rintro _ _ ⟨hq,z,hz,hA,he⟩
  obtain ⟨t,ht,hr⟩ := hc z hz hA
  exact ⟨t,ht,hq,ray_ev_zero hr he⟩

lemma nonproduct_row (P : NoProducts h) (H : Incident h u J) : Nonproduct J := by
  rintro ⟨x,y,rfl⟩
  exact P x y (fun he => H.nz (by rw [he,tensor_zero_l]))
    (fun he => H.nz (by rw [he,tensor_zero_r])) H.mem

lemma terminal_eval (F : FinCase h) (ht : ¬ HasSucc h b) (H : Incident h u J) :
    firstEval b J ≠ 0 := by
  intro he
  exact ht (F.succ_iff.mpr ⟨J,H.mem,H.nz,he⟩)

lemma few_values (F : FinCase h) (P : NoProducts h) (ht : ¬ HasSucc h b)
    {A : V → Prop} (ha : Few A) :
    Few fun u => ∃ J, Incident h u J ∧ A (firstEval b J) := by
  apply ha.transfer (fun y u => ∃ J, Incident h u J ∧ firstEval b J = y)
  · rintro u _ ⟨J,H,hA⟩
    exact ⟨_,terminal_eval F ht H,hA,J,H,rfl⟩
  rintro _ _ u v _ _ hu hv _ _ ⟨J,H,rfl⟩ ⟨M,G,rfl⟩ hr
  obtain ⟨c,hc⟩ := scalar_of_ray hr
  have he : c • (⟨J,H.mem⟩ : rowSpaceQ h) = ⟨M,G.mem⟩ :=
    F.out_inj ht (by rw [map_smul]; exact hc)
  have hh : c • J = M := congrArg Subtype.val he
  exact (G.left_unique hv (nonproduct_row P G) hu (by rw [← hh,map_smul,H.kill,smul_zero])).symm

lemma few_nonterminal (K : Initial (revOp h)) (C : Arc h a q) :
    Few fun u => HasSucc h u ∧ ¬ LastSource h u := by
  have hf : Few fun u => ∃ v, v ≠ 0 ∧ (eval v q = 0 ∧ HasSucc h v) ∧
      tensorVecQ u v ∈ opKerQ h := by
    apply C.six.few.transfer (fun v u => tensorVecQ u v ∈ opKerQ h)
    · exact fun _ _ he => he
    rintro v w u t hv _ hu ht ⟨_,hs⟩ _ he hf hr
    have hm : t ∈ pred h v := ray_edge hf rfl hr.symm
    rw [K.incoming hv hs hu he] at hm
    exact (ray_of_mem ht hm).symm
  apply ((Few.point a).union hf).mono
  rintro u hu ⟨hs,hl⟩
  by_cases he : ray u = ray a
  · exact Or.inl he
  right
  by_contra hn
  exact hl ⟨hu,hs,fun v hv hk hs' => hn ⟨v,hv,⟨C.land hu he hk,hs'⟩,hk⟩⟩

/-- The two restrictions attain minima simultaneously, in arbitrary
degrees. Both normals annihilate b. -/
theorem move_through (K : Initial (revOp h)) (P : NoProducts h)
    (C : Arc h a q) (B : Arc (revOp h) b r) (m n : ℕ) :
    ∃ z t y, Through b z ∧ Through b y ∧ Transfer h z t y ∧
      Module.finrank ℂ (D h n z) = throughDim h b n ∧
      Module.finrank ℂ (D h m y) = throughDim h b m := by
  have F := C.fan.base
  have hb := B.fan.nz
  have ht : ¬ HasSucc h b := fun hs =>
    K b hb B.fan.rank.ge ((hasPred_rev _ _).mpr hs)
  have h₁ := few_planes B.smooth (few_above hb h n)
  have h₂ := few_values F P ht (few_above hb h m)
  obtain ⟨u,hu,hq,hg⟩ := Few.outside B.smooth.not_few
    ((few_nonterminal K C).union (h₁.union h₂))
  obtain ⟨hn,ho⟩ := not_or.mp hg
  obtain ⟨ho₁,ho₂⟩ := not_or.mp ho
  have L : LastSource h u :=
    not_not.mp (fun hl => hn ⟨(hasPred_rev _ _).mp (B.target hq),hl⟩)
  obtain ⟨M,G,he⟩ := B.kernel hq
  have H : Incident h u (flipPair M) :=
    ⟨(flip_relation _ _).mp G.mem,fun hh => G.nz (flip_injective
      (hh.trans (map_zero flipPair).symm)),he⟩
  have hy := terminal_eval F ht H
  have hz : Through b (normal u b) := ⟨normal_ne (H.independent hu hy),normal_right _ _⟩
  have hyb : Through b (firstEval b (flipPair M)) :=
    ⟨hy,by rw [ev_comm,← ev_swap_pair,last_flip,G.kill,map_zero]⟩
  obtain ⟨t,T⟩ := H.move F L hy
  refine ⟨_,t,_,hz,hyb,T,le_antisymm ?_ (hz.lower _ _),le_antisymm ?_ (hyb.lower _ _)⟩
  · exact le_of_not_gt (fun hh => ho₁ ⟨hq,_,hz.1,⟨hz,hh⟩,normal_left _ _⟩)
  exact le_of_not_gt (fun hh => ho₂ ⟨_,H,hyb,hh⟩)

lemma through_descend (K : Initial (revOp h)) (P : NoProducts h)
    (C : Arc h a q) (B : Arc (revOp h) b r) (hm : 3 ≤ m) :
    throughDim h b (m+1) ≤ throughDim h b m - 1 := by
  by_cases hz : throughDim h b m = 0
  · obtain ⟨z,hs,he⟩ := through_eq B.fan.nz h m
    have hd := D_vanish_step h (by omega : 2 ≤ m) (Submodule.finrank_eq_zero.mp (he.trans hz))
    exact (hs.lower _ _).trans (by rw [hd,finrank_bot]; exact Nat.zero_le _)
  by_contra! hn
  have hle : throughDim h b m ≤ throughDim h b (m+1) := by omega
  have hf (n : ℕ) (hl : m ≤ n) : 0 < throughDim h b n := by
    induction n, hl using Nat.le_induction with
    | base => exact Nat.pos_of_ne_zero hz
    | succ n hl ih =>
      obtain ⟨z,t,y,hs,ht,T,hr,he⟩ := move_through K P C B m (n+1)
      have H := T.filled_of_rank (by omega : 2 ≤ m) (he.le.trans (hle.trans (hs.lower _ _)))
      exact lt_of_lt_of_le ih ((ht.lower _ _).trans ((T.filled_later hm H hl).rank.trans_eq hr))
  obtain ⟨L,hL⟩ := not_forall.mp C.fan.base.finite
  obtain ⟨z,_,he⟩ := through_eq B.fan.nz h (m+L)
  have hp := lt_of_lt_of_le (hf (m+L) (by omega)) (he.ge.trans (Submodule.finrank_le _))
  exact hL (isFF1DOpenQ_mono (by omega) (hilb_positive.mp hp))

theorem pencil_bounds (F : Nine h) (K : Initial (revOp h)) (P : NoProducts h)
    (C : Arc h a q) (B : Arc (revOp h) b r) : MBounds h := by
  have hb := B.fan.nz
  obtain ⟨z,t,y,hs,ht,T,he,_⟩ := move_through K P C B 2 3
  have h₃ : throughDim h b 3 ≤ 3 :=
    he.ge.trans ((T.bound (by decide : 2 ≤ 2)).trans_eq
      ((pencil_finrank h y).trans (P.pencil_rank F.toFinCase ht.1)))
  have h₄ := through_descend K P C B (by decide : 3 ≤ 3)
  have h₅ := through_descend K P C B (by decide : 3 ≤ 4)
  have h₆ := through_descend K P C B (by decide : 3 ≤ 5)
  simp only [Nat.reduceAdd] at h₄ h₅ h₆
  have d4 : dim h 4 ≤ 2 := (through_le hb h 4).trans (by omega)
  have d5 : dim h 5 ≤ 1 := (through_le hb h 5).trans (by omega)
  have d6 : dim h 6 = 0 := Nat.eq_zero_of_le_zero ((through_le hb h 6).trans (by omega))
  have g4 : hilb h 4 ≤ 11 := (hilb_growth h 3).trans (by rw [F.cubic]; exact Nat.add_le_add_left d4 9)
  have g5 : hilb h 5 ≤ 12 := (hilb_growth h 4).trans (Nat.add_le_add g4 d5)
  have g6 : hilb h 6 ≤ 12 := (hilb_growth h 5).trans (Nat.add_le_add g5 d6.le)
  exact ⟨d4,d5,d6,g4,g5,g6⟩

end
end PU2.QR3.G9
