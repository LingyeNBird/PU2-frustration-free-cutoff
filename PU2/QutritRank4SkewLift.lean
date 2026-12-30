module

public import PU2.QutritRank4SharedMixed

@[expose] public section


/-!
# Two commuting factors force the Hilbert profile

Suppose u v and v u vanish in the commuting plane. Assume the common
pair kernel has dimension at most one and the common cubic kernel is
zero. If a finite example survived at six then the restrictions at each
factor would have dimensions 3,2,1,0 from degree three. We show more.

Start with the image of the u-cut from degree six. It fills the v-kernel
at degree five. If a cut fills this kernel in one degree, at the preceding
degree it contains the restricted cut by a complementary letter. Equality
would lift by the last-bond defect argument and give indefinite survival.
Thus it also fills the v-kernel one degree earlier whenever the restricted
drop was one. This proves the full profile in degrees three through six,
including the repeated-factor case.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
noncomputable section

variable {h : TwoQuditOp 3} {x y u v w : V} {n : ℕ}

/-- Surjectivity onto a restricted space. -/
def Fills (h : TwoQuditOp 3) (n : ℕ) (u v : V) : Prop :=
  D h n v ≤ LinearMap.range (cut h n u)

lemma Fills.restricted (hf : Fills h (n+1) u v) (hc : Comm h u w) :
    (D h (n+1) v).map (cut h n w) ≤ LinearMap.range (cut h n u) := by
  rintro _ ⟨Φ,hΦ,rfl⟩
  obtain ⟨Ψ,rfl⟩ := hf hΦ
  exact ⟨_,(hc.cuts Ψ).symm⟩

lemma lift_from_containment (hf : Fills h (n+2) u v) (hj : joint h (n+1) v w = ⊥)
    (hle : LinearMap.range (cut h (n+1) u) ≤ (D h (n+2) v).map (cut h (n+1) w)) :
    Onto h (n+2) v w := by
  intro Φ hΦ
  obtain ⟨Ψ,rfl⟩ := hf hΦ
  have lifts (b : Fin 3) :
      ∃ f ∈ D h (n+2) v, cut h (n+1) w f =
        dropLast h (n+1) b (cut h (n+2) u Ψ) := by
    apply hle
    exact ⟨_,cut_dropLast _ _ _ _ Ψ⟩
  choose f hh he using lifts
  have hm := assemble_gs _ (restricted_defect hj hh he)
  refine ⟨⟨assemble f,hm⟩,(D_slices h (n+1) v _).mpr ?_,eq_of_drop_eq ?_⟩
  · intro b
    rw [assemble_drop]
    exact hh b
  · intro b
    rw [← cut_dropLast,assemble_drop,he]

lemma Fills.strict (hf : Fills h (n+2) u v) (hc : Comm h u w)
    (hj : joint h (n+1) v w = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hp : 0 < Module.finrank ℂ (D h (n+2) v)) :
    Module.finrank ℂ (D h (n+2) v) <
      Module.finrank ℂ (LinearMap.range (cut h (n+1) u)) := by
  by_contra! hle
  have hh := hf.restricted hc
  have he := Submodule.eq_of_le_of_finrank_eq hh
    (le_antisymm (Submodule.finrank_mono hh) (hle.trans (rank_inj (joint_step hj)).ge))
  have ho := lift_from_containment hf hj he.ge
  exact hn (ho.ff (by omega) (joint_step hj) hp)

lemma Fills.earlier (hf : Fills h (n+2) u v) (hc : Comm h u w)
    (hj : joint h (n+1) v w = ⊥) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hv : Vanishes h u v) (hp : 0 < Module.finrank ℂ (D h (n+2) v))
    (hd : Module.finrank ℂ (D h (n+1) v) ≤ Module.finrank ℂ (D h (n+2) v) + 1) :
    Fills h (n+1) u v := by
  have hh := hv.range (by omega : 1 ≤ n+1)
  have he := hf.strict hc hj hn hp
  exact (Submodule.eq_of_le_of_finrank_eq hh
    (le_antisymm (Submodule.finrank_mono hh) (by omega))).ge

lemma Fills.rank (hf : Fills h (n+1) u v) (hv : Vanishes h u v) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (n+2)) =
      Module.finrank ℂ (D h (n+1) v) + Module.finrank ℂ (D h (n+2) u) := by
  have he := le_antisymm (hv.range (by omega : 1 ≤ n+1)) hf
  rw [← cut_rank_nullity h (n+1) u,he]

structure ShortJoint (h : TwoQuditOp 3) (x y : V) : Prop where
  comm : Comm h x y
  li : LinearIndependent ℂ ![x,y]
  finite : ¬ ∀ L, IsFF1DOpenQ h L
  live : IsFF1DOpenQ h 6
  pair : Module.finrank ℂ (joint h 2 x y) ≤ 1
  third : joint h 3 x y = ⊥

/-- Data about a direction and one complementary letter. -/
structure Way (h : TwoQuditOp 3) (u w : V) : Prop where
  comm : Comm h u w
  nz : u ≠ 0
  finite : ¬ ∀ L, IsFF1DOpenQ h L
  live : IsFF1DOpenQ h 6
  pair : Module.finrank ℂ (joint h 2 u w) ≤ 1
  third : joint h 3 u w = ⊥

lemma ShortJoint.swap (H : ShortJoint h x y) : ShortJoint h y x :=
  ⟨H.comm.symm,pairLI_flip H.li,H.finite,H.live,by rw [joint_swap]; exact H.pair,
    by rw [joint_swap]; exact H.third⟩

lemma ShortJoint.left (H : ShortJoint h x y) {a b : ℂ} (ha : a ≠ 0) :
    Way h (a • x+b • y) y := by
  have hc := H.comm.mixed a b 0 1
  rw [zero_smul,one_smul,zero_add] at hc
  exact ⟨hc,mixed_ne H.li (Or.inl ha),H.finite,H.live,
    (Submodule.finrank_mono (joint_mixed_left ha _ _ _ _)).trans H.pair,
    le_bot_iff.mp ((joint_mixed_left ha _ _ _ _).trans H.third.le)⟩

lemma ShortJoint.choose (H : ShortJoint h x y) {l : Lin} (hl : l.nz) :
    ∃ w, Way h (l.val x y) w ∧ (w = x ∨ w = y) := by
  rcases hl with ha | hb
  · exact ⟨y,H.left ha,Or.inr rfl⟩
  · refine ⟨x,?_,Or.inl rfl⟩
    rw [Lin.val,add_comm]
    exact H.swap.left hb

lemma Way.six (H : Way h u w) : D h 6 u = ⊥ :=
  H.comm.six H.nz H.pair H.third H.finite

lemma Way.cost (H : Way h u w) : Module.finrank ℂ (D h 3 u) ≤ 3 :=
  H.comm.three_le H.nz H.pair H.third

lemma Way.five (H : Way h v w) (hu : D h 6 u = ⊥) (hv : Vanishes h u v) :
    0 < Module.finrank ℂ (D h 5 v) := by
  have hp := (isFF1DOpenQ_iff_finrank_pos _ _).mp H.live
  have he := cut_rank_nullity h 5 u
  rw [hu,finrank_bot,add_zero] at he
  exact lt_of_lt_of_le (hp.trans_eq he.symm)
    (Submodule.finrank_mono (hv.range (by decide : 1 ≤ 5)))

structure RestrictedProfile (h : TwoQuditOp 3) (v : V) : Prop where
  three : Module.finrank ℂ (D h 3 v) = 3
  four : Module.finrank ℂ (D h 4 v) = 2
  five : Module.finrank ℂ (D h 5 v) = 1
  six : Module.finrank ℂ (D h 6 v) = 0

lemma Way.profile (H : Way h v w) (hu : D h 6 u = ⊥) (hv : Vanishes h u v) :
    RestrictedProfile h v := by
  have h₅ := H.five hu hv
  have h₄ := restricted_pos_of_later (by decide : 2 ≤ 4) (by decide : 4 ≤ 5) h₅
  have h₃ := restricted_pos_of_later (by decide : 2 ≤ 3) (by decide : 3 ≤ 5) h₅
  have he := H.comm.strict (by decide) H.third H.finite h₃
  have hf := H.comm.strict (by decide) (joint_step H.third) H.finite h₄
  have hg := H.cost
  simp only [Nat.reduceAdd] at he hf
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [H.six,finrank_bot]

lemma Way.fill5 (H : Way h v w) (hu : D h 6 u = ⊥) (hv : Vanishes h u v) :
    Fills h 5 u v := by
  have h₅ := (H.profile hu hv).five
  have hp := (isFF1DOpenQ_iff_finrank_pos _ _).mp H.live
  have he := cut_rank_nullity h 5 u
  rw [hu,finrank_bot,add_zero] at he
  have hh := hv.range (by decide : 1 ≤ 5)
  simp only [Nat.reduceAdd] at he
  exact (Submodule.eq_of_le_of_finrank_eq hh
    (le_antisymm (Submodule.finrank_mono hh) (by omega))).ge

lemma Way.fill4 (H : Way h v w) (hu : D h 6 u = ⊥) (hv : Vanishes h u v)
    (hc : Comm h u w) : Fills h 4 u v := by
  have P := H.profile hu hv
  exact (H.fill5 hu hv).earlier hc (joint_step H.third) H.finite hv
    (by rw [P.five]; decide) (by rw [P.five,P.four])

lemma Way.fill3 (H : Way h v w) (hu : D h 6 u = ⊥) (hv : Vanishes h u v)
    (hc : Comm h u w) : Fills h 3 u v := by
  have P := H.profile hu hv
  exact (H.fill4 hu hv hc).earlier hc H.third H.finite hv
    (by rw [P.four]; decide) (by rw [P.four,P.three])

lemma Way.range_two (H : Way h v w) (hu : D h 6 u = ⊥) (hv : Vanishes h u v)
    (hc : Comm h u w) : 3 ≤ Module.finrank ℂ (LinearMap.range (cut h 2 u)) := by
  have hh := Submodule.finrank_mono ((H.fill3 hu hv hc).restricted hc)
  rwa [rank_inj H.third,(H.profile hu hv).three] at hh

structure Forced (h : TwoQuditOp 3) : Prop where
  three : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6
  four : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 5
  five : Module.finrank ℂ (GroundSpace1DOpenQ h 5) = 3
  six : Module.finrank ℂ (GroundSpace1DOpenQ h 6) = 1

theorem force_of_ways {w' : V} (H : Way h v w) (J : Way h u w')
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hv : Vanishes h u v)
    (hu : Vanishes h v u) (hc : Comm h u w) : Forced h := by
  have P := H.profile J.six hv
  have Q := J.profile H.six hu
  constructor
  · have ht := cut_rank_nullity h 2 u
    have hh := H.range_two J.six hv hc
    have hl := (finite_cubic_range hk H.finite).2
    rw [Q.three] at ht
    simp only [Nat.reduceAdd] at ht
    omega
  · rw [(H.fill3 J.six hv hc).rank hv,P.three,Q.four]
  · rw [(H.fill4 J.six hv hc).rank hv,P.four,Q.five]
  · rw [(H.fill5 J.six hv).rank hv,P.five,Q.six]

lemma Bad.force {e : Frame} {p : Quad} (B : Bad h e) (hp : BinaryRel h e p) (hn : p.nz)
    (h₂ : Module.finrank ℂ (joint h 2 e.a e.b) ≤ 1)
    (h₃ : joint h 3 e.a e.b = ⊥) : Forced h := by
  let S : ShortJoint h e.a e.b := ⟨B.comm,e.ab,B.finite,B.live,h₂,h₃⟩
  obtain ⟨l,m,hl,hm,hv,hu⟩ := hp.factors hn B.comm
  obtain ⟨w,H,hw⟩ := S.choose hm
  obtain ⟨w',J,_⟩ := S.choose hl
  apply force_of_ways H J B.dimK hv hu
  rcases hw with rfl | rfl
  · have he := B.comm.mixed l.a l.b 1 0
    rwa [one_smul,zero_smul,add_zero] at he
  · have he := B.comm.mixed l.a l.b 0 1
    rwa [one_smul,zero_smul,zero_add] at he


/-- A binary product in the row space, expressed independently of a
particular choice of the two letters. -/
structure FactorCase (h : TwoQuditOp 3) (e : Frame) (u v : V) : Prop where
  bad : Bad h e
  nu : u ≠ 0
  nv : v ≠ 0
  left : ev u (pole e) = 0
  right : ev v (pole e) = 0
  uv : Vanishes h u v
  vu : Vanishes h v u

lemma Bad.factors {e : Frame} {p : Quad} (B : Bad h e) (hn : p.nz) (hp : BinaryRel h e p) :
    ∃ u v, FactorCase h e u v := by
  obtain ⟨l,m,hl,hm,hv,hu⟩ := hp.factors hn B.comm
  refine ⟨l.val e.a e.b,m.val e.a e.b,B,mixed_ne e.ab hl,mixed_ne e.ab hm,?_,?_,hv,hu⟩
  · simp [Lin.eval,pole_a,pole_b,Lin.atPair]
  · simp [Lin.eval,pole_a,pole_b,Lin.atPair]

variable {e f : Frame}

lemma FactorCase.reverse (H : FactorCase h e u v) : FactorCase (revOp h) e u v :=
  ⟨H.bad.reverse,H.nu,H.nv,H.left,H.right,H.vu.reverse,H.uv.reverse⟩

lemma FactorCase.exchange (H : FactorCase h e u v) : FactorCase h e v u :=
  ⟨H.bad,H.nv,H.nu,H.right,H.left,H.vu,H.uv⟩

lemma FactorCase.change (H : FactorCase h e u v) (he : pole f = pole e) :
    FactorCase h f u v := by
  have ha : ev f.a (pole e) = 0 := he ▸ pole_a f
  have hb : ev f.b (pole e) = 0 := he ▸ pole_b f
  exact ⟨H.bad.change ((plane_iff e f.a).mpr ha) ((plane_iff e f.b).mpr hb),H.nu,H.nv,
    he.symm ▸ H.left,he.symm ▸ H.right,H.uv,H.vu⟩

lemma direction (hx : ev x (pole e) = 0) (hn : x ≠ 0) :
    ∃ l : Lin, l.nz ∧ x = l.val e.a e.b := by
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp ((plane_iff e x).mpr hx)
  refine ⟨⟨a,b⟩,?_,he.symm⟩
  by_contra hz
  simp only [Lin.nz,ne_eq,not_or,not_not] at hz
  exact hn (by rw [← he,hz.1,hz.2,zero_smul,zero_smul,zero_add])

lemma FactorCase.force (H : FactorCase h e u v)
    (h₂ : Module.finrank ℂ (joint h 2 e.a e.b) ≤ 1)
    (h₃ : joint h 3 e.a e.b = ⊥) : Forced h := by
  let S : ShortJoint h e.a e.b :=
    ⟨H.bad.comm,e.ab,H.bad.finite,H.bad.live,h₂,h₃⟩
  obtain ⟨l,hl,hx⟩ := direction H.left H.nu
  obtain ⟨m,hm,hy⟩ := direction H.right H.nv
  obtain ⟨w,Hw,hw⟩ := S.choose hm
  obtain ⟨w',Hw',_⟩ := S.choose hl
  rw [← hy] at Hw
  rw [← hx] at Hw'
  apply force_of_ways Hw Hw' H.bad.dimK H.uv H.vu
  apply H.bad.comm.plane ((plane_iff e u).mpr H.left)
  exact Submodule.subset_span (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw)

lemma small_side (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hx : x ≠ 0) :
    Module.finrank ℂ (succ h x) ≤ 1 ∨ Module.finrank ℂ (pred h x) ≤ 1 := by
  by_contra! he
  obtain ⟨v,hv,hs,hp⟩ := plane_intersection he.1 he.2
  exact no_two_cycle hn hx hv hs hp

lemma FactorCase.force_terminal (H : FactorCase h e u v) {b : V} (hb : b ≠ 0)
    (hs : succ h (pole e) = ray b) (ht : ¬ HasSucc h b) : Forced h := by
  apply H.force
  · have he := Submodule.finrank_mono (joint_le_fiber (pole_ne e) (pole_a e) (pole_b e)
      e.ab h 2)
    rw [fiber_step h 0 (pole_ne e) hs,fiber_one _ hb] at he
    exact he
  · apply joint_of_fiber (pole_ne e) (pole_a e) (pole_b e) e.ab
    exact fiber_one_step h (pole_ne e) hs.le hb ht 0

end
end QSkew
end PU2
