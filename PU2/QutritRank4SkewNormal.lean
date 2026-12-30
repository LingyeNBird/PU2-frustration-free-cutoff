module

public import PU2.QutritRank4SkewAxes

@[expose] public section


/-!
# The remaining skew normal forms

In the regular case the third letter is changed by a multiple of the
first. The second letter can be chosen to be the left coefficient of
the mixed relation if that coefficient is independent of the first.
Testing a predecessor and one mixed pair then gives normalized
coefficients. The binary factors determine the singular alternatives.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
open scoped Matrix BigOperators
noncomputable section

variable {h : TwoQuditOp 3} {e f : Frame} {u v b x y z : V} {c p q : Quad} {l m : Lin}

/-- A frame with a monic quadratic, and the two possibilities for
the left coefficient in zx. -/
def RegularCase : Prop :=
  ∃ (h : TwoQuditOp 3) (e : Frame) (a d j k m n p q : ℂ) (l : Lin),
    Forced h ∧ Table h e (monic a d) l ⟨j,k⟩ (flat m n) (flat p q) ∧
      ((l.b = 0 ∧ k ≠ 0) ∨ (l = Lin.Y ∧ j = 0))

def SplitCase : Prop :=
  ∃ (h : TwoQuditOp 3) (e : Frame) (l m : Lin) (p q : Quad),
    Table h e xy l m p q ∧ l.a = 0 ∧ l.b ≠ 0

def SingularCase : Prop :=
  ∃ (h : TwoQuditOp 3) (e : Frame) (c : Quad) (l m : Lin) (p q : Quad),
    Forced h ∧ Table h e c l m p q ∧ (c = xy ∨ c = sqX) ∧
      l.b = 0 ∧ m.b ≠ 0 ∧ p.c ≠ 0

lemma regular_case {a d : ℂ} (D : Table h e (monic a d) l m p q)
    (H : Axis h e b) (hl : l.b = 0 ∨ (l = Lin.Y ∧ m.a = 0)) : RegularCase := by
  refine ⟨h,e,a,d,m.a,m.b,_,_,_,_,l,D.force_monic H,D.flattened,?_⟩
  exact hl.imp_left (fun he => ⟨he,D.mixed_nonzero.resolve_left (not_not.mpr he)⟩)

lemma singular_case (D : Table h e c l m p q) (H : Axis h e b)
    (hc : c = xy ∨ c = sqX) (hl : l.b = 0) : SingularCase := by
  have hn : c.nz := by
    rcases hc with rfl | rfl
    · exact Or.inr (Or.inl one_ne_zero)
    · exact Or.inl one_ne_zero
  have hz : c.c = 0 := by rcases hc with rfl | rfl <;> rfl
  exact ⟨h,e,c,l,m,p,q,D.force_singular H hn hz hl,D,hc,hl,
    D.mixed_nonzero.resolve_left (not_not.mpr hl),D.singular_nonzero hz hl⟩

lemma Axis.mixed_pair (D : Axis h e b) (hc : c.nz) (hr : BinaryRel h e c)
    (s t : ℂ) : ∃ M ∈ opKerQ h,
      val₂ M e.a e.a = 0 ∧ val₂ M e.a e.b = 0 ∧ val₂ M e.b e.b = 0 ∧
      val₂ M e.a e.c = s ∧ val₂ M e.b e.c = t := by
  let w : Qudit 6 := ![0,0,0,s,t,0]
  have hw : w ∈ LinearMap.range (sample h (tableSix e)) := by
    rw [D.range hc hr,LinearMap.mem_ker,ev_apply,sum_six]
    simp [eqSix,w]
  obtain ⟨M,hM⟩ := hw
  exact ⟨M,M.property,congrFun hM 0,congrFun hM 1,congrFun hM 2,congrFun hM 3,congrFun hM 4⟩

lemma pole_shift (e : Frame) (t : ℂ) (v : V) :
    ev (e.c - t • e.a) v = ev e.c v - t * ev e.a v := by
  rw [ev_comm,map_sub,map_smul,ev_comm v e.c,ev_comm v e.a]
  rfl

lemma Axis.reframe (D : Axis h e b) (hl : l.b ≠ 0) (t : ℂ) :
    ∃ f : Frame, f.a = e.a ∧ f.b = l.val e.a e.b ∧ f.c = e.c - t • e.a ∧
      pole f = pole e ∧ Axis h f b := by
  have hy : ev (l.val e.a e.b) b ≠ 0 := by simp [Lin.eval,Lin.atPair,D.bx,D.by_ne,hl]
  have hy' : ev (l.val e.a e.b) (pole e) = 0 := by simp [Lin.eval,Lin.atPair,pole_a,pole_b]
  have hz : ev (e.c - t • e.a) (pole e) = 1 := by rw [pole_shift,pole_a,pole_c,mul_zero,sub_zero]
  have hi : LinearIndependent ℂ ![e.a,l.val e.a e.b,e.c - t • e.a] := by
    apply third_outside (S := LinearMap.ker (ev (pole e))) (independent_if_sep e.na D.bx hy)
    · rw [LinearMap.mem_ker,ev_comm,pole_a]
    · rw [LinearMap.mem_ker,ev_comm,hy']
    · rw [LinearMap.mem_ker,ev_comm,hz]
      exact one_ne_zero
  let f : Frame := ⟨e.a,l.val e.a e.b,e.c - t • e.a,hi⟩
  have he : pole f = pole e := same_pole e f (pole_a e) hy' hz
  have hf : Bad h f := D.bad.change ((plane_iff _ _).mpr (pole_a e)) ((plane_iff _ _).mpr hy')
  refine ⟨f,rfl,rfl,rfl,he,hf,by rw [he,D.line],D.bx,hy,?_⟩
  change ev (e.c-t • e.a) b = 0
  rw [pole_shift,D.bz,D.bx,mul_zero,sub_self]

lemma mixed_coeff {l' : Lin} {p' : Quad} {t : ℂ} (D : Table h e c l m p q)
    (hf : Rule h f f.a l' p') (hx : f.a = e.a)
    (hy : f.b = l.val e.a e.b) (hz : f.c = e.c - t • e.a)
    {M : Pair} (hm : M ∈ opKerQ h) (h₀ : val₂ M e.a e.a = 0)
    (h₁ : val₂ M e.a e.b = 0) (h₂ : val₂ M e.b e.b = 0) :
    val₂ M (l.val e.a e.b) e.c =
      l'.a * val₂ M e.a e.c + l'.b * val₂ M (l.val e.a e.b) e.c := by
  have hh := hf _ hm
  have h₃ := (D.bad.comm _ hm).symm.trans h₁
  have he : val₂ M e.c e.a = val₂ M (l.val e.a e.b) e.c := by
    simpa [Quad.read,h₀,h₁,h₂] using D.zx M hm
  rw [hx,hy,hz,Lin.read_left] at hh
  simp only [Quad.read,val₂_sub_left,val₂_sub_right,val₂_smul_left,val₂_smul_right,
    Lin.read_left,Lin.read_right,h₀,h₁,h₂,h₃,mul_zero,add_zero,sub_zero,he] at hh
  simpa only [Lin.read_left] using hh

lemma normalized_left {l' : Lin} {p' : Quad} {t : ℂ}
    (D : Table h e c l m p q) (H : Axis h e b) (hc : c.nz) (hl : l.b ≠ 0)
    (hf : Rule h f f.a l' p') (hx : f.a = e.a)
    (hy : f.b = l.val e.a e.b) (hz : f.c = e.c - t • e.a) : l' = Lin.Y := by
  have he (s t' : ℂ) : l.a*s + l.b*t' = l'.a*s + l'.b*(l.a*s+l.b*t') := by
    obtain ⟨M,hm,h₀,h₁,h₂,h₃,h₄⟩ := H.mixed_pair hc D.binary s t'
    have hh := mixed_coeff D hf hx hy hz hm h₀ h₁ h₂
    rwa [Lin.read_left,h₃,h₄] at hh
  have hb : l'.b = 1 := by
    apply mul_right_cancel₀ hl
    simpa using (he 0 1).symm
  have ha : l'.a = 0 := by
    have h₁ := he 1 0
    rw [hb] at h₁
    linear_combination -h₁
  cases l'
  exact Lin.mk.injEq .. |>.mpr ⟨ha,hb⟩

lemma normalize_regular {a d : ℂ}
    (D : Table h e (monic a d) l m p q) (H : Axis h e b) (C : FactorCase h e u v)
    (hu : ev u b ≠ 0) (hv : ev v b ≠ 0) : RegularCase := by
  by_cases hl : l.b = 0
  · exact regular_case D H (Or.inl hl)
  obtain ⟨w,hw,hx,hy,hz⟩ := D.predecessor hl
  let t := ev e.c w / l.b
  obtain ⟨f,h₀,h₁,h₂,he,H'⟩ := H.reframe hl t
  have h₃ : ev f.a w = l.b := h₀ ▸ hx
  have h₄ : ev f.b w = 0 := by rw [h₁,Lin.eval,hx,hy]; unfold Lin.atPair; ring
  have h₅ : ev f.c w = 0 := by rw [h₂,pole_shift,hx,show t*l.b = ev e.c w from
    div_mul_cancel₀ _ hl,sub_self]
  have hm : w ∈ pred h (pole f) := by rw [he,hw]; exact Submodule.subset_span (by simp)
  obtain ⟨a',d',hr⟩ := (C.change he).binary hu hv H'
  obtain ⟨l',m',p',q',D'⟩ := H'.present (Or.inr (Or.inr one_ne_zero)) hr
  have ht := ((D'.pred_test w).mp hm).2
  rw [h₃,h₄,h₅] at ht
  have hm' : m'.a = 0 := by simpa [Lin.atPair,hl] using ht.symm
  have hl' := normalized_left D H (Or.inr (Or.inr one_ne_zero)) hl D'.zx h₀ h₁ h₂
  exact regular_case D' H' (Or.inr ⟨hl',hm'⟩)

lemma Single.regular (S : Single h e u v b) (hu : ev u b ≠ 0) (hv : ev v b ≠ 0) :
    RegularCase := by
  obtain ⟨f,_,D,H⟩ := S.one_axis
  obtain ⟨a,d,hr⟩ := H.binary hu hv D
  obtain ⟨l,m,p,q,T⟩ := D.present (Or.inr (Or.inr one_ne_zero)) hr
  exact normalize_regular T D H hu hv

lemma Single.singular (S : Single h e u v b) (hu : ev u b = 0) :
    RegularCase ∨ SplitCase ∨ SingularCase := by
  obtain ⟨f,D,_,_,hc⟩ := S.singular_axis hu
  rcases hc with ⟨_,hr⟩ | ⟨_,hr⟩
  · obtain ⟨l,m,p,q,T⟩ := D.present (Or.inr (Or.inl one_ne_zero)) hr
    by_cases hb : l.b = 0
    · exact Or.inr (Or.inr (singular_case T D (Or.inl rfl) hb))
    by_cases ha : l.a = 0
    · exact Or.inr (Or.inl ⟨h,f,l,m,p,q,T,ha,hb⟩)
    obtain ⟨w,S',hx,hy⟩ := T.reverse_regular_cross ha hb
    exact Or.inl (S'.regular hx hy)
  · obtain ⟨l,m,p,q,T⟩ := D.present (Or.inl one_ne_zero) hr
    by_cases hb : l.b = 0
    · exact Or.inr (Or.inr (singular_case T D (Or.inr rfl) hb))
    obtain ⟨w,S',hx⟩ := T.reverse_regular_square hb
    exact Or.inl (S'.regular hx hx)

lemma Single.cases (S : Single h e u v b) : RegularCase ∨ SplitCase ∨ SingularCase := by
  by_cases hu : ev u b = 0
  · exact S.singular hu
  by_cases hv : ev v b = 0
  · exact S.exchange.singular hv
  exact Or.inl (S.regular hu hv)

/-- Exhaustive classification, with reversal and recentering already
incorporated. Every alternative still includes finite six-site survival. -/
theorem Bad.normal (B : Bad h e) : RegularCase ∨ SplitCase ∨ SingularCase := by
  obtain ⟨f,H,p,hn,hp⟩ := B.binary_case
  obtain ⟨u,v,F⟩ := H.factors hn hp
  rcases F.orient with ⟨_,S⟩ | ⟨_,S⟩ <;> exact S.cases


/-- The axis of the table can be recovered directly from the position
of the two mixed leading terms. -/
lemma Table.axis (D : Table h e c l m p q) : Axis h e (e.dual 1) := by
  let d := e.dual 1
  have hx : ev e.a d = 0 := by rw [ev_comm]; simp [d,Frame.dual_a]
  have hy : ev e.b d = 1 := by rw [ev_comm]; simp [d,Frame.dual_b]
  have hz : ev e.c d = 0 := by rw [ev_comm]; simp [d,Frame.dual_c]
  have h₀ : d ≠ 0 := point_ne hx hy (Or.inr one_ne_zero)
  refine ⟨D.bad,le_antisymm ?_ ?_,hx,hy.trans_ne one_ne_zero,hz⟩
  · intro v hv
    have ht := (D.complete _).mp ((mem_succ _ _ _).mp hv)
    have h₁ := ht.2.2.1
    have h₂ := ht.2.2.2
    simp only [Quad.read,val₂_tensor,pole_a,pole_b,pole_c,Lin.eval,Lin.atPair,mul_zero,
      zero_mul,one_mul,zero_add] at h₁ h₂
    exact two_cuts_line h₀ hx hz e.ac h₁ h₂
  · apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    change d ∈ succ h (pole e)
    rw [mem_succ,D.complete]
    simp [TableTest,Quad.read,val₂_tensor,pole_a,pole_b,pole_c,hx,hz,Lin.eval,Lin.atPair]

lemma Table.joint_zero (D : Table h e c l m p q)
    (hs : c.c ≠ 0 ∨ (l.b = 0 ∧ p.c ≠ 0)) : joint h 3 e.a e.b = ⊥ := by
  have ht : ¬ HasSucc h (e.dual 1) :=
    hs.elim (fun hc => D.axis.terminal D.binary hc)
      (fun hl => D.axis.terminal_mixed D.zx hl.1 hl.2)
  apply joint_of_fiber (pole_ne e) (pole_a e) (pole_b e) e.ab
  exact fiber_one_step h (pole_ne e) D.axis.line.le D.axis.ne ht 0

/-- A normal list at degree n needs only the first two letters to
cover the next degree, when there is no common cubic kernel. -/
lemma cover_two {n k j : ℕ} {v : Fin k → WAlg h} {w : Fin j → WAlg h}
    (hv : Covers h n v) (hn : 2 ≤ n) (hj : joint h 3 e.a e.b = ⊥)
    (hr : ∀ f : WAlg h →ₗ[ℂ] ℂ, (∀ i, f (w i) = 0) →
      ∀ i, f (gen h e.a * v i) = 0 ∧ f (gen h e.b * v i) = 0) :
    Covers h (n+1) w := by
  intro ψ m he
  have hh : ψ (m+(n+1)) ∈ joint h (m+(n+1)) e.a e.b := by
    constructor
    · apply LinearMap.mem_ker.mpr
      change (gen h e.a).unop ψ (m+n) = 0
      apply hv _ m
      intro i
      apply Subtype.ext
      funext t
      exact (hr (coeffAt ψ m t) (fun j => congrFun (congrArg Subtype.val (he j)) t) i).1
    · apply LinearMap.mem_ker.mpr
      change (gen h e.b).unop ψ (m+n) = 0
      apply hv _ m
      intro i
      apply Subtype.ext
      funext t
      exact (hr (coeffAt ψ m t) (fun j => congrFun (congrArg Subtype.val (he j)) t) i).2
  rwa [joint_later (by decide) (by omega : 3 ≤ m+(n+1)) hj,Submodule.mem_bot] at hh

def sixPairs {E : Type*} [Mul E] (x y z : E) : Fin 6 → E :=
  ![x*x,x*y,y*y,x*z,y*z,z*y]

lemma Table.cover_pairs (D : Table h e c l m p q) :
    Covers h 2 (sixPairs (gen h e.a) (gen h e.b) (gen h e.c)) := by
  apply (Covers.one h e).left_three e
  intro f hf i
  have h₀ : f (gen h e.a * gen h e.a) = 0 := hf 0
  have h₁ : f (gen h e.a * gen h e.b) = 0 := hf 1
  have h₂ : f (gen h e.b * gen h e.b) = 0 := hf 2
  have h₃ : f (gen h e.a * gen h e.c) = 0 := hf 3
  have h₄ : f (gen h e.b * gen h e.c) = 0 := hf 4
  have h₅ : f (gen h e.c * gen h e.b) = 0 := hf 5
  have hzx : f (gen h e.c * gen h e.a) = 0 := by
    rw [D.model.zx]
    simp only [Lin.val,Quad.val,add_mul,smul_mul_assoc,map_add,map_smul,h₀,h₁,h₂,h₃,h₄,smul_zero,add_zero]
  have hzz : f (gen h e.c * gen h e.c) = 0 := by
    rw [D.model.zz]
    simp only [Lin.val,Quad.val,add_mul,smul_mul_assoc,map_add,map_smul,h₀,h₁,h₂,h₃,h₄,smul_zero,add_zero]
  have hyx : f (gen h e.b * gen h e.a) = 0 := by rw [← D.model.comm,h₁]
  fin_cases i
  · exact ⟨h₀,hyx,hzx⟩
  · exact ⟨h₁,h₂,h₅⟩
  · exact ⟨h₃,h₄,hzz⟩

end
end QSkew
end PU2
