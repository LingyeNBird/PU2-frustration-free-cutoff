module

public import PU2.QutritRank4Representations

@[expose] public section


/-!
# Adapting the binary coordinates to a simple successor

One of the two orientations has a one-dimensional successor space at
the pole. In this orientation align the first letter with the equation
annihilating the successor. If neither factor is this letter, the
quadratic is monic in the second letter and the successor is terminal.
If one factor is this letter, choose the other as second coordinate
unless it is proportional to the first.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
noncomputable section

variable {h : TwoQuditOp 3} {e f : Frame} {u v b x y : V} {c p q : Quad} {l m : Lin}

structure Single (h : TwoQuditOp 3) (e : Frame) (u v b : V) : Prop where
  base : FactorCase h e u v
  nz : b ≠ 0
  line : succ h (pole e) = ray b

lemma FactorCase.pick (H : FactorCase h e u v)
    (hr : Module.finrank ℂ (succ h (pole e)) ≤ 1) : ∃ b, Single h e u v b := by
  obtain ⟨b,hb,he⟩ := H.bad.pole_succ
  exact ⟨b,H,hb,eq_line_of_rank_le_one hr hb ((mem_succ _ _ _).mpr he)⟩

lemma FactorCase.orient (H : FactorCase h e u v) :
    (∃ b, Single h e u v b) ∨ (∃ b, Single (revOp h) e u v b) := by
  rcases small_side H.bad.finite (pole_ne e) with hs | hp
  · exact Or.inl (H.pick hs)
  · exact Or.inr (H.reverse.pick (by rwa [succ_rev]))

namespace Single

variable (S : Single h e u v b)
include S

lemma exchange : Single h e v u b := ⟨S.base.exchange,S.nz,S.line⟩

lemma forward : tensorVecQ (pole e) b ∈ opKerQ h := by
  rw [← mem_succ,S.line]
  exact Submodule.subset_span (by simp)

lemma li : LinearIndependent ℂ ![pole e,b] := S.base.bad.pole_li S.nz S.forward

lemma on_axis {f : Frame} (he : pole f = pole e)
    (ha : ev f.a b = 0) (hb : ev f.b b ≠ 0) (hc : ev f.c b = 0) :
    Axis h f b ∧ FactorCase h f u v := by
  have H := S.base.change he
  exact ⟨⟨H.bad,he.symm ▸ S.line,ha,hb,hc⟩,H⟩

lemma axes (hx : x ≠ 0) (ha : ev x (pole e) = 0) (hb : ev x b = 0)
    (hy : ev y (pole e) = 0) (hne : ev y b ≠ 0) :
    ∃ f : Frame, f.a = x ∧ f.b = y ∧ pole f = pole e ∧ Axis h f b ∧ FactorCase h f u v := by
  obtain ⟨z,hz,hz'⟩ := dual_left S.li
  have hli : LinearIndependent ℂ ![x,y,z] := by
    apply third_outside (S := LinearMap.ker (ev (pole e))) (independent_if_sep hx hb hne)
    · rw [LinearMap.mem_ker,ev_comm,ha]
    · rw [LinearMap.mem_ker,ev_comm,hy]
    · rw [LinearMap.mem_ker,ev_comm,hz]
      exact one_ne_zero
  let f : Frame := ⟨x,y,z,hli⟩
  have he : pole f = pole e := same_pole e f ha hy hz
  exact ⟨f,rfl,rfl,he,S.on_axis he hb hne hz'⟩

lemma one_axis : ∃ f : Frame, pole f = pole e ∧ Axis h f b ∧ FactorCase h f u v := by
  obtain ⟨y,hy,hy'⟩ := sep_eval (pairLI_flip S.li)
  obtain ⟨f,_,_,he,hf⟩ := S.axes (normal_ne S.li) (normal_left _ _) (normal_right _ _) hy' hy
  exact ⟨f,he,hf⟩

lemma singular_axis (hu : ev u b = 0) :
    ∃ f : Frame, Axis h f b ∧ FactorCase h f u v ∧ f.a = u ∧
      ((f.b = v ∧ BinaryRel h f xy) ∨ (ev v b = 0 ∧ BinaryRel h f sqX)) := by
  by_cases hv : ev v b = 0
  · obtain ⟨y,hy,hy'⟩ := sep_eval (pairLI_flip S.li)
    obtain ⟨f,hx,_,he,hf,H⟩ := S.axes S.base.nu S.base.left hu hy' hy
    refine ⟨f,hf,H,hx,Or.inr ⟨hv,?_⟩⟩
    have hw := two_cuts_line S.base.nu (ev_comm _ _ |>.trans S.base.left)
      (ev_comm _ _ |>.trans hu) S.li (ev_comm _ _ |>.trans S.base.right)
      (ev_comm _ _ |>.trans hv)
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
    have hne : a ≠ 0 := by
      intro hz
      exact S.base.nv (by rw [← ha,hz,zero_smul])
    intro M hm
    have hh : val₂ M u v = 0 := S.base.uv.first _ hm
    rw [← ha,val₂_smul_right] at hh
    simpa [Quad.read,sqX,hx] using (mul_eq_zero.mp hh).resolve_left hne
  obtain ⟨f,hx,hy,_,hf,H⟩ := S.axes S.base.nu S.base.left hu S.base.right hv
  refine ⟨f,hf,H,hx,Or.inl ⟨hy,?_⟩⟩
  intro M hm
  have hh : val₂ M u v = 0 := S.base.uv.first _ hm
  simpa [Quad.read,xy,hx,hy] using hh

end Single

lemma axis_kills (D : Axis h e b) {u : V} (hu : ev e.a u = 0) (hv : ev e.b u = 0)
    (he : tensorVecQ b u ∈ opKerQ h) : u = 0 := by
  have hm := two_cuts_line (pole_ne e) (pole_a e) (pole_b e) e.ab hu hv
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hm
  by_cases ht : t = 0
  · rw [ht,zero_smul]
  rw [tensor_scale_right] at he
  exact (no_two_cycle D.bad.finite (pole_ne e) D.ne D.edge
    (((opKerQ h).smul_mem_iff ht).mp he)).elim

lemma Axis.first_zero (D : Axis h e b) (he : tensorVecQ b x ∈ opKerQ h) :
    ev e.a x = 0 := by
  have hh := D.bad.comm _ he
  rw [val₂_tensor,val₂_tensor,D.bx,zero_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left D.by_ne

lemma Axis.terminal (D : Axis h e b) (hr : BinaryRel h e c) (hc : c.c ≠ 0) :
    ¬ HasSucc h b := by
  rintro ⟨x,hx,he⟩
  have hh := hr _ he
  simp [Quad.read,val₂_tensor,D.bx,D.by_ne,hc] at hh
  exact hx (axis_kills D (D.first_zero he) hh he)

lemma Axis.terminal_mixed (D : Axis h e b) (hr : Rule h e e.a l p)
    (hl : l.b = 0) (hp : p.c ≠ 0) : ¬ HasSucc h b := by
  rintro ⟨x,hx,he⟩
  have hh := hr _ he
  have h₀ := D.first_zero he
  simp [Quad.read,val₂_tensor,D.bx,D.by_ne,D.bz,h₀,hp,Lin.eval,Lin.atPair,hl] at hh
  exact hx (axis_kills D h₀ (by simpa using hh) he)

lemma Axis.forced (D : Axis h e b) (hr : BinaryRel h e c) (hc : c.nz)
    (ht : ¬ HasSucc h b) : Forced h := by
  obtain ⟨u,v,H⟩ := D.bad.factors hc hr
  exact H.force_terminal D.ne D.line ht

lemma Table.singular_nonzero (D : Table h e c l m p q)
    (hc : c.c = 0) (hl : l.b = 0) : p.c ≠ 0 := by
  intro hp
  obtain ⟨w,hw⟩ := scalar_square m.b q.c
  apply D.excludes 0 1 w (Or.inr one_ne_zero)
  · simp [Quad.atPair,hc]
  · simp [Lin.atPair,hl,Quad.atPair,hp]
  · simpa [Lin.atPair,Quad.atPair] using hw

lemma Quad.monic_iff (hc : c.c ≠ 0) (M : Pair) (x y : V) :
    c.read M x y = 0 ↔ (monic (-c.b/c.c) (-c.a/c.c)).read M x y = 0 := by
  simp only [Quad.read,monic]
  constructor
  · intro he
    field_simp
    linear_combination he
  · intro he
    field_simp at he
    linear_combination he

lemma FactorCase.binary (H : FactorCase h e u v) (hu : ev u b ≠ 0) (hv : ev v b ≠ 0)
    (D : Axis h e b) :
    ∃ a d : ℂ, BinaryRel h e (monic a d) := by
  obtain ⟨l,_,hu'⟩ := direction H.left H.nu
  obtain ⟨m,_,hv'⟩ := direction H.right H.nv
  have hl : l.b ≠ 0 := by
    intro he
    exact hu (by rw [hu',Lin.eval]; simp [Lin.atPair,D.bx,he])
  have hm : m.b ≠ 0 := by
    intro he
    exact hv (by rw [hv',Lin.eval]; simp [Lin.atPair,D.bx,he])
  have hc : (l.times m).c ≠ 0 := mul_ne_zero hl hm
  refine ⟨-(l.times m).b/(l.times m).c,-(l.times m).a/(l.times m).c,?_⟩
  intro M hM
  apply (Quad.monic_iff hc M e.a e.b).mp
  have he : val₂ M u v = 0 := H.uv.first _ hM
  rw [hu',hv',Lin.read_left,Lin.read_right,Lin.read_right,← H.bad.comm _ hM] at he
  simp only [Quad.read,Lin.times]
  linear_combination he

lemma monic_read (a d : ℂ) (M : Pair) (x y : V) :
    (monic a d).read M x y = 0 ↔ val₂ M y y = a*val₂ M x y + d*val₂ M x x := by
  simp only [monic,Quad.read]
  constructor <;> intro he <;> linear_combination he

def flatten (a d : ℂ) (p : Quad) : Quad := flat (p.a+p.c*d) (p.b+p.c*a)

lemma flatten_read (a d : ℂ) (p : Quad) (M : Pair) (x y : V)
    (hc : (monic a d).read M x y = 0) :
    p.read M x y = (flatten a d p).read M x y := by
  rw [monic_read] at hc
  simp only [Quad.read,flatten,flat,hc]
  ring

lemma Table.flattened {a d : ℂ} (D : Table h e (monic a d) l m p q) :
    Table h e (monic a d) l m (flatten a d p) (flatten a d q) :=
  D.replace_binary (fun _ _ => Iff.rfl) (fun M => flatten_read a d p M _ _)
    (fun M => flatten_read a d q M _ _)

lemma Table.force_monic {a d : ℂ} (D : Table h e (monic a d) l m p q)
    (H : Axis h e b) : Forced h :=
  H.forced D.binary (Or.inr (Or.inr one_ne_zero)) (H.terminal D.binary one_ne_zero)

lemma Table.force_singular (D : Table h e c l m p q) (H : Axis h e b)
    (hc : c.nz) (hc' : c.c = 0) (hl : l.b = 0) : Forced h :=
  H.forced D.binary hc (H.terminal_mixed D.zx hl (D.singular_nonzero hc' hl))


/-- The preceding direction is explicit if the coefficient of yz in
the mixed equation is nonzero. -/
lemma Table.pred_test (D : Table h e c l m p q) (w : V) :
    w ∈ pred h (pole e) ↔
      l.atPair (ev e.a w) (ev e.b w) = 0 ∧ ev e.c w = m.atPair (ev e.a w) (ev e.b w) := by
  rw [mem_pred,D.complete]
  simp [TableTest,val₂_tensor,Quad.read,Lin.eval,pole_a,pole_b,pole_c,eq_comm]

lemma Table.predecessor (D : Table h e c l m p q) (hl : l.b ≠ 0) :
    ∃ d : V, pred h (pole e) = ray d ∧ ev e.a d = l.b ∧ ev e.b d = -l.a ∧
      ev e.c d = m.atPair l.b (-l.a) := by
  obtain ⟨d,hx,hy,hz⟩ := frame_point e l.b (-l.a) (m.atPair l.b (-l.a))
  refine ⟨d,le_antisymm ?_ ?_,hx,hy,hz⟩
  · intro w hw
    obtain ⟨ha,hb⟩ := (D.pred_test w).mp hw
    unfold Lin.atPair at ha
    let t := ev e.a w / l.b
    have h₁ : t*l.b = ev e.a w := div_mul_cancel₀ _ hl
    have h₂ : t*(-l.a) = ev e.b w := by
      unfold t
      field_simp
      linear_combination -ha
    apply Submodule.mem_span_singleton.mpr
    refine ⟨t,frame_eq e ?_ ?_ ?_⟩
    · rw [map_smul,smul_eq_mul,hx,h₁]
    · rw [map_smul,smul_eq_mul,hy,h₂]
    · rw [map_smul,smul_eq_mul,hz,← Lin.scale,h₁,h₂,hb]
  · apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    apply (D.pred_test d).mpr
    rw [hx,hy,hz]
    exact ⟨by unfold Lin.atPair; ring,rfl⟩

lemma Table.reverse_single (D : Table h e c l m p q) (hl : l.b ≠ 0)
    (H : FactorCase h e u v) :
    ∃ d : V, Single (revOp h) e u v d ∧ ev e.a d = l.b ∧ ev e.b d = -l.a := by
  obtain ⟨d,hr,hx,hy,_⟩ := D.predecessor hl
  have hn : d ≠ 0 := point_ne hx hy (Or.inl hl)
  exact ⟨d,⟨H.reverse,hn,by rw [succ_rev,hr]⟩,hx,hy⟩

lemma Table.reverse_regular_square (D : Table h e sqX l m p q) (hl : l.b ≠ 0) :
    ∃ d : V, Single (revOp h) e e.a e.a d ∧ ev e.a d ≠ 0 := by
  have hs : Vanishes h e.a e.a := by
    intro M hM
    rw [ev_swap_pair]
    have he := D.binary M hM
    simpa [sqX,Quad.read,val₂] using he
  obtain ⟨d,S,hx,_⟩ := D.reverse_single hl
    ⟨D.bad,e.na,e.na,pole_a e,pole_a e,hs,hs⟩
  exact ⟨d,S,hx.trans_ne hl⟩

lemma Table.reverse_regular_cross (D : Table h e xy l m p q) (ha : l.a ≠ 0) (hb : l.b ≠ 0) :
    ∃ d : V, Single (revOp h) e e.a e.b d ∧ ev e.a d ≠ 0 ∧ ev e.b d ≠ 0 := by
  have h₁ (M : Pair) (hM : M ∈ opKerQ h) : val₂ M e.a e.b = 0 := by
    simpa [xy,Quad.read] using D.binary M hM
  have hs : Vanishes h e.a e.b := by
    intro M hM
    rw [ev_swap_pair]
    exact h₁ M hM
  have ht : Vanishes h e.b e.a := by
    intro M hM
    rw [ev_swap_pair]
    exact (D.bad.comm M hM).symm.trans (h₁ _ hM)
  obtain ⟨d,S,hx,hy⟩ := D.reverse_single hb
    ⟨D.bad,e.na,e.nb,pole_a e,pole_b e,hs,ht⟩
  exact ⟨d,S,hx.trans_ne hb,hy.trans_ne (neg_ne_zero.mpr ha)⟩

end
end QSkew
end PU2
