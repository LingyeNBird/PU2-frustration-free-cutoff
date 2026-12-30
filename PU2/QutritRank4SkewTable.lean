module

public import PU2.QutritRank4SkewLift

@[expose] public section


/-!
# A uniform presentation with a binary relation

Choose a single successor of the pole and use it as the second axis.
The six entries xx, xy, yy, xz, yz, zy then recover a pair. Their image
is the hyperplane of the chosen binary relation. The remaining entries
zx and zz have linear expressions in these six, and the coefficient of
zy is zero by the chosen product edge. This yields four complete tests
in any such frame, also when the binary quadratic is a square.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
open scoped Matrix BigOperators
noncomputable section

variable {h : TwoQuditOp 3} {e : Frame} {x y b : V} {M N : Pair}
    {c p q : Quad} {l m : Lin}

/-- A simple successor along the second coordinate. -/
structure Axis (h : TwoQuditOp 3) (e : Frame) (b : V) : Prop where
  bad : Bad h e
  line : succ h (pole e) = ray b
  bx : ev e.a b = 0
  by_ne : ev e.b b ≠ 0
  bz : ev e.c b = 0

lemma Axis.ne (D : Axis h e b) : b ≠ 0 := by
  intro he
  exact D.by_ne (by rw [he,map_zero])

lemma Axis.edge (D : Axis h e b) : tensorVecQ (pole e) b ∈ opKerQ h := by
  rw [← mem_succ,D.line]
  exact Submodule.subset_span (by simp)

def tableSix (e : Frame) : Fin 6 → V × V :=
  ![(e.a,e.a),(e.a,e.b),(e.b,e.b),(e.a,e.c),(e.b,e.c),(e.c,e.b)]

lemma Axis.inj (D : Axis h e b) : Function.Injective (sample h (tableSix e)) := by
  rw [injective_iff_map_eq_zero]
  intro M hm
  have hh := center_eq e (M := M.val) (congrFun hm 0) (congrFun hm 1) (congrFun hm 2)
    (D.bad.comm _ M.property) (congrFun hm 3) (congrFun hm 4)
  have he := pole_row e hh.1 hh.2
  have hb : firstEval e.c M.val ∈ ray b := by
    rw [← D.line,mem_succ,← he]
    exact M.property
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hb
  have hz : ev e.b (firstEval e.c M.val) = 0 := congrFun hm 5
  rw [← ha,map_smul,smul_eq_mul] at hz
  have h₀ := (mul_eq_zero.mp hz).resolve_right D.by_ne
  apply Subtype.ext
  rw [he,← ha,h₀,zero_smul]
  ext t
  simp [tensorVecQ]

def eqSix (c : Quad) : Qudit 6 := ![c.a,c.b,c.c,0,0,0]

lemma eqSix_ne (hc : c.nz) : eqSix c ≠ 0 := by
  intro he
  rcases hc with ha | hb | hc
  · exact ha (congrFun he 0)
  · exact hb (congrFun he 1)
  · exact hc (congrFun he 2)

lemma sum_six (f : Fin 6 → ℂ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_five]
  rfl

lemma six_condition (e : Frame) (c : Quad) (M : Pair) :
    ev (eqSix c) (fun i => val₂ M (tableSix e i).1 (tableSix e i).2) = c.read M e.a e.b := by
  rw [ev_apply,sum_six]
  change c.a * val₂ M e.a e.a + c.b * val₂ M e.a e.b + c.c * val₂ M e.b e.b +
    0 * val₂ M e.a e.c + 0 * val₂ M e.b e.c + 0 * val₂ M e.c e.b = _
  rw [zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero]
  rfl

lemma Axis.range (D : Axis h e b) (hc : c.nz) (hr : BinaryRel h e c) :
    LinearMap.range (sample h (tableSix e)) = LinearMap.ker (ev (eqSix c)) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨M,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (six_condition e c M.val).trans (hr M.val M.property)
  · rw [LinearMap.finrank_range_of_inj D.inj,D.bad.dimK]
    have he := LinearMap.finrank_range_add_finrank_ker (ev (eqSix c))
    rw [LinearMap.range_eq_top.mpr (ev_surjective (eqSix_ne hc)),finrank_top,
      Module.finrank_self,Module.finrank_fin_fun] at he
    omega

lemma Axis.matching (D : Axis h e b) (hc : c.nz) (hr : BinaryRel h e c)
    (hN : c.read N e.a e.b = 0) :
    ∃ M ∈ opKerQ h, ∀ i, val₂ M (tableSix e i).1 (tableSix e i).2 =
      val₂ N (tableSix e i).1 (tableSix e i).2 := by
  have hm : (fun i => val₂ N (tableSix e i).1 (tableSix e i).2) ∈
      LinearMap.range (sample h (tableSix e)) := by
    rw [D.range hc hr,LinearMap.mem_ker,six_condition,hN]
  obtain ⟨M,hM⟩ := hm
  exact ⟨M,M.property,fun i => congrFun hM i⟩

lemma sample_rep {k : ℕ} {w : Fin k → V × V} (hi : Function.Injective (sample h w)) (x y : V) :
    ∃ a : Qudit k, ∀ M ∈ opKerQ h, val₂ M x y =
      ∑ i, a i * val₂ M (w i).1 (w i).2 := by
  let f := LinearEquiv.ofInjective (sample h w) hi
  let φ := (coord h x y).comp f.symm.toLinearMap
  obtain ⟨g,hg⟩ := φ.exists_extend
  refine ⟨fun i => g (Pi.single i 1),?_⟩
  intro M hM
  let u := sample h w ⟨M,hM⟩
  have hu : ∑ i, u i • (Pi.single i 1 : Qudit k) = u := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have he : g u = val₂ M x y := by
    have he' := LinearMap.congr_fun hg (f ⟨M,hM⟩)
    change g u = coord h x y (f.symm (f ⟨M,hM⟩)) at he'
    rw [LinearEquiv.symm_apply_apply] at he'
    exact he'
  calc
    _ = g u := he.symm
    _ = g (∑ i, u i • (Pi.single i 1 : Qudit k)) := congrArg g hu.symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul,smul_eq_mul,mul_comm]
        rfl

lemma Axis.rule (D : Axis h e b) (x : V) (hx : ev x b = 0) :
    ∃ l p, Rule h e x l p := by
  obtain ⟨a,ha⟩ := sample_rep D.inj e.c x
  have he (M : Pair) (hm : M ∈ opKerQ h) : val₂ M e.c x =
      a 0 * val₂ M e.a e.a + a 1 * val₂ M e.a e.b + a 2 * val₂ M e.b e.b +
      a 3 * val₂ M e.a e.c + a 4 * val₂ M e.b e.c + a 5 * val₂ M e.c e.b := by
    have ht := ha M hm
    rw [sum_six] at ht
    exact ht
  have hz := he _ D.edge
  simp [val₂_tensor,hx,pole_a,pole_b,pole_c,D.by_ne] at hz
  refine ⟨⟨a 3,a 4⟩,⟨a 0,a 1,a 2⟩,?_⟩
  intro M hm
  rw [he M hm,hz,zero_mul,add_zero,Lin.read_left,Quad.read]
  abel

/-- Pair tests for the four quadratic relations in a table. -/
def TableTest (e : Frame) (c : Quad) (l m : Lin) (p q : Quad) (M : Pair) : Prop :=
  val₂ M e.a e.b = val₂ M e.b e.a ∧ c.read M e.a e.b = 0 ∧
    val₂ M e.c e.a = val₂ M (l.val e.a e.b) e.c + p.read M e.a e.b ∧
    val₂ M e.c e.c = val₂ M (m.val e.a e.b) e.c + q.read M e.a e.b

structure Table (h : TwoQuditOp 3) (e : Frame) (c : Quad) (l m : Lin) (p q : Quad) : Prop where
  bad : Bad h e
  complete : ∀ M, M ∈ opKerQ h ↔ TableTest e c l m p q M

lemma Axis.table (D : Axis h e b) (hc : c.nz) (hr : BinaryRel h e c)
    (ha : Rule h e e.a l p) (hb : Rule h e e.c m q) : Table h e c l m p q := by
  refine ⟨D.bad,?_⟩
  intro N
  refine ⟨fun hN => ⟨D.bad.comm _ hN,hr _ hN,ha _ hN,hb _ hN⟩,?_⟩
  rintro ⟨hn,hn',h₁,h₂⟩
  obtain ⟨M,hm,hh⟩ := D.matching hc hr hn'
  have he : ∀ i, val₂ M (frontFive e i).1 (frontFive e i).2 =
      val₂ N (frontFive e i).1 (frontFive e i).2 := by
    intro i
    fin_cases i
    · exact hh 0
    · exact hh 1
    · exact hh 2
    · exact hh 3
    · exact hh 4
  have ht : M = N := by
    apply rows_eq e
    · exact row_eq e _ (he 0) (he 1) (he 3)
    · exact row_eq e _ (((D.bad.comm _ hm).symm.trans (he 1)).trans hn) (he 2) (he 4)
    · exact row_eq e _ (ha.match_coordinate hm he h₁) (hh 5) (hb.match_coordinate hm he h₂)
  exact ht ▸ hm

theorem Axis.present (D : Axis h e b) (hc : c.nz) (hr : BinaryRel h e c) :
    ∃ l m p q, Table h e c l m p q := by
  obtain ⟨l,p,ha⟩ := D.rule e.a D.bx
  obtain ⟨m,q,hb⟩ := D.rule e.c D.bz
  exact ⟨l,m,p,q,D.table hc hr ha hb⟩

namespace Table

variable (D : Table h e c l m p q)
include D

lemma binary : BinaryRel h e c := fun M hm => ((D.complete M).mp hm).2.1

lemma zx : Rule h e e.a l p := fun M hm => ((D.complete M).mp hm).2.2.1

lemma zz : Rule h e e.c m q := fun M hm => ((D.complete M).mp hm).2.2.2

lemma excludes (s t w : ℂ) (hn : s ≠ 0 ∨ t ≠ 0)
    (hc : c.atPair s t = 0) (hp : w*s = l.atPair s t*w + p.atPair s t)
    (hq : w*w = m.atPair s t*w + q.atPair s t) : False := by
  obtain ⟨v,hx,hy,hz⟩ := frame_point e s t w
  apply no_loop D.bad.finite (point_ne hx hy hn)
  rw [D.complete]
  simp only [TableTest,val₂_tensor,Quad.read_tensor,Lin.eval,hx,hy,hz]
  exact ⟨mul_comm _ _,hc,hp,hq⟩

lemma mixed_nonzero : l.b ≠ 0 ∨ m.b ≠ 0 := by
  by_contra! hn
  let v := e.dual 1
  have hx : ev e.a v = 0 := by rw [ev_comm]; simp [v,Frame.dual_a]
  have hy : ev e.b v = 1 := by rw [ev_comm]; simp [v,Frame.dual_b]
  have hz : ev e.c v = 0 := by rw [ev_comm]; simp [v,Frame.dual_c]
  have hv : v ≠ 0 := point_ne hx hy (Or.inr one_ne_zero)
  apply no_two_cycle D.bad.finite (pole_ne e) hv
  · rw [D.complete]
    simp [TableTest,Quad.read,val₂_tensor,pole_a,pole_b,pole_c,hx,hy,hz,Lin.eval,Lin.atPair]
  · rw [D.complete]
    simp [TableTest,Quad.read,val₂_tensor,pole_a,pole_b,pole_c,hx,hy,hz,Lin.eval,Lin.atPair,
      hn.1,hn.2]

lemma replace_binary {p' q' c' : Quad}
    (hc : ∀ M : Pair, val₂ M e.a e.b = val₂ M e.b e.a →
      (c.read M e.a e.b = 0 ↔ c'.read M e.a e.b = 0))
    (hp : ∀ M : Pair, c.read M e.a e.b = 0 → p.read M e.a e.b = p'.read M e.a e.b)
    (hq : ∀ M : Pair, c.read M e.a e.b = 0 → q.read M e.a e.b = q'.read M e.a e.b) :
    Table h e c' l m p' q' := by
  refine ⟨D.bad,?_⟩
  intro M
  rw [D.complete]
  constructor
  · rintro ⟨hh,hc₀,h₁,h₂⟩
    rw [hp M hc₀] at h₁
    rw [hq M hc₀] at h₂
    exact ⟨hh,(hc M hh).mp hc₀,h₁,h₂⟩
  · rintro ⟨hh,hc₀,h₁,h₂⟩
    have ht := (hc M hh).mpr hc₀
    rw [← hp M ht] at h₁
    rw [← hq M ht] at h₂
    exact ⟨hh,ht,h₁,h₂⟩

end Table
end
end QSkew
end PU2
