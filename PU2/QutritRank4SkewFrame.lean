module

public import PU2.QutritRank4BinaryRoot

@[expose] public section


/-!
# Alternating tensors and pair coordinates

A nonzero skew relation is the wedge of two independent letters in
dimension three. Complete this pair to a frame. The vector dual to its
third letter is the possible common first direction for tensors
annihilated by the commuting plane. We give the coordinate tests for a
linear presentation of a kernel, including the converse membership test.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
open scoped Matrix BigOperators
noncomputable section

variable {h : TwoQuditOp 3} {e : Frame} {x y z : V} {N M : Pair} {k : ℕ}

def Alternating (r : Pair) : Prop := ∀ i j, r (i,j) = -r (j,i)

lemma Alternating.diag {r : Pair} (hr : Alternating r) (i : Fin 3) : r (i,i) = 0 := by
  linear_combination (1/2 : ℂ) * hr i i

lemma Alternating.plucker {r : Pair} (hr : Alternating r)
    (i j k l : Fin 3) :
    r (k,j)*r (i,l) - r (i,k)*r (l,j) = r (i,j)*r (k,l) := by
  by_cases hij : i = j
  · subst j
    rw [hr.diag,hr k i,hr l i]
    ring
  by_cases hik : i = k
  · subst k
    rw [hr.diag]
    ring
  by_cases hil : i = l
  · subst l
    rw [hr.diag,hr k i]
    ring
  by_cases hjk : j = k
  · subst k
    rw [hr.diag,hr l j]
    ring
  by_cases hjl : j = l
  · subst l
    rw [hr.diag]
    ring
  have hkl : k = l := by omega
  subst l
  rw [hr.diag]
  ring

theorem wedge {r : Pair} (hr : Alternating r) (hne : r ≠ 0) :
    ∃ x y : V, LinearIndependent ℂ ![x,y] ∧ r = tensorVecQ x y - tensorVecQ y x := by
  obtain ⟨⟨i,j⟩,hi⟩ : ∃ p, r p ≠ 0 := by
    by_contra! h₀
    exact hne (funext h₀)
  let x : V := fun k => r (k,j)
  let y : V := fun k => r (i,k) / r (i,j)
  refine ⟨x,y,?_,?_⟩
  · apply LinearIndependent.pair_iff.mpr
    intro a b he
    have h₁ := congrFun he i
    have h₂ := congrFun he j
    simp [x,y,hr.diag,hi] at h₁ h₂
    exact ⟨h₁,h₂⟩
  · funext ⟨k,l⟩
    simp only [Pi.sub_apply,tensorVecQ,x,y]
    field_simp
    linear_combination -hr.plucker i j k l

lemma complete_pair (hi : LinearIndependent ℂ ![x,y]) :
    ∃ z : V, LinearIndependent ℂ ![x,y,z] := by
  obtain ⟨z,hz⟩ := ev_surjective (normal_ne hi) 1
  refine ⟨z,third_outside (S := LinearMap.ker (ev (normal x y))) hi
    (LinearMap.mem_ker.mpr (normal_left _ _)) (LinearMap.mem_ker.mpr (normal_right _ _)) ?_⟩
  rw [LinearMap.mem_ker,hz]
  exact one_ne_zero

theorem commuting_frame (hs : ∃ r ∈ rowSpaceQ h, r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i)) :
    ∃ e : Frame, Comm h e.a e.b := by
  obtain ⟨r,hr,hn,ha⟩ := hs
  obtain ⟨x,y,hi,rfl⟩ := wedge ha hn
  obtain ⟨z,hz⟩ := complete_pair hi
  exact ⟨⟨x,y,z,hz⟩,Comm.iff_row.mpr hr⟩

/-- A hypothetical finite skew example surviving at length six. -/
structure Bad (h : TwoQuditOp 3) (e : Frame) : Prop where
  dimK : Module.finrank ℂ (opKerQ h) = 5
  comm : Comm h e.a e.b
  finite : ¬ ∀ n, IsFF1DOpenQ h n
  live : IsFF1DOpenQ h 6

lemma Bad.reverse (B : Bad h e) : Bad (revOp h) e :=
  ⟨(finrank_opKerQ_revOp_b4 h).trans B.dimK,B.comm.reverse,not_all_rev B.finite,
    (isFF1DOpenQ_revOp_iff h _).mpr B.live⟩

lemma Bad.change (B : Bad h e) {f : Frame} (ha : f.a ∈ Submodule.span ℂ {e.a,e.b})
    (hb : f.b ∈ Submodule.span ℂ {e.a,e.b}) : Bad h f :=
  ⟨B.dimK,B.comm.plane ha hb,B.finite,B.live⟩

def pole (e : Frame) := e.dual 2

lemma pole_a (e : Frame) : ev e.a (pole e) = 0 := by
  rw [ev_comm,pole,Frame.dual_a]
  simp

lemma pole_b (e : Frame) : ev e.b (pole e) = 0 := by
  rw [ev_comm,pole,Frame.dual_b]
  simp

lemma pole_c (e : Frame) : ev e.c (pole e) = 1 := by
  rw [ev_comm,pole,Frame.dual_c]
  simp

lemma pole_ne (e : Frame) : pole e ≠ 0 := by
  intro he
  have hh := pole_c e
  rw [he,map_zero] at hh
  exact zero_ne_one hh

lemma frame_point (e : Frame) (s t u : ℂ) :
    ∃ v, ev e.a v = s ∧ ev e.b v = t ∧ ev e.c v = u := by
  obtain ⟨v,ha,hb,hc⟩ := e.values s t u
  exact ⟨v,(ev_comm _ _).trans ha,(ev_comm _ _).trans hb,(ev_comm _ _).trans hc⟩

lemma frame_eq (e : Frame) (ha : ev e.a x = ev e.a y)
    (hb : ev e.b x = ev e.b y) (hc : ev e.c x = ev e.c y) : x = y := by
  apply eq_of_ev
  intro v
  obtain ⟨a,b,c,rfl⟩ := e.expansion v
  rw [ev_comm,ev_comm _ y]
  simp only [map_add,map_smul,ev_comm x e.a,ev_comm x e.b,ev_comm x e.c,
    ev_comm y e.a,ev_comm y e.b,ev_comm y e.c,ha,hb,hc]

lemma row_eq (e : Frame) (x : V) (ha : val₂ M x e.a = val₂ N x e.a)
    (hb : val₂ M x e.b = val₂ N x e.b) (hc : val₂ M x e.c = val₂ N x e.c) :
    firstEval x M = firstEval x N := frame_eq e ha hb hc

lemma one_row_zero (e : Frame) (x : V)
    (ha : val₂ M x e.a = 0) (hb : val₂ M x e.b = 0) (hc : val₂ M x e.c = 0) :
    firstEval x M = 0 :=
  frame_eq e (ha.trans (map_zero _).symm) (hb.trans (map_zero _).symm)
    (hc.trans (map_zero _).symm)

lemma rows_eq (e : Frame) (ha : firstEval e.a M = firstEval e.a N)
    (hb : firstEval e.b M = firstEval e.b N)
    (hc : firstEval e.c M = firstEval e.c N) : M = N := by
  funext ⟨i,j⟩
  have he : (fun k => M (k,j)) = (fun k => N (k,j)) :=
    frame_eq e (congrFun ha j) (congrFun hb j) (congrFun hc j)
  exact congrFun he i

lemma pole_row (e : Frame) (ha : firstEval e.a M = 0) (hb : firstEval e.b M = 0) :
    M = tensorVecQ (pole e) (firstEval e.c M) := by
  apply rows_eq e
  · rw [firstEval_tensor,pole_a,zero_smul,ha]
  · rw [firstEval_tensor,pole_b,zero_smul,hb]
  · rw [firstEval_tensor,pole_c,one_smul]

lemma pole_joint_zero (ht : ¬ HasSucc h (pole e)) : joint h 2 e.a e.b = ⊥ :=
  joint_of_fiber (pole_ne e) (pole_a e) (pole_b e) e.ab
    (fiber_terminal h (pole_ne e) ht 0)

lemma Bad.twoRows (B : Bad h e) (ht : ¬ HasSucc h (pole e)) : TwoRows h e.a e.b :=
  ⟨B.comm,e.ab,pole_joint_zero ht,B.finite,B.live⟩

lemma Bad.not_pole_pair (B : Bad h e) (hm : M ∈ opKerQ h)
    (ha : firstEval e.a M = 0) (hb : firstEval e.b M = 0)
    (hca : val₂ M e.c e.a = 0) (hcb : val₂ M e.c e.b = 0) : M = 0 := by
  have hc : firstEval e.c M = val₂ M e.c e.c • pole e := by
    apply frame_eq e
    · rw [map_smul,pole_a,smul_zero]
      exact hca
    · rw [map_smul,pole_b,smul_zero]
      exact hcb
    · rw [map_smul,pole_c,smul_eq_mul,mul_one]
      rfl
  have he := pole_row e ha hb
  rw [hc,tensor_scale_right] at he
  by_cases hz : val₂ M e.c e.c = 0
  · rw [he,hz,zero_smul]
  rw [he] at hm
  exact (no_loop B.finite (pole_ne e) (((opKerQ h).smul_mem_iff hz).mp hm)).elim

/-- A row coordinate on the actual kernel. -/
def coord (h : TwoQuditOp 3) (x y : V) : opKerQ h →ₗ[ℂ] ℂ :=
  (ev y).comp ((firstEval x).comp (opKerQ h).subtype)

def sample (h : TwoQuditOp 3) (w : Fin k → V × V) : opKerQ h →ₗ[ℂ] Qudit k :=
  LinearMap.pi fun i => coord h (w i).1 (w i).2

lemma sample_apply (w : Fin k → V × V) (M : opKerQ h) (i : Fin k) :
    sample h w M i = val₂ M.val (w i).1 (w i).2 := rfl

structure Chart (h : TwoQuditOp 3) {k : ℕ} (w : Fin k → V × V) : Prop where
  size : Module.finrank ℂ (opKerQ h) = k
  inj : Function.Injective (sample h w)

variable {w : Fin k → V × V}

lemma Chart.surj (H : Chart h w) : Function.Surjective (sample h w) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj H.inj,H.size,Module.finrank_fin_fun]

def Chart.equiv (H : Chart h w) : opKerQ h ≃ₗ[ℂ] Qudit k :=
  LinearEquiv.ofBijective (sample h w) ⟨H.inj,H.surj⟩

lemma Chart.matching (H : Chart h w) (N : Pair) :
    ∃ M ∈ opKerQ h, ∀ i, val₂ M (w i).1 (w i).2 = val₂ N (w i).1 (w i).2 := by
  obtain ⟨M,hM⟩ := H.surj (fun i => val₂ N (w i).1 (w i).2)
  exact ⟨M,M.property,fun i => congrFun hM i⟩

lemma Chart.rep (H : Chart h w) (x y : V) :
    ∃ a : Qudit k, ∀ M ∈ opKerQ h, val₂ M x y =
      ∑ i, a i * val₂ M (w i).1 (w i).2 := by
  let f := (coord h x y).comp H.equiv.symm.toLinearMap
  refine ⟨fun i => f (Pi.single i 1),?_⟩
  intro M hM
  let u := H.equiv ⟨M,hM⟩
  have hu : ∑ i, u i • (Pi.single i 1 : Qudit k) = u := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have he : f u = val₂ M x y := by
    change coord h x y (H.equiv.symm (H.equiv ⟨M,hM⟩)) = val₂ M x y
    rw [LinearEquiv.symm_apply_apply]
    rfl
  calc
    _ = f u := he.symm
    _ = f (∑ i, u i • (Pi.single i 1 : Qudit k)) := congrArg f hu.symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul,smul_eq_mul,mul_comm]
        rfl

lemma Chart.five {w : Fin 5 → V × V} (H : Chart h w) (x y : V) :
    ∃ a b c d f : ℂ, ∀ M ∈ opKerQ h, val₂ M x y =
      a * val₂ M (w 0).1 (w 0).2 + b * val₂ M (w 1).1 (w 1).2 +
      c * val₂ M (w 2).1 (w 2).2 + d * val₂ M (w 3).1 (w 3).2 +
      f * val₂ M (w 4).1 (w 4).2 := by
  obtain ⟨v,hv⟩ := H.rep x y
  refine ⟨v 0,v 1,v 2,v 3,v 4,?_⟩
  intro M hm
  have ht := hv M hm
  rw [Fin.sum_univ_five] at ht
  exact ht

end
end QSkew
end PU2
