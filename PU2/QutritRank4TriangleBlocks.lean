module

public import PU2.QutritRank4TriangleEnds

@[expose] public section


/-!
# The remaining two lower-triangle generators

When A=Y and B=X, select the matrices with first columns t and b
and subtract their strictly upper parts. The resulting generators are
ta + u bt + m tt and ba + v bt + n tt. The coefficient restrictions
follow from the finite-chain assumption. A direct recursion summing
words formed from t and ba rules out the exceptional value v = 0.
-/

namespace PU2
namespace QBranch
open QBoundary QFront QEnd
open scoped BigOperators Matrix
noncomputable section
variable {h : TwoQuditOp 3}

namespace Balanced

lemma row_expansion (D : Balanced h) (M : Pair) :
    M = tensorVecQ D.a (firstEval D.α M) + tensorVecQ D.t (firstEval D.τ M) +
      tensorVecQ D.b (firstEval D.β M) := by
  funext p
  have he := congrFun (D.expand (colAt p.2 M)) p.1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,col_eval] at he
  change M p = D.a p.1 * firstEval D.α M p.2 + D.t p.1 * firstEval D.τ M p.2 +
    D.b p.1 * firstEval D.β M p.2
  rw [mul_comm (D.a _),mul_comm (D.t _),mul_comm (D.b _)]
  exact he

lemma strict_suffices (D : Balanced h) {M : Pair} (ha : lastEval D.α M = 0)
    (hb : firstEval D.β M = 0) (ht : D.middle M = 0) : M ∈ opKerQ h := by
  have hy (v : V) : ev D.α (firstEval v M) = 0 := by rw [← ev_swap_pair,ha,map_zero]
  have hm := D.axis_b (hy D.τ) ht
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
  rw [D.row_expansion M,hb,tensor_zero_r,add_zero,← hk,tensor_scale_right]
  exact Submodule.add_mem _ ((D.e_Y _).mpr ((D.zeroA _).mp (hy _)))
    (Submodule.smul_mem _ _ D.e_tb)

lemma replace_strict (D : Balanced h) {M N : Pair} (hm : M ∈ opKerQ h)
    (ha : lastEval D.α M = lastEval D.α N)
    (hb : firstEval D.β M = firstEval D.β N) (ht : D.middle M = D.middle N) :
    N ∈ opKerQ h := by
  have hs : M-N ∈ opKerQ h := D.strict_suffices
    (by rw [map_sub,ha,sub_self]) (by rw [map_sub,hb,sub_self]) (by rw [map_sub,ht,sub_self])
  have hh := (opKerQ h).sub_mem hm hs
  rwa [sub_sub_cancel] at hh

def lower (D : Balanced h) (x : V) (u m : ℂ) : Pair :=
  tensorVecQ x D.a + u • tensorVecQ D.b D.t + m • tensorVecQ D.t D.t

lemma lower_col (D : Balanced h) (x : V) (u m : ℂ) :
    lastEval D.α (D.lower x u m) = x := by
  simp only [lower,map_add,map_smul,lastEval_tensor,D.αa,D.αt,one_smul,zero_smul,
    smul_zero,add_zero]

lemma lower_row (D : Balanced h) (x : V) (u m : ℂ) :
    firstEval D.β (D.lower x u m) = ev D.β x • D.a + u • D.t := by
  simp only [lower,map_add,map_smul,firstEval_tensor,D.βt,D.βb,one_smul,zero_smul,
    smul_zero,add_zero]

lemma lower_mid (D : Balanced h) (x : V) (u m : ℂ) :
    D.middle (D.lower x u m) = m := by
  simp [lower,middle_tensor,D.τa,D.τt,D.τb]

lemma lower_exists (D : Balanced h) (hb : D.B = D.X) {x : V} (hx : x ∈ D.A) :
    ∃ u m : ℂ, D.lower x u m ∈ opKerQ h := by
  obtain ⟨M,hm,rfl⟩ := hx
  let w := firstEval D.β M
  have hw : w ∈ D.X := hb ▸ D.row_in hm
  have he := D.expand w
  rw [(D.zeroB _).mpr hw,zero_smul,add_zero] at he
  refine ⟨ev D.τ w,D.middle M,D.replace_strict hm (D.lower_col _ _ _).symm ?_
    (D.lower_mid _ _ _).symm⟩
  rw [lower_row]
  change w = ev D.β (lastEval D.α M) • D.a + ev D.τ w • D.t
  rw [D.column_cross]
  exact he

/-- One recursive step for a sum over one-letter and two-letter blocks. -/
lemma prolong_blocks (D : Balanced h) {k : ℂ}
    (hk : tensorVecQ D.t D.t + k • tensorVecQ D.b D.a ∈ opKerQ h)
    {n : ℕ} {φ : QState 3 (Fin n)} {ψ : QState 3 (Fin (n+1))}
    (hm : prepend D.a φ ∈ GroundSpace1DOpenQ h (n+1))
    (hg : ψ ∈ GroundSpace1DOpenQ h (n+1))
    (hs : ∀ t, ∃ c : ℂ, letter ψ t = φ t • D.t + c • D.b) :
    prepend D.t ψ + k • prepend D.b (prepend D.a φ) ∈ GroundSpace1DOpenQ h (n+2) := by
  apply ground_of_firstPair
  · intro i
    have he : front (prepend D.t ψ + k • prepend D.b (prepend D.a φ)) i =
        D.t i • ψ + k • D.b i • prepend D.a φ := by
      funext t
      simp [front,prepend_cons]
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hg)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hm))
  · intro t
    obtain ⟨c,hc⟩ := hs t
    have ha : letter (prepend D.a φ) t = φ t • D.a := by
      ext i
      simp [letter,prepend_cons,mul_comm]
    rw [firstPair_add,firstPair_smul,prepend_first,prepend_first,hc,ha,
      tensor_add_right,tensor_scale_right,tensor_scale_right,tensor_scale_right,
      add_right_comm,smul_comm k (φ t),← smul_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hk) (Submodule.smul_mem _ _ D.e_tb)

lemma block_successor (D : Balanced h) {k : ℂ}
    {n : ℕ} (φ : QState 3 (Fin n)) (ψ : QState 3 (Fin (n+1))) (s : Fin (n+1) → Fin 3) :
    ∃ c : ℂ, letter (prepend D.t ψ + k • prepend D.b (prepend D.a φ)) s =
      ψ s • D.t + c • D.b := by
  refine ⟨k * prepend D.a φ s,?_⟩
  ext i
  simp only [letter,Pi.add_apply,Pi.smul_apply,smul_eq_mul,prepend_cons]
  ring

lemma block_ne (D : Balanced h) {n : ℕ}
    {φ : QState 3 (Fin n)} {ψ : QState 3 (Fin (n+1))} (hn : φ ≠ 0)
    (hs : ∀ t, ∃ c : ℂ, letter ψ t = φ t • D.t + c • D.b) : ψ ≠ 0 := by
  intro h0
  apply hn
  funext t
  obtain ⟨c,hc⟩ := hs t
  have ht := congrArg (ev D.τ) hc
  rw [h0,show letter (0 : QState 3 (Fin (n+1))) t = 0 from rfl,map_zero,map_add,
    map_smul,map_smul,D.τt,D.τb,smul_zero,add_zero,smul_eq_mul,mul_one] at ht
  exact ht.symm

lemma blocks (D : Balanced h) {k : ℂ}
    (hk : tensorVecQ D.t D.t + k • tensorVecQ D.b D.a ∈ opKerQ h) (n : ℕ) :
    ∃ (φ : QState 3 (Fin n)) (ψ : QState 3 (Fin (n+1))),
      φ ∈ GroundSpace1DOpenQ h n ∧ φ ≠ 0 ∧ prepend D.a φ ∈ GroundSpace1DOpenQ h (n+1) ∧
      ψ ∈ GroundSpace1DOpenQ h (n+1) ∧
      ∀ t, ∃ c : ℂ, letter ψ t = φ t • D.t + c • D.b := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1,fun t => D.t (t 0),fun i hi => by omega,
      fun he => one_ne_zero (congrFun he ![]),fun i hi => by omega,fun i hi => by omega,?_⟩
    intro s
    refine ⟨0,?_⟩
    rw [zero_smul,add_zero,one_smul]
    funext i
    simp [letter]
  | succ n ih =>
    obtain ⟨φ,ψ,_,hn,hm,hg,hs⟩ := ih
    have hΨ : (⟨ψ,hg⟩ : GroundSpace1DOpenQ h (n+1)) ∈
        restrictFirst h (n+1) (succ h D.a) := by
      apply mem_first.mpr
      intro t
      obtain ⟨c,hc⟩ := hs t
      change letter ψ t ∈ D.Y
      rw [hc]
      exact D.Y.add_mem (D.Y.smul_mem _ D.t_Y) (D.Y.smul_mem _ D.b_Y)
    have ha : prepend D.a ψ ∈ GroundSpace1DOpenQ h (n+2) :=
      prepend_mem (n := n) (u := D.a) (Φ := ⟨ψ,hg⟩) hΨ
    refine ⟨ψ,prepend D.t ψ + k • prepend D.b (prepend D.a φ),hg,D.block_ne hn hs,ha,?_,?_⟩
    · exact D.prolong_blocks (φ := φ) (ψ := ψ) hk hm hg hs
    · exact D.block_successor (k := k) φ ψ

lemma no_block (D : Balanced h) (k : ℂ) :
    tensorVecQ D.t D.t + k • tensorVecQ D.b D.a ∉ opKerQ h := by
  intro hk
  apply D.hn
  intro n
  obtain ⟨φ,_,hm,hn,_⟩ := D.blocks hk n
  exact ⟨φ,hn,hm⟩

lemma u_ne (D : Balanced h) {u m : ℂ} (hu : D.lower D.t u m ∈ opKerQ h) : u ≠ 0 := by
  intro he
  have hh := (D.first_iff_last hu).mp (by rw [lower_row,D.βt,he,zero_smul,zero_smul,zero_add])
  rw [lower_col] at hh
  exact D.ht hh

lemma v_ne (D : Balanced h) {v n : ℂ} (hv : D.lower D.b v n ∈ opKerQ h) : v ≠ 0 := by
  intro he
  rw [lower,he,zero_smul,add_zero] at hv
  by_cases h0 : n = 0
  · rw [h0,zero_smul,add_zero] at hv
    exact D.T.P.no_return D.hn hv
  apply D.no_block n⁻¹
  have hm := Submodule.smul_mem _ n⁻¹ hv
  rwa [smul_add,inv_smul_smul₀ h0,add_comm] at hm

lemma n_ne (D : Balanced h) {v n : ℂ} (hv : D.lower D.b v n ∈ opKerQ h) : n ≠ 0 := by
  intro he
  rw [lower,he,zero_smul,add_zero,← tensor_scale_right,← tensor_add_right] at hv
  have hh := Few.affine_ne D.basis3.ab v
  exact D.T.P.no_b_X D.hn hh hv (D.X.add_mem D.a_X (D.X.smul_mem _ D.t_X))

lemma determinant_ne (D : Balanced h) {u v m n : ℂ}
    (hu : D.lower D.t u m ∈ opKerQ h) (hv : D.lower D.b v n ∈ opKerQ h) :
    u*n - m*v ≠ 0 := by
  intro he
  have hn := D.n_ne hv
  have hvec : n • D.t - m • D.b ≠ 0 := by
    intro hh
    have he' : n • D.t + (-m) • D.b = 0 := by rwa [neg_smul,← sub_eq_add_neg]
    exact hn (LinearIndependent.pair_iff.mp D.basis3.bc _ _ he').1
  have hs := (opKerQ h).sub_mem ((opKerQ h).smul_mem n hu) ((opKerQ h).smul_mem m hv)
  have heq : n • D.lower D.t u m - m • D.lower D.b v n =
      tensorVecQ (n • D.t - m • D.b) D.a := by
    simp only [lower,tensor_sub_left,tensor_scale_left,smul_add,smul_smul,
      mul_comm n u,sub_eq_zero.mp he,mul_comm n m]
    abel
  rw [heq] at hs
  exact D.T.P.no_Y_a D.hn hvec hs
    (D.Y.sub_mem (D.Y.smul_mem _ D.t_Y) (D.Y.smul_mem _ D.b_Y))

end Balanced

/-- The only parameter family still compatible with length eight. -/
structure LowerData (h : TwoQuditOp 3) where
  D : Balanced h
  eqA : D.A = D.Y
  eqB : D.B = D.X
  u : ℂ
  v : ℂ
  m : ℂ
  n : ℂ
  first : D.lower D.t u m ∈ opKerQ h
  second : D.lower D.b v n ∈ opKerQ h

namespace LowerData

lemma exists_of_eight (hk : Module.finrank ℂ (opKerQ h) = 5) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hf : IsFF1DOpenQ h 8) : Nonempty (LowerData h) := by
  obtain ⟨D⟩ := Balanced.of_eight hk hn hf
  have ha := D.A_of_eight hf
  have hb := D.B_of_eight hf
  obtain ⟨u,m,hu⟩ := D.lower_exists hb (ha.symm ▸ D.t_Y)
  obtain ⟨v,n,hv⟩ := D.lower_exists hb (ha.symm ▸ D.b_Y)
  exact ⟨⟨D,ha,hb,u,v,m,n,hu,hv⟩⟩

lemma u_ne (L : LowerData h) : L.u ≠ 0 := L.D.u_ne L.first
lemma v_ne (L : LowerData h) : L.v ≠ 0 := L.D.v_ne L.second
lemma n_ne (L : LowerData h) : L.n ≠ 0 := L.D.n_ne L.second
lemma determinant_ne (L : LowerData h) : L.u * L.n - L.m * L.v ≠ 0 :=
  L.D.determinant_ne L.first L.second

lemma no_b (L : LowerData h) : ¬ HasSucc h L.D.b := L.D.b_terminal L.eqB
lemma no_a (L : LowerData h) : ¬ HasPred h L.D.a := L.D.a_initial L.eqA

lemma C_four_le (L : LowerData h) (hf : IsFF1DOpenQ h 8) :
    2 ≤ Module.finrank ℂ (QBoundary.D h 4 L.D.α) := by
  have hr := L.D.Y_count L.eqA 2
  have h₃ := L.D.Y_cubic_le L.eqA
  have h₄ := L.D.fourth_of_eight hf
  simp only [Nat.reduceAdd] at hr
  omega


lemma column_Y (L : LowerData h) {M : Pair} (hm : M ∈ opKerQ h) :
    lastEval L.D.α M ∈ L.D.Y := L.eqA ▸ L.D.column_in hm

lemma row_X (L : LowerData h) {M : Pair} (hm : M ∈ opKerQ h) :
    firstEval L.D.β M ∈ L.D.X := L.eqB ▸ L.D.row_in hm

lemma reconstruct (L : LowerData h) {M : Pair} (hm : M ∈ opKerQ h) :
    ∃ c d : ℂ, lastEval L.D.α M = c • L.D.t + d • L.D.b ∧
      firstEval L.D.β M = d • L.D.a + (L.u*c + L.v*d) • L.D.t ∧
      L.D.middle M = L.m*c + L.n*d := by
  obtain ⟨c,d,he⟩ := L.D.T.Y_decomp L.D.hn (L.column_Y hm)
  let N := c • L.D.lower L.D.t L.u L.m + d • L.D.lower L.D.b L.v L.n
  have hn : N ∈ opKerQ h := Submodule.add_mem _
    (Submodule.smul_mem _ _ L.first) (Submodule.smul_mem _ _ L.second)
  have hh : lastEval L.D.α M = lastEval L.D.α N := by
    unfold N
    rw [map_add,map_smul,map_smul,Balanced.lower_col,Balanced.lower_col]
    exact he
  refine ⟨c,d,he,?_,?_⟩
  · rw [L.D.transfer_eq hm hn hh]
    unfold N
    rw [map_add,map_smul,map_smul,Balanced.lower_row,Balanced.lower_row,L.D.βt,L.D.βb,
      zero_smul,zero_add,one_smul,smul_add,smul_smul,smul_smul,mul_comm c L.u,mul_comm d L.v,
      add_smul]
    abel
  · rw [L.D.transfer_mid hm hn hh]
    unfold N
    rw [map_add,map_smul,map_smul,Balanced.lower_mid,Balanced.lower_mid,
      smul_eq_mul,smul_eq_mul,mul_comm c,mul_comm d]

lemma param_nonzero (L : LowerData h) : 1 - L.m * L.v / (L.u * L.n) ≠ 0 := by
  intro he
  have hh := (eq_div_iff (mul_ne_zero L.u_ne L.n_ne)).mp (sub_eq_zero.mp he)
  rw [one_mul] at hh
  exact L.determinant_ne (sub_eq_zero.mpr hh)

lemma two_rows (L : LowerData h) :
    LinearIndependent ℂ ![L.D.a + L.v • L.D.t,L.u • L.D.t] := by
  apply LinearIndependent.pair_iff.mpr
  intro c d he
  rw [smul_add,smul_smul,smul_smul,add_assoc,← add_smul] at he
  obtain ⟨h₁,h₂⟩ := LinearIndependent.pair_iff.mp L.D.basis3.ab _ _ he
  rw [h₁,zero_mul,zero_add] at h₂
  exact ⟨h₁,(mul_eq_zero.mp h₂).resolve_right L.u_ne⟩

end LowerData
end
end QBranch
end PU2
