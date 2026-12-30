module

public import PU2.QutritRank4TwistedSkew

@[expose] public section


/-!
# Quadratic tests on a twisted alternating subspace

The test at z contracts a pair by z on the first side and by z after
untwisting on the second. The twisted alternating subspace lies in the
kernel of every test. If a test is nonzero on K, the two-dimensional
pencil at z and the alternating subspace have nonzero intersection,
since both lie in the same four-dimensional kernel inside K.
-/

namespace PU2
namespace QBranch
open QBoundary QPoly Filter
open scoped BigOperators Matrix
noncomputable section

variable {G : V ≃ₗ[ℂ] V} {h : TwoQuditOp 3} {z : V}

def qtest (G : V ≃ₗ[ℂ] V) (z : V) : Pair →ₗ[ℂ] ℂ :=
  (ev z).comp (G.symm.toLinearMap.comp (firstEval z))

lemma qtest_eval (G : V ≃ₗ[ℂ] V) (z : V) (M : Pair) :
    qtest G z M = ev z (G.symm (firstEval z M)) := rfl

lemma qtest_tensor (G : V ≃ₗ[ℂ] V) (z x y : V) :
    qtest G z (tensorVecQ x y) = ev z x * ev z (G.symm y) := by
  rw [qtest_eval,firstEval_tensor,map_smul,map_smul,smul_eq_mul]

lemma qtest_twisted (G : V ≃ₗ[ℂ] V) (z x y : V) :
    qtest G z (tensorVecQ x (G y)) = ev z x * ev z y := by
  rw [qtest_tensor,G.symm_apply_apply]

lemma qtest_cone (G : V ≃ₗ[ℂ] V) (z : V) (e : Frame) :
    qtest G z (conePair G e) = ev z e.a * ev z e.c - ev z e.b ^ 2 := by
  rw [conePair,map_sub,qtest_twisted,qtest_twisted,pow_two]

lemma qtest_cone_nonzero (G : V ≃ₗ[ℂ] V) (e : Frame) :
    ∃ z, qtest G z (conePair G e) ≠ 0 := by
  obtain ⟨z,ha,hb,hc⟩ := e.values 1 0 1
  exact ⟨z,by rw [qtest_cone,ha,hb,hc]; norm_num⟩

lemma qtest_curve (G : V ≃ₗ[ℂ] V) (M : Pair) {z : ℂ → V} (hz : Curve z) :
    Scalar fun t => qtest G (z t) M := by
  have he := (curve_first hz M).map G.symm.toLinearMap
  exact Scalar.sum (a := fun i t => z t i * G.symm (firstEval (z t) M) i)
    (fun i => (hz.coord i).mul (he.coord i))

lemma qtest_good (G : V ≃ₗ[ℂ] V) (e : Frame) :
    Good fun z => qtest G z (conePair G e) ≠ 0 :=
  ⟨fun _ hz _ h => (qtest_curve _ _ hz).generic_ne h,qtest_cone_nonzero _ _⟩

lemma qtest_alt (G : V ≃ₗ[ℂ] V) (x y z : V) : qtest G z (alt G x y) = 0 := by
  rw [alt,map_sub,qtest_twisted,qtest_twisted,mul_comm,sub_self]

def alternating (G : V ≃ₗ[ℂ] V) : Submodule ℂ Pair :=
  Submodule.span ℂ (Set.range fun p : V × V => alt G p.1 p.2)

lemma alt_mem (G : V ≃ₗ[ℂ] V) (x y : V) : alt G x y ∈ alternating G :=
  Submodule.subset_span ⟨(x,y),rfl⟩

lemma alt_le {S : Submodule ℂ Pair} (he : ∀ x y, alt G x y ∈ S) :
    alternating G ≤ S := by
  rw [alternating,Submodule.span_le]
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact he x y

lemma alt_le_kernel (hg : Twist h G) : alternating G ≤ opKerQ h := alt_le hg

lemma qtest_zero (G : V ≃ₗ[ℂ] V) (z : V) : alternating G ≤ LinearMap.ker (qtest G z) :=
  alt_le fun _ _ => LinearMap.mem_ker.mpr (qtest_alt _ _ _ _)

lemma contract_alt (G : V ≃ₗ[ℂ] V) (z x y : V) :
    firstEval z (alt G x y) = ev z x • G y - ev z y • G x := by
  rw [alt,map_sub,firstEval_tensor,firstEval_tensor]

lemma three_pair_of_cancel {x y z : Pair}
    (he : ∀ a b c : ℂ, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    LinearIndependent ℂ ![x,y,z] := by
  rw [Fintype.linearIndependent_iff]
  intro t ht
  rw [Fin.sum_univ_three] at ht
  obtain ⟨h₁,h₂,h₃⟩ := he _ _ _ ht
  intro i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

lemma three_alt_li (G : V ≃ₗ[ℂ] V) (e : Frame) :
    LinearIndependent ℂ ![alt G e.a e.b,alt G e.a e.c,alt G e.b e.c] := by
  apply three_pair_of_cancel
  intro a b c he
  have h₀ := congrArg (firstEval (e.dual 0)) he
  simp only [map_add,map_smul,map_zero,contract_alt,e.dual_a,e.dual_b,e.dual_c] at h₀
  norm_num at h₀
  rw [← map_smul,← map_smul,← map_add] at h₀
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp e.bc _ _ (G.map_eq_zero_iff.mp h₀)
  have h₁ := congrArg (firstEval (e.dual 1)) he
  simp only [map_add,map_smul,map_zero,contract_alt,e.dual_a,e.dual_b,e.dual_c,ha,hb] at h₁
  norm_num at h₁
  exact ⟨ha,hb,h₁.resolve_right e.nc⟩

lemma alternating_rank (G : V ≃ₗ[ℂ] V) : 3 ≤ Module.finrank ℂ (alternating G) := by
  let e : Frame := ⟨unitV 0,unitV 1,unitV 2,by
    apply triple_of_cancel
    intro a b c he
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    have h₂ := congrFun he 2
    simp [unitV] at h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩⟩
  exact rank_of_triple (three_alt_li G e) (alt_mem _ _ _) (alt_mem _ _ _) (alt_mem _ _ _)

lemma qtest_pencil (h : TwoQuditOp 3) (G : V ≃ₗ[ℂ] V) (z : V) :
    pencil h z ≤ LinearMap.ker (qtest G z) := by
  rw [pencil_eq_first]
  rintro M ⟨_,he⟩
  apply LinearMap.mem_ker.mpr
  rw [qtest_eval,LinearMap.mem_ker.mp he,map_zero,map_zero]

lemma qtest_kernel_le (hk : Module.finrank ℂ (opKerQ h) = 5) {M : Pair}
    (hm : M ∈ opKerQ h) (he : qtest G z M ≠ 0) :
    Module.finrank ℂ ↥(opKerQ h ⊓ LinearMap.ker (qtest G z)) ≤ 4 := by
  have hlt : opKerQ h ⊓ LinearMap.ker (qtest G z) < opKerQ h := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro hh
    have hm' : M ∈ opKerQ h ⊓ LinearMap.ker (qtest G z) := hh.symm ▸ hm
    exact he (LinearMap.mem_ker.mp hm'.2)
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hk] at hh
  exact Nat.le_of_lt_succ hh

lemma pencil_meets_alt (hg : Twist h G) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hr : Module.finrank ℂ (pencil h z) = 2) {M : Pair}
    (hm : M ∈ opKerQ h) (he : qtest G z M ≠ 0) :
    ∃ N ∈ pencil h z, N ∈ alternating G ∧ N ≠ 0 := by
  have hsub : pencil h z ⊔ alternating G ≤ opKerQ h ⊓ LinearMap.ker (qtest G z) :=
    sup_le (le_inf (by rw [pencil_eq_first]; exact inf_le_left) (qtest_pencil _ _ _))
      (le_inf (alt_le_kernel hg) (qtest_zero G z))
  have hu := (Submodule.finrank_mono hsub).trans (qtest_kernel_le hk hm he)
  have ha := alternating_rank G
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (pencil h z) (alternating G)
  have hn : pencil h z ⊓ alternating G ≠ ⊥ := by
    intro ht
    rw [ht,finrank_bot,add_zero,hr] at hh
    exact (by decide : ¬ 2+3 ≤ 4) ((Nat.add_le_add_left ha 2).trans (hh.ge.trans hu))
  obtain ⟨N,⟨hp,ha⟩,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨N,hp,ha,hne⟩

lemma unit_eval (x : V) (i : Fin 3) : ev (unitV i) x = x i :=
  (ev_comm _ _).trans (ev_single _ _)

lemma eq_of_ev {x y : V} (he : ∀ z, ev z x = ev z y) : x = y := by
  funext i
  rw [← unit_eval x i,← unit_eval y i,he]

lemma ev_shift (z w x : V) : ev (z+w) x = ev z x + ev w x := add_dotProduct z w x

lemma dual_left {x y : V} (hi : LinearIndependent ℂ ![x,y]) :
    ∃ z, ev z x = 1 ∧ ev z y = 0 := by
  obtain ⟨z,hx,hy⟩ := sep_eval hi
  refine ⟨(ev z x)⁻¹ • z,?_,?_⟩
  · rw [ev_comm,map_smul,smul_eq_mul,ev_comm x z,inv_mul_cancel₀ hx]
  · rw [ev_comm,map_smul,ev_comm y z,hy,smul_zero]

lemma ev_polar {x y u v : V} (he : ∀ z, ev z x * ev z u + ev z y * ev z v = 0)
    (z w : V) : ev z x * ev w u + ev w x * ev z u +
      (ev z y * ev w v + ev w y * ev z v) = 0 := by
  have hh := he (z+w)
  simp only [ev_shift] at hh
  linear_combination hh - he z - he w

lemma vanish_pair {x y u v : V} (hi : LinearIndependent ℂ ![x,y])
    (he : ∀ z, ev z x * ev z u + ev z y * ev z v = 0) :
    ∃ c : ℂ, u = c • y ∧ v = -(c • x) := by
  obtain ⟨a,hax,hay⟩ := dual_left hi
  obtain ⟨b,hby,hbx⟩ := dual_left (pairLI_flip hi)
  have hau : ev a u = 0 := by simpa [hax,hay] using he a
  have hbv : ev b v = 0 := by simpa [hbx,hby] using he b
  have hab := ev_polar he a b
  rw [hax,hay,hbx,hby] at hab
  refine ⟨ev b u,eq_of_ev (fun z => ?_),eq_of_ev (fun z => ?_)⟩
  · have hh := ev_polar he a z
    rw [hax,hay,hau] at hh
    rw [map_smul,smul_eq_mul]
    linear_combination hh - ev z y * hab
  · have hh := ev_polar he b z
    rw [hbx,hby,hbv] at hh
    rw [map_neg,map_smul,smul_eq_mul]
    linear_combination hh

lemma two_alternating {x y u v : V} (hi : LinearIndependent ℂ ![x,y])
    (hm : tensorVecQ x u + tensorVecQ y v ∈ alternating G) :
    ∃ c : ℂ, G.symm u = c • y ∧ G.symm v = -(c • x) := by
  apply vanish_pair hi
  intro t
  have he := LinearMap.mem_ker.mp (qtest_zero G t hm)
  rwa [map_add,qtest_tensor,qtest_tensor] at he

namespace Grid

def first (H : Grid h z) := tensorVecQ H.x H.e.a + tensorVecQ H.y H.e.b
def second (H : Grid h z) := tensorVecQ H.x H.e.b + tensorVecQ H.y H.e.c

lemma generator_mix (H : Grid h z) (a b : ℂ) :
    a • H.first + b • H.second =
    tensorVecQ H.x (a • H.e.a + b • H.e.b) + tensorVecQ H.y (a • H.e.b + b • H.e.c) := by
  simp only [first,second,smul_add,tensor_add_right,tensor_scale_right]
  abel

/-- A nonzero alternating pencil combination gives the identities
that relate the new three-entry frame to the fixed G. -/
lemma relation (H : Grid h z) (hg : Twist h G)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hr : Module.finrank ℂ (pencil h z) = 2)
    {M : Pair} (hm : M ∈ opKerQ h) (he : qtest G z M ≠ 0) :
    ∃ a b c : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      a • G.symm H.e.a + b • G.symm H.e.b = c • H.y ∧
      a • G.symm H.e.b + b • G.symm H.e.c = -(c • H.x) := by
  obtain ⟨N,hp,ha,hn⟩ := pencil_meets_alt hg hk hr hm he
  obtain ⟨a,b,hab⟩ := mix_of_mem H.independent hr H.left H.right hp
  change N = a • H.first + b • H.second at hab
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0
    exact hn (by rw [hab,h0.1,h0.2,zero_smul,zero_smul,zero_add])
  rw [hab,H.generator_mix] at ha
  obtain ⟨c,h₁,h₂⟩ := two_alternating H.xy ha
  simp only [map_add,map_smul] at h₁ h₂
  exact ⟨a,b,c,hne,h₁,h₂⟩

lemma q_first (H : Grid h z) (G : V ≃ₗ[ℂ] V) : qtest G z H.first = 0 :=
  LinearMap.mem_ker.mp (qtest_pencil _ _ _ H.left)

lemma q_second (H : Grid h z) (G : V ≃ₗ[ℂ] V) : qtest G z H.second = 0 :=
  LinearMap.mem_ker.mp (qtest_pencil _ _ _ H.right)


/-- The extra pair coming from the frame pulled back by G. -/
def pulled (H : Grid h z) (G : V ≃ₗ[ℂ] V) :=
  tensorVecQ (G.symm H.e.a) H.e.c - tensorVecQ (G.symm H.e.b) H.e.b

lemma pulled_cone (H : Grid h z) (G : V ≃ₗ[ℂ] V) :
    H.pulled G = conePair G (H.e.mapped G.symm) := by
  change _ = tensorVecQ (G.symm H.e.a) (G (G.symm H.e.c)) -
    tensorVecQ (G.symm H.e.b) (G (G.symm H.e.b))
  rw [G.apply_symm_apply,G.apply_symm_apply]
  rfl

lemma tensor_neg_left (x y : V) : tensorVecQ (-x) y = -tensorVecQ x y := by
  ext p
  simp [tensorVecQ]

def between (G : V ≃ₗ[ℂ] V) (x y : V) :=
  tensorVecQ (G.symm x) y - tensorVecQ (G.symm y) x

lemma between_alt (G : V ≃ₗ[ℂ] V) (x y : V) : between G x y ∈ alternating G := by
  have he := alt_mem G (G.symm x) (G.symm y)
  rwa [alt,G.apply_symm_apply,G.apply_symm_apply] at he

lemma pull_first (H : Grid h z) {a b c : ℂ}
    (hy : a • G.symm H.e.a + b • G.symm H.e.b = c • H.y)
    (hx : a • G.symm H.e.b + b • G.symm H.e.c = -(c • H.x)) :
    c • H.first = a • between G H.e.a H.e.b + b • between G H.e.a H.e.c -
      b • H.pulled G := by
  have hx' := neg_eq_iff_eq_neg.mpr hx
  rw [first,smul_add,← tensor_scale_left,← tensor_scale_left,← hy,← hx']
  simp only [between,pulled,tensor_neg_left,tensor_add_left,tensor_scale_left,smul_sub]
  abel

lemma pull_second (H : Grid h z) {a b c : ℂ}
    (hy : a • G.symm H.e.a + b • G.symm H.e.b = c • H.y)
    (hx : a • G.symm H.e.b + b • G.symm H.e.c = -(c • H.x)) :
    c • H.second = a • H.pulled G + b • between G H.e.b H.e.c := by
  have hx' := neg_eq_iff_eq_neg.mpr hx
  rw [second,smul_add,← tensor_scale_left,← tensor_scale_left,← hy,← hx']
  simp only [between,pulled,tensor_neg_left,tensor_add_left,tensor_scale_left,smul_sub]
  abel

theorem pulled_mem (H : Grid h z) (hg : Twist h G)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hr : Module.finrank ℂ (pencil h z) = 2)
    {M : Pair} (hm : M ∈ opKerQ h) (he : qtest G z M ≠ 0) :
    H.pulled G ∈ opKerQ h ∧ qtest G z (H.pulled G) = 0 := by
  let S := opKerQ h ⊓ LinearMap.ker (qtest G z)
  have hb (x y : V) : between G x y ∈ S :=
    ⟨alt_le_kernel hg (between_alt G x y),qtest_zero G z (between_alt G x y)⟩
  obtain ⟨a,b,c,hne,hy,hx⟩ := H.relation hg hk hr hm he
  have hs : H.pulled G ∈ S := by
    rcases hne with ha|hb'
    · have hu : c • H.second ∈ S := S.smul_mem _ ⟨H.right_mem,LinearMap.mem_ker.mpr (H.q_second _)⟩
      rw [H.pull_second hy hx] at hu
      apply (S.smul_mem_iff ha).mp
      have hv := S.sub_mem hu (S.smul_mem b (hb H.e.b H.e.c))
      rwa [add_sub_cancel_right] at hv
    · have hu : c • H.first ∈ S := S.smul_mem _ ⟨H.left_mem,LinearMap.mem_ker.mpr (H.q_first _)⟩
      rw [H.pull_first hy hx] at hu
      apply (S.smul_mem_iff hb').mp
      have hv := S.sub_mem (S.add_mem (S.smul_mem a (hb H.e.a H.e.b))
        (S.smul_mem b (hb H.e.a H.e.c))) hu
      rwa [sub_sub_cancel] at hv
  exact ⟨hs.1,LinearMap.mem_ker.mp hs.2⟩

end Grid
end
end QBranch
end PU2
