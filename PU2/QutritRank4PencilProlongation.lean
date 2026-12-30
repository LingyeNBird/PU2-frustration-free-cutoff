module

public import PU2.QutritRank4ShortPaths

@[expose] public section


/-!
# Explicit prolongation of a two-dimensional pencil

If the two generators have rows (b,a) and (c,d) in a basis (x,y)
of the first plane, a length-three prolongation has coefficients p,q
with bp+cq and ap+dq in the original kernel. The proof works directly
with the three-site coordinate functions.
-/

namespace PU2
namespace QBranch
open QBoundary QFront
open scoped BigOperators Matrix
noncomputable section

section Two

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

def mix (a b : E) : (ℂ × ℂ) →ₗ[ℂ] E where
  toFun p := p.1 • a + p.2 • b
  map_add' _ _ := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' _ _ := by simp [smul_add,smul_smul]

omit [FiniteDimensional ℂ E] in
lemma mix_injective {a b : E} (hli : LinearIndependent ℂ ![a,b]) :
    Function.Injective (mix a b) := by
  rw [injective_iff_map_eq_zero]
  intro p he
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp hli p.1 p.2 he
  exact Prod.ext ha hb

lemma mix_range {a b : E} (hli : LinearIndependent ℂ ![a,b]) {S : Submodule ℂ E}
    (hr : Module.finrank ℂ S = 2) (ha : a ∈ S) (hb : b ∈ S) :
    LinearMap.range (mix a b) = S := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨p,rfl⟩
    exact S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)
  · rw [LinearMap.finrank_range_of_inj (mix_injective hli),hr,
      Module.finrank_prod,Module.finrank_self]

lemma mix_of_mem {a b : E} (hli : LinearIndependent ℂ ![a,b]) {S : Submodule ℂ E}
    (hr : Module.finrank ℂ S = 2) (ha : a ∈ S) (hb : b ∈ S) {v : E} (hv : v ∈ S) :
    ∃ c d : ℂ, v = c • a + d • b := by
  rw [← mix_range hli hr ha hb] at hv
  obtain ⟨p,hp⟩ := hv
  exact ⟨p.1,p.2,hp.symm⟩

omit [FiniteDimensional ℂ E] in
lemma pair_of_outside {a b : E} (ha : a ≠ 0) (hb : b ∉ Submodule.span ℂ {a}) :
    LinearIndependent ℂ ![a,b] := by
  apply LinearIndependent.pair_iff.mpr
  intro c d he
  by_cases hd : d = 0
  · rw [hd,zero_smul,add_zero] at he
    exact ⟨(smul_eq_zero.mp he).resolve_right ha,hd⟩
  exact (hb ((Submodule.smul_mem_iff _ hd).mp (by
    rw [eq_neg_of_add_eq_zero_right he]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_singleton a)))))).elim

omit [FiniteDimensional ℂ E] in
lemma second_of_two {S : Submodule ℂ E} (hr : 2 ≤ Module.finrank ℂ S) {a : E}
    (ha : a ≠ 0) : ∃ b ∈ S, LinearIndependent ℂ ![a,b] := by
  by_contra! he
  have hle : S ≤ Submodule.span ℂ {a} := by
    intro b hb
    by_contra h
    exact he b hb (pair_of_outside ha h)
  have hn := hr.trans (Submodule.finrank_mono hle)
  rw [finrank_span_singleton ha] at hn
  omega

omit [FiniteDimensional ℂ E] in
lemma two_of_rank {S : Submodule ℂ E} (hr : 2 ≤ Module.finrank ℂ S) :
    ∃ a b : E, a ∈ S ∧ b ∈ S ∧ LinearIndependent ℂ ![a,b] := by
  have hn : S ≠ ⊥ := by intro he; rw [he,finrank_bot] at hr; omega
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨b,hb,hli⟩ := second_of_two hr hne
  exact ⟨a,b,ha,hb,hli⟩

end Two

lemma decompose_cols {x y : V} (hi : LinearIndependent ℂ ![x,y])
    {S : Submodule ℂ V} (hr : Module.finrank ℂ S = 2) (hx : x ∈ S) (hy : y ∈ S)
    {M : Pair} (hm : ∀ j, colAt j M ∈ S) :
    ∃ c d : V, M = tensorVecQ x c + tensorVecQ y d := by
  choose c d he using (fun j => mix_of_mem hi hr hx hy (hm j))
  refine ⟨c,d,?_⟩
  funext p
  change M p = x p.1 * c p.2 + y p.1 * d p.2
  rw [mul_comm (x p.1),mul_comm (y p.1)]
  exact congrFun (he p.2) p.1

lemma pencil_decomp {h : TwoQuditOp 3} {z x y : V} (hz : z ≠ 0)
    (hi : LinearIndependent ℂ ![x,y]) (hx : ev z x = 0) (hy : ev z y = 0)
    {M : Pair} (hm : M ∈ pencil h z) :
    ∃ c d : V, M = tensorVecQ x c + tensorVecQ y d :=
  decompose_cols hi (plane_dim hz) (LinearMap.mem_ker.mpr hx)
    (LinearMap.mem_ker.mpr hy) ((pencil_iff _ _ _).mp hm).2

def pairCombo (a b : V) : (V × V) →ₗ[ℂ] Pair where
  toFun p := tensorVecQ a p.1 + tensorVecQ b p.2
  map_add' _ _ := by simp only [Prod.fst_add,Prod.snd_add,tensor_add_right]; abel
  map_smul' _ _ := by simp [tensor_scale_right,smul_add]

def sol (h : TwoQuditOp 3) (b a c d : V) : Submodule ℂ (V × V) :=
  (opKerQ h).comap (pairCombo b c) ⊓ (opKerQ h).comap (pairCombo a d)

lemma mem_sol {h : TwoQuditOp 3} {b a c d : V} {p : V × V} :
    p ∈ sol h b a c d ↔
      tensorVecQ b p.1 + tensorVecQ c p.2 ∈ opKerQ h ∧
      tensorVecQ a p.1 + tensorVecQ d p.2 ∈ opKerQ h := Iff.rfl

/-- Attach two last factors to two independent pair generators. -/
def continuePair (M N : Pair) : (V × V) →ₗ[ℂ] QState 3 (Fin 3) where
  toFun v s := M (s 0,s 1) * v.1 (s 2) + N (s 0,s 1) * v.2 (s 2)
  map_add' _ _ := by ext s; simp; ring
  map_smul' _ _ := by ext s; simp; ring

lemma continue_eval (M N : Pair) (v : V × V) (i j k : Fin 3) :
    continuePair M N v ![i,j,k] = M (i,j) * v.1 k + N (i,j) * v.2 k := rfl

lemma continue_unique (M N : Pair) (v : V × V) (ψ : QState 3 (Fin 3))
    (he : ∀ k : Fin 3, firstPair ψ ![k] = v.1 k • M + v.2 k • N) :
    continuePair M N v = ψ := by
  funext t
  have hv : t = Fin.cons (t 0) (Fin.cons (t 1) ![t 2]) := by
    ext i
    fin_cases i <;> rfl
  have hh := congrFun (he (t 2)) (t 0,t 1)
  change ψ (Fin.cons (t 0) (Fin.cons (t 1) ![t 2])) =
    v.1 (t 2) * M (t 0,t 1) + v.2 (t 2) * N (t 0,t 1) at hh
  rw [← hv,mul_comm (v.1 _),mul_comm (v.2 _)] at hh
  exact hh.symm

lemma continue_inj {M N : Pair} (hi : LinearIndependent ℂ ![M,N]) :
    Function.Injective (continuePair M N) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have he (k : Fin 3) : p.1 k = 0 ∧ p.2 k = 0 := by
    apply LinearIndependent.pair_iff.mp hi
    funext q
    change p.1 k * M q + p.2 k * N q = 0
    rw [mul_comm (p.1 k),mul_comm (p.2 k)]
    exact congrFun hp ![q.1,q.2,k]
  exact Prod.ext (funext fun k => (he k).1) (funext fun k => (he k).2)

lemma continue_last {h : TwoQuditOp 3} {x y b a c d : V} {p : V × V}
    (hg : continuePair (tensorVecQ x b + tensorVecQ y a)
      (tensorVecQ x c + tensorVecQ y d) p ∈ GroundSpace1DOpenQ h 3)
    (z : V) :
    ev z x • pairCombo b c p + ev z y • pairCombo a d p ∈ opKerQ h := by
  let ψ := continuePair (tensorVecQ x b + tensorVecQ y a) (tensorVecQ x c + tensorVecQ y d) p
  have he : ev z x • pairCombo b c p + ev z y • pairCombo a d p =
      ∑ i : Fin 3, z i • lastPair ψ ![i] := by
    funext q
    simp only [ev_apply,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have ht : lastPair ψ ![i] q = ψ ![i,q.1,q.2] := by
      apply congrArg ψ
      ext j
      fin_cases j <;> rfl
    rw [ht]
    simp only [ψ,continue_eval,pairCombo,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.add_apply,tensorVecQ]
    ring
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (lastPair_mem hg _)

lemma continue_sol {h : TwoQuditOp 3} {x y b a c d : V} {p : V × V}
    (hi : LinearIndependent ℂ ![x,y])
    (hg : continuePair (tensorVecQ x b + tensorVecQ y a)
      (tensorVecQ x c + tensorVecQ y d) p ∈ GroundSpace1DOpenQ h 3) : p ∈ sol h b a c d := by
  obtain ⟨z,hz,hy⟩ := sep_eval hi
  obtain ⟨w,hw,hx⟩ := sep_eval (pairLI_flip hi)
  have h₁ := continue_last hg z
  have h₂ := continue_last hg w
  rw [hy,zero_smul,add_zero,Submodule.smul_mem_iff _ hz] at h₁
  rw [hx,zero_smul,zero_add,Submodule.smul_mem_iff _ hw] at h₂
  exact ⟨h₁,h₂⟩

lemma D_first_pair {h : TwoQuditOp 3} {z : V} {n : ℕ}
    {Φ : GroundSpace1DOpenQ h (n+2)} (hd : Φ ∈ D h (n+2) z) (t : Fin n → Fin 3) :
    firstPair Φ.val t ∈ pencil h z := by
  rw [pencil_iff]
  exact ⟨firstPair_mem Φ.property _,fun b => LinearMap.mem_ker.mpr
    ((mem_D_iff _ _ _ _).mp hd (Fin.cons b t))⟩

lemma continue_of_D {h : TwoQuditOp 3} {z : V} {M N : Pair}
    (hr : Module.finrank ℂ (pencil h z) = 2) (hi : LinearIndependent ℂ ![M,N])
    (hm : M ∈ pencil h z) (hn : N ∈ pencil h z)
    {Φ : GroundSpace1DOpenQ h 3} (hd : Φ ∈ D h 3 z) :
    ∃ p : V × V, continuePair M N p = Φ.val := by
  choose v w he using (fun i => mix_of_mem hi hr hm hn (D_first_pair hd ![i]))
  exact ⟨(v,w),continue_unique _ _ _ _ he⟩

theorem prolong_le {h : TwoQuditOp 3} {z x y b a c d : V}
    (hr : Module.finrank ℂ (pencil h z) = 2) (hi : LinearIndependent ℂ ![x,y])
    (hm : tensorVecQ x b + tensorVecQ y a ∈ pencil h z)
    (hn : tensorVecQ x c + tensorVecQ y d ∈ pencil h z)
    (hli : LinearIndependent ℂ ![tensorVecQ x b + tensorVecQ y a,
      tensorVecQ x c + tensorVecQ y d]) :
    dim h 3 ≤ Module.finrank ℂ (sol h b a c d) := by
  let M := tensorVecQ x b + tensorVecQ y a
  let N := tensorVecQ x c + tensorVecQ y d
  let g := (GroundSpace1DOpenQ h 3).subtype
  have hs : (D h 3 z).map g ≤ (sol h b a c d).map (continuePair M N) := by
    rintro _ ⟨Φ,hΦ,rfl⟩
    obtain ⟨p,hp⟩ := continue_of_D hr hli hm hn hΦ
    have hg := Φ.property
    rw [← hp] at hg
    exact ⟨p,continue_sol hi hg,hp⟩
  have he := ((D h 3 z).equivMapOfInjective g Subtype.val_injective).finrank_eq
  exact (dim_le _ _ z).trans (he.le.trans ((Submodule.finrank_mono hs).trans
    (Submodule.finrank_map_le _ _)))

lemma tensor_zero_l (x : V) : tensorVecQ 0 x = 0 := by ext i; simp [tensorVecQ]
lemma tensor_zero_r (x : V) : tensorVecQ x 0 = 0 := by ext i; simp [tensorVecQ]

lemma tensor_nontrivial_of_sol {h : TwoQuditOp 3} {b a c d : V} {p : V × V}
    (hp : p ∈ sol h b a c d) (he : ∀ v, tensorVecQ b v ∈ opKerQ h → v = 0)
    (hq : p.2 = 0) : p = 0 := by
  have h₁ := (mem_sol.mp hp).1
  rw [hq,tensor_zero_r,add_zero] at h₁
  exact Prod.ext (he _ h₁) hq


namespace Terminal
variable {h : TwoQuditOp 3} {T : Terminal h} {z : V}

lemma sol_q (T : Terminal h) {c d : V} {p : V × V}
    (hp : p ∈ sol h T.b 0 c d) : tensorVecQ d p.2 ∈ opKerQ h := by
  have ht := (mem_sol.mp hp).2
  rwa [tensor_zero_l,zero_add] at ht

lemma sol_q_ne (T : Terminal h) {c d : V} {p : V × V}
    (hp : p ∈ sol h T.b 0 c d) (hne : p ≠ 0) : p.2 ≠ 0 :=
  fun hh => hne (tensor_nontrivial_of_sol hp (fun _ => T.no_continuation) hh)

lemma sol_le (T : Terminal h) (c d : V) :
    Module.finrank ℂ (sol h T.b 0 c d) ≤ Module.finrank ℂ (succ h d) := by
  let f : sol h T.b 0 c d →ₗ[ℂ] succ h d :=
    { toFun := fun p => ⟨p.val.2,T.sol_q p.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact Subtype.ext (tensor_nontrivial_of_sol p.property
      (fun _ => T.no_continuation) (congrArg Subtype.val hp))
  exact LinearMap.finrank_le_finrank_of_injective hi

/-- The second pencil generator under the hypothesis that d₃ is large. -/
structure Data (T : Terminal h) (z : V) where
  fits : T.Fits z
  y : V
  c : V
  a : V
  na : a ≠ 0
  xy : LinearIndependent ℂ ![T.x,y]
  yzero : ev z y = 0
  second : tensorVecQ T.x c + tensorVecQ y a ∈ pencil h z
  branch : Branches h a
  hs : 2 ≤ Module.finrank ℂ (sol h T.b 0 c a)

lemma data_exists (hz : T.Fits z) (hnz : z ≠ 0) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hd : 2 ≤ dim h 3) : Nonempty (Data T z) := by
  have hr := hz.1.rank hk
  obtain ⟨M,hm,hli⟩ := second_of_two hr.ge (tensor_ne_zero T.nx T.nb)
  obtain ⟨y,hy,hxy⟩ := second_of_two (plane_dim hnz).ge T.nx
  have hy' := LinearMap.mem_ker.mp hy
  obtain ⟨c,a,rfl⟩ := pencil_decomp hnz hxy hz.2 hy' hm
  have ha : a ≠ 0 := by
    intro h0
    rw [h0,tensor_zero_r,add_zero] at hm hli
    have hc : c ∈ succ h T.x := ((pencil_iff _ _ _).mp hm).1
    rw [hz.line] at hc
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hc
    rw [tensor_scale_right] at hli
    have he : r • tensorVecQ T.x T.b + (-1 : ℂ) • r • tensorVecQ T.x T.b = 0 := by
      rw [neg_one_smul,add_neg_cancel]
    exact (by norm_num : (-1 : ℂ) ≠ 0) (LinearIndependent.pair_iff.mp hli _ _ he).2
  have h₁ : tensorVecQ T.x T.b + tensorVecQ y 0 ∈ pencil h z := by
    rw [tensor_zero_r,add_zero]
    exact hz.member
  have h₂ : LinearIndependent ℂ ![tensorVecQ T.x T.b + tensorVecQ y 0,
      tensorVecQ T.x c + tensorVecQ y a] := by rwa [tensor_zero_r,add_zero]
  have hs := hd.trans (prolong_le hr hxy h₁ hm h₂)
  exact ⟨⟨hz,y,c,a,ha,hxy,hy',hm,hs.trans (T.sol_le _ _),hs⟩⟩


lemma Data.xa (D : Data T z) : LinearIndependent ℂ ![T.x,D.a] := by
  apply li_of_ne_ray T.nx D.na
  intro he
  have hle : succ h D.a ≤ succ h T.x :=
    fun _ h => ray_edge ((mem_succ _ _ _).mp h) he.symm rfl
  exact (by decide : ¬ 2 ≤ 1) (D.branch.trans
    ((Submodule.finrank_mono hle).trans (D.fits.1.small T.nx D.fits.2)))

end Terminal

end
end QBranch
end PU2
