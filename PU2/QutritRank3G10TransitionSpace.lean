module

public import PU2.QutritRank3MoveAndThmS

@[expose] public section


/-!
# Linear algebra of one-site transitions

A transition acts on the column state by each last-letter slice.
Detection means joint injectivity. Activity means the slices span
the preceding state. Both properties are invariant under basis
changes, and duality exchanges them. A column on a single physical
ray propagates one step backwards under predecessor uniqueness.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
open Module

omit [FiniteDimensional ℂ E] in
lemma distinct_left {a b : E} (hi : LinearIndependent ℂ ![a,b]) : a ≠ 0 :=
  fun h₀ => hi.ne_zero 0 h₀

omit [FiniteDimensional ℂ E] in
lemma distinct_right {a b : E} (hi : LinearIndependent ℂ ![a,b]) : b ≠ 0 :=
  fun h₀ => hi.ne_zero 1 h₀

omit [FiniteDimensional ℂ E] in
lemma two_duals {a b : E} (hi : LinearIndependent ℂ ![a,b]) :
    ∃ f g : Dual ℂ E, f a = 1 ∧ f b = 0 ∧ g a = 0 ∧ g b = 1 := by
  obtain ⟨T,hT⟩ := (mix a b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (mix_injective hi))
  have ha : T a = (1,0) := by simpa [mix] using DFunLike.congr_fun hT (1,0)
  have hb : T b = (0,1) := by simpa [mix] using DFunLike.congr_fun hT (0,1)
  exact ⟨(LinearMap.fst ℂ ℂ ℂ).comp T,(LinearMap.snd ℂ ℂ ℂ).comp T,
    congrArg Prod.fst ha,congrArg Prod.fst hb,congrArg Prod.snd ha,congrArg Prod.snd hb⟩

lemma unit_dual {a : E} (ha : a ≠ 0) : ∃ f : Dual ℂ E, f a = 1 := by
  obtain ⟨g,hg⟩ := functional_ne ha
  exact ⟨(g a)⁻¹ • g,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hg]⟩

lemma dual_detect {a b : E} (he : ∀ f : Dual ℂ E, f a = f b) : a = b := by
  by_contra hn
  obtain ⟨f,hf⟩ := functional_ne (sub_ne_zero.mpr hn)
  exact hf (by rw [map_sub,he,sub_self])

omit [FiniteDimensional ℂ E] in
lemma dual_sep {a b : E} (ha : a ≠ 0) (hb : b ∉ Submodule.span ℂ {a}) :
    ∃ f : Dual ℂ E, f a = 0 ∧ f b = 1 := by
  obtain ⟨_,f,_,_,he,hh⟩ := two_duals (pair_of_outside ha hb)
  exact ⟨f,he,hh⟩

structure Duo (E : Type) [AddCommGroup E] [Module ℂ E] where
  a : E
  b : E
  f : Dual ℂ E
  g : Dual ℂ E
  fa : f a = 1
  fb : f b = 0
  ga : g a = 0
  gb : g b = 1
  expand : ∀ v, f v • a + g v • b = v

namespace Duo

lemma of_pair (hr : finrank ℂ E = 2) {a b : E} (hi : LinearIndependent ℂ ![a,b]) :
    ∃ D : Duo E, D.a = a ∧ D.b = b := by
  obtain ⟨f,g,ha,hb,ha',hb'⟩ := two_duals hi
  refine ⟨⟨a,b,f,g,ha,hb,ha',hb',?_⟩,rfl,rfl⟩
  intro v
  obtain ⟨r,s,rfl⟩ := mix_of_mem hi (show finrank ℂ ↥(⊤ : Submodule ℂ E) = 2 by
    rw [finrank_top,hr]) (Submodule.mem_top) (Submodule.mem_top) (show v ∈ (⊤ : Submodule ℂ E) from Submodule.mem_top)
  simp only [map_add,map_smul,ha,hb,ha',hb',smul_eq_mul,mul_one,mul_zero,add_zero,zero_add]

lemma of_first (hr : finrank ℂ E = 2) {a : E} (ha : a ≠ 0) :
    ∃ D : Duo E, D.a = a := by
  obtain ⟨b,_,hi⟩ := second_of_two (S := ⊤) (by rw [finrank_top,hr]) ha
  obtain ⟨D,hD,_⟩ := of_pair hr hi
  exact ⟨D,hD⟩

lemma exists_of_rank (hr : finrank ℂ E = 2) : Nonempty (Duo E) := by
  obtain ⟨_,_,_,_,hi⟩ := two_of_rank (S := (⊤ : Submodule ℂ E)) (by rw [finrank_top,hr])
  obtain ⟨D,_⟩ := of_pair hr hi
  exact ⟨D⟩

omit [FiniteDimensional ℂ E] in
lemma li (D : Duo E) : LinearIndependent ℂ ![D.a,D.b] := by
  apply LinearIndependent.pair_iff.mpr
  intro r s he
  constructor
  · simpa [D.fa,D.fb] using congrArg D.f he
  · simpa [D.ga,D.gb] using congrArg D.g he

omit [FiniteDimensional ℂ E] in
lemma na (D : Duo E) : D.a ≠ 0 := distinct_left D.li
omit [FiniteDimensional ℂ E] in
lemma nb (D : Duo E) : D.b ≠ 0 := distinct_right D.li

omit [FiniteDimensional ℂ E] in
lemma ext (D : Duo E) {r s : E} (hf : D.f r = D.f s) (hg : D.g r = D.g s) : r = s := by
  calc
    _ = _ := (D.expand r).symm
    _ = s := by rw [hf,hg,D.expand]

end Duo

structure Band (E F : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] where
  s : Fin 3 → F →ₗ[ℂ] E

namespace Band
variable {P : Band E F} {Q : Band F G}


def Detect (P : Band E F) : Prop := ∀ b, (∀ i, P.s i b = 0) → b = 0

def Active (P : Band E F) : Prop :=
  ∀ f : Dual ℂ E, (∀ i b, f (P.s i b) = 0) → f = 0

def Join (h : TwoQuditOp 3) (P : Band E F) (Q : Band F G) : Prop :=
  ∀ (f : Dual ℂ E) (c : G), (fun p => f (P.s p.1 (Q.s p.2 c))) ∈ opKerQ h

def col (P : Band E F) (f : Dual ℂ E) : F →ₗ[ℂ] V where
  toFun b i := f (P.s i b)
  map_add' a b := by ext i; simp
  map_smul' c a := by ext i; simp

def row (P : Band E F) (b : F) : Dual ℂ E →ₗ[ℂ] V where
  toFun f := P.col f b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def eval (P : Band E F) (r : V) : F →ₗ[ℂ] E := ∑ i, r i • P.s i

def flip (P : Band E F) : Band (Dual ℂ F) (Dual ℂ E) :=
  ⟨fun i => (P.s i).dualMap⟩

def Pure (P : Band E F) (b : F) (v : V) (a : E) : Prop :=
  a ≠ 0 ∧ v ≠ 0 ∧ ∀ i, P.s i b = v i • a

def Thin (P : Band E F) : Prop := ∃ b v a, P.Pure b v a

def RegularAt (P : Band E F) (h : TwoQuditOp 3) : Prop :=
  ∀ b v a, P.Pure b v a → finrank ℂ (succ h v) ≤ 1

variable {a : E} {b : F} {c : G}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma col_eval (P : Band E F) (f : Dual ℂ E) (b : F) (r : V) :
    f (P.eval r b) = ev r (P.col f b) := by
  rw [eval,LinearMap.sum_apply,map_sum,ev_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [LinearMap.smul_apply,map_smul]; rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Pure.col_eq (H : P.Pure b v a) (f : Dual ℂ E) : P.col f b = f a • v := by
  funext i
  change f (P.s i b) = f a * v i
  rw [H.2.2,map_smul,smul_eq_mul,mul_comm]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Pure.eval_eq (H : P.Pure b v a) (r : V) : P.eval r b = ev r v • a := by
  rw [eval,LinearMap.sum_apply,ev_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => by rw [LinearMap.smul_apply,H.2.2,smul_smul]

omit [FiniteDimensional ℂ F] in
lemma Pure.nz (H : P.Pure b v a) : b ≠ 0 := by
  obtain ⟨f,hf⟩ := unit_dual H.1
  intro he
  have hh := H.col_eq f
  rw [he,map_zero,hf,one_smul] at hh
  exact H.2.1 hh.symm

omit [FiniteDimensional ℂ F] in
lemma Detect.some (H : P.Detect) (hb : b ≠ 0) : ∃ f, P.col f b ≠ 0 := by
  by_contra! he
  apply hb
  apply H
  intro i
  exact dual_detect fun f => (congrFun (he f) i).trans (map_zero f).symm

omit [FiniteDimensional ℂ F] in
lemma Detect.pure_of_ray (H : P.Detect) (hb : b ≠ 0) (hv : v ≠ 0)
    (he : ∀ f, P.col f b ∈ ray v) : ∃ a, P.Pure b v a := by
  obtain ⟨r,hr⟩ := ev_surjective hv 1
  let a := P.eval r b
  have hh (i : Fin 3) : P.s i b = v i • a := by
    apply dual_detect
    intro f
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (he f)
    change P.col f b i = f (v i • P.eval r b)
    rw [map_smul,col_eval,← hk,map_smul,ev_comm r v,hr]
    simp [mul_comm]
  refine ⟨a,?_,hv,hh⟩
  exact fun ha => hb (H _ (fun i => by rw [hh,ha,smul_zero]))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Active.flip_detect (H : P.Active) : P.flip.Detect := by
  intro f hf
  exact H f fun i b => DFunLike.congr_fun (hf i) b

lemma Detect.flip_active (H : P.Detect) : P.flip.Active := by
  intro f hf
  obtain ⟨b,rfl⟩ := (evalEquiv ℂ F).surjective f
  have hh : b = 0 := H _ fun i => dual_detect fun g => (hf i g).trans (map_zero g).symm
  rw [hh,map_zero]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma Join.flip_join (H : Join h P Q) : Join (revOp h) Q.flip P.flip := by
  intro f g
  obtain ⟨c,rfl⟩ := (evalEquiv ℂ G).surjective f
  rw [mem_opKerQ_revOp_iff]
  exact H g c

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma Join.pair (H : Join h P Q) (D : Duo F) (f : Dual ℂ E) (c : G) :
    tensorVecQ (P.col f D.a) (Q.col D.f c) + tensorVecQ (P.col f D.b) (Q.col D.g c) ∈ opKerQ h := by
  have he : tensorVecQ (P.col f D.a) (Q.col D.f c) + tensorVecQ (P.col f D.b) (Q.col D.g c) =
      fun p => f (P.s p.1 (Q.s p.2 c)) := by
    funext p
    have ht := congrArg (fun u => f (P.s p.1 u)) (D.expand (Q.s p.2 c))
    simp only [map_add,map_smul,smul_eq_mul] at ht
    rw [← ht]
    simp only [Pi.add_apply,tensorVecQ,col,LinearMap.coe_mk,AddHom.coe_mk]
    ring
  exact he ▸ H f c

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
lemma Join.edge (H : Join h P Q) (hc : Q.Pure c v b) (f : Dual ℂ E) :
    tensorVecQ (P.col f b) v ∈ opKerQ h := by
  have he : tensorVecQ (P.col f b) v = fun p => f (P.s p.1 (Q.s p.2 c)) := by
    funext p
    rw [hc.2.2,map_smul,map_smul,smul_eq_mul,mul_comm]
    rfl
  exact he ▸ H f c

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
theorem propagate (H : Join h P Q) (hp : NoPred h) (hd : P.Detect)
    (hc : Q.Pure c v b) : ∃ u a, P.Pure b u a ∧ tensorVecQ u v ∈ opKerQ h := by
  obtain ⟨f,hf⟩ := hd.some hc.1
  have hr := line_rank (hp _ hc.2.1) hf (H.edge hc f)
  obtain ⟨a,ha⟩ := hd.pure_of_ray hc.1 hf (fun g => by rw [ray,← hr]; exact H.edge hc g)
  exact ⟨_,a,ha,H.edge hc f⟩

end Band

end
end G10
end QR3
end PU2
