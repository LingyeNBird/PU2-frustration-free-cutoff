module

public import PU2.QutritRank3G9Normal

@[expose] public section


/-!
# Successive contractions of the binary kernel

The i-th layer is the image of the invisible tensors under i initial
z contractions. Expressing it by linear functionals on the word algebra
keeps the ambient length out of the maps. Every positive layer up to
the end of the path contains the entire successor-plane restriction.
The next layer is zero by the normal form and right closure.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {k : ℕ}

lemma observed_eq {Φ Ψ : GS h n}
    (hh : ∀ B ∈ full h n, observe h n B Φ = observe h n B Ψ) : Φ = Ψ := by
  rw [← sub_eq_zero]
  apply observed_zero
  intro B hb
  rw [map_sub,hh B hb,sub_self]

def binaryTest (h : TwoQuditOp 3) (a : V) (n : ℕ) :
    GS h n →ₗ[ℂ] Module.Dual ℂ ↥(S h a n) where
  toFun Φ := (pairing Φ).comp (S h a n).subtype
  map_add' Φ Ψ := LinearMap.ext fun A => map_add (observe h n A.val) Φ Ψ
  map_smul' c Φ := LinearMap.ext fun A => map_smul (observe h n A.val) c Φ

theorem hidden_rank (h : TwoQuditOp 3) (a : V) (n : ℕ) :
    size h a n + Module.finrank ℂ (hidden h a n) = hilb h n := by
  have hr : Function.Surjective (binaryTest h a n) := by
    intro f
    obtain ⟨φ,hφ⟩ := f.exists_extend
    refine ⟨realize h φ n,LinearMap.ext fun A => ?_⟩
    exact (observe_realize (S_le h a n A.property) φ).trans (LinearMap.congr_fun hφ A)
  have hk : LinearMap.ker (binaryTest h a n) = hidden h a n := by
    ext Φ
    rw [LinearMap.mem_ker]
    exact ⟨fun he A ha => LinearMap.congr_fun he ⟨A,ha⟩,
      fun he => LinearMap.ext fun A => he A.val A.property⟩
  have hh := LinearMap.finrank_range_add_finrank_ker (binaryTest h a n)
  rw [hk,LinearMap.range_eq_top.mpr hr,finrank_top,Subspace.dual_finrank_eq] at hh
  exact hh

def sectionAt (h : TwoQuditOp 3) (z : V) (i m : ℕ) :
    Module.Dual ℂ (Word h) →ₗ[ℂ] GS h m where
  toFun φ := realize h (afterLeft φ (symb h z ^ i)) m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma section_eval (z : V) (i : ℕ) (φ : Module.Dual ℂ (Word h))
    {B : Word h} (hb : B ∈ full h m) :
    observe h m B (sectionAt h z i m φ) = φ (symb h z ^ i * B) :=
  observe_realize hb _

def layer (h : TwoQuditOp 3) (a z : V) (i m : ℕ) : Submodule ℂ (GS h m) :=
  (S h a (m+i)).dualAnnihilator.map (sectionAt h z i m)

lemma section_base (z : V) (Φ : GS h m) : sectionAt h z 0 m (pairing Φ) = Φ := by
  apply observed_eq
  intro B hb
  rw [section_eval _ _ _ hb,pow_zero,one_mul]
  rfl

lemma section_down (z : V) (i : ℕ) (φ : Module.Dual ℂ (Word h)) :
    cut h m z (sectionAt h z i (m+1) φ) = sectionAt h z (i+1) m φ := by
  apply observed_eq
  intro B hb
  have he : symb h z * B ∈ full h (m+1) := by
    rw [full_head]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hb
  rw [← observe_left hb,section_eval _ _ _ he,section_eval _ _ _ hb,pow_succ,mul_assoc]

lemma section_up (z : V) (i : ℕ) (Φ : GS h (m+i+1)) :
    sectionAt h z (i+1) m (pairing Φ) = sectionAt h z i m (pairing (cut h (m+i) z Φ)) := by
  apply observed_eq
  intro B hb
  rw [section_eval _ _ _ hb,section_eval _ _ _ hb,pow_succ',mul_assoc]
  have he : symb h z ^ i * B ∈ full h (m+i) := by
    rw [Nat.add_comm]
    exact full_mul (full_pow _ _ _) hb
  exact observe_left he _ _

lemma layer_zero (h : TwoQuditOp 3) (a z : V) (m : ℕ) : layer h a z 0 m = hidden h a m := by
  apply le_antisymm
  · rintro _ ⟨φ,hφ,rfl⟩ B hb
    rw [section_eval _ _ _ (S_le _ _ _ hb),pow_zero,one_mul]
    exact (Submodule.mem_dualAnnihilator _).mp hφ _ hb
  intro Φ hΦ
  exact ⟨pairing Φ,(Submodule.mem_dualAnnihilator _).mpr hΦ,section_base _ _⟩

lemma layer_map (h : TwoQuditOp 3) (a z : V) (i m : ℕ) :
    (layer h a z i (m+1)).map (cut h m z) = layer h a z (i+1) m := by
  rw [layer,layer,← Submodule.map_comp,show m+1+i = m+(i+1) by omega]
  exact congrArg (fun f => (S h a (m+(i+1))).dualAnnihilator.map f)
    (LinearMap.ext fun φ => section_down z i φ)

lemma insert_site (hv : ev z v ≠ 0) {Φ : GS h n}
    (hs : Φ ∈ restrictFirst h n (succ h v)) (hh : v = a ∨ Φ ∈ hidden h a n) :
    ∃ Ψ : GS h (n+1), Ψ ∈ fiber h (n+1) v ∧ Ψ ∈ hidden h a (n+1) ∧
      cut h n z Ψ = Φ := by
  have hm : prepend v Φ.val ∈ GroundSpace1DOpenQ h (n+1) := by
    cases n with
    | zero => exact fun _ h => by omega
    | succ n => exact prepend_mem hs
  let W : GS h (n+1) := ⟨_,hm⟩
  have cutW (x : V) : cut h n x W = ev x v • Φ := by
    apply Subtype.ext
    funext s
    rw [cut_apply]
    change ∑ i, x i * prepend v Φ.val (Fin.cons i s) = ev x v * Φ.val s
    simp only [prepend_cons,← mul_assoc,← Finset.sum_mul]
    rfl
  have hw : W ∈ fiber h (n+1) v := by
    apply fiber_mem.mpr
    intro s
    exact ⟨Φ.val s,funext fun i => (mul_comm _ _).trans (prepend_cons _ _ _ _).symm⟩
  have hi : W ∈ hidden h a (n+1) := by
    change S h a (n+1) ≤ LinearMap.ker (pairing W)
    rw [S_head,Submodule.mul_le]
    intro X hX Y hY
    obtain ⟨x,hx,rfl⟩ := from_letters hX
    rw [LinearMap.mem_ker]
    change observe h (n+1) (symb h x * Y) W = 0
    rw [observe_left (S_le _ _ _ hY),cutW,map_smul]
    rcases hh with rfl|hi
    · rw [hx,zero_smul]
    rw [hi _ hY,smul_zero]
  exact ⟨(ev z v)⁻¹ • W,Submodule.smul_mem _ _ hw,Submodule.smul_mem _ _ hi,
    by rw [map_smul,cutW,inv_smul_smul₀ hv]⟩

namespace Chain
variable (C : Chain h a z k)

lemma extend (i : Fin (k+1)) {Φ : GS h m} (hΦ : Φ ∈ D h m z) :
    ∃ Ψ : GS h (m+i.val+1), Ψ ∈ fiber h _ (C.path.v i) ∧ Ψ ∈ hidden h a _ ∧
      sectionAt h z (i.val+1) m (pairing Ψ) = Φ := by
  induction i using Fin.induction with
  | zero =>
    have hm : Φ ∈ restrictFirst h m (succ h (C.path.v 0)) := by
      rwa [C.start,C.plane,restrict_plane]
    obtain ⟨Ψ,h₁,h₂,h₃⟩ := insert_site (C.outside 0) hm (Or.inl C.start)
    exact ⟨Ψ,h₁,h₂,(section_up (m := m) z 0 Ψ).trans ((section_base z _).trans h₃)⟩
  | succ i ih =>
    obtain ⟨Ψ,h₁,h₂,h₃⟩ := ih
    have he : C.path.v i.castSucc ∈ succ h (C.path.v i.succ) :=
      (edge_rev _ _ _).mp (C.path.edge i.castSucc (by simp))
    have hm := restrict_mono ((ray_le_iff _ _).mpr he) _ h₁
    obtain ⟨W,hw,hb,hc⟩ := insert_site (C.outside i.succ) hm (Or.inr h₂)
    exact ⟨W,hw,hb,(section_up (m := m) z (i.castSucc.val+1) W).trans ((congrArg (fun T => sectionAt h z (i.castSucc.val+1) m (pairing T)) hc).trans h₃)⟩

include C in
theorem lower (hi : n ≤ k) : D h m z ≤ layer h a z (n+1) m := by
  intro Φ hΦ
  obtain ⟨Ψ,_,hh,he⟩ := C.extend ⟨n,by omega⟩ hΦ
  exact ⟨pairing Ψ,(Submodule.mem_dualAnnihilator _).mpr hh,he⟩

include C in
theorem power_right (m : ℕ) {B : Word h} (hb : B ∈ full h m) :
    symb h z ^ (k+2) * B ∈ S h a (m+(k+2)) := by
  induction m generalizing B with
  | zero =>
    rw [full,pow_zero,Submodule.one_eq_span,Submodule.mem_span_singleton] at hb
    obtain ⟨c,rfl⟩ := hb
    rw [Nat.zero_add,mul_smul_comm,mul_one,pow_succ']
    exact Submodule.smul_mem _ _ (C.past (by omega) z)
  | succ m ih =>
    rw [full_next] at hb
    refine Submodule.mul_induction_on (C := fun B =>
      symb h z ^ (k+2) * B ∈ S h a (m+1+(k+2))) hb ?_ ?_
    · intro X hX Y hY
      rw [← mul_assoc,show m+1+(k+2) = m+(k+2)+1 by omega,← C.fan.right_closed C.stops (by omega)]
      exact Submodule.mul_mem_mul (ih hX) hY
    intro X Y hX hY
    rw [mul_add]
    exact Submodule.add_mem _ hX hY

include C in
theorem last_layer (m : ℕ) : layer h a z (k+2) m = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨φ,hφ,rfl⟩
  apply observed_zero
  intro B hb
  rw [section_eval _ _ _ hb]
  exact (Submodule.mem_dualAnnihilator _).mp hφ _ (C.power_right m hb)

end Chain

end
end PU2.QR3.G9
