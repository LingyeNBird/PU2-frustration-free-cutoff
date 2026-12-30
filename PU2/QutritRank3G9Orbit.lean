module

public import PU2.QutritRank3G9RankOneHeight
public import PU2.QutritRank3G9Directions

@[expose] public section


/-!
# The binary directions on a long predecessor path

The right factor of a product in the branching pencil is transverse
to the branch in this case. Each predecessor has a binary annihilator
obtained by iterating the inverse change of coordinates. A repeated
annihilator would force an actual repeated vertex, except possibly
at the initial vertex of the path.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {k i j : ℕ}

namespace Chain
variable (C : Chain h a t k)

/-- Number the non-branch vertices from zero, starting next to a. -/
def point (i : ℕ) (hi : i < k) := C.path.v ⟨i+1,by omega⟩

lemma nz (hi : i < k) : C.point i hi ≠ 0 := C.path.nz _

lemma away (hi : i < k) : ray (C.point i hi) ≠ ray a := by
  rw [← congrArg ray C.start]
  exact ne_ray_of_li ((path_distinct C.path C.fan.base.reverse.finite).indep
    (by intro he; have := congrArg Fin.val he; simp at this))

lemma apart (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    ray (C.point i hi) ≠ ray (C.point j hj) :=
  ne_ray_of_li ((path_distinct C.path C.fan.base.reverse.finite).indep (by
    intro he
    have := congrArg Fin.val he
    simp only [Nat.add_right_cancel_iff] at this
    exact hne this))

lemma first_edge (hk : 0 < k) : tensorVecQ (C.point 0 hk) a ∈ opKerQ h := by
  rw [← congrArg (tensorVecQ (C.point 0 hk)) C.start]
  exact (edge_rev _ _ _).mp (C.path.edge 0 (by simp; omega))

lemma edge (hi : i+1 < k) : tensorVecQ (C.point (i+1) hi) (C.point i (by omega)) ∈ opKerQ h :=
  (edge_rev _ _ _).mp (C.path.edge ⟨i+1,by omega⟩ (by simp; omega))

end Chain

namespace Turn

variable (T : Turn h a)

def revLetter (x : V) : ℕ → V
  | 0 => x
  | n+1 => T.σ.symm (revLetter x n)

lemma rev_zero (x : V) : T.revLetter x 0 = x := rfl

lemma rev_succ (x : V) (n : ℕ) : T.σ (T.revLetter x (n+1)) = T.revLetter x n :=
  T.σ.apply_symm_apply _

lemma rev_ne (hx : x ≠ 0) (n : ℕ) : T.revLetter x n ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact fun he => ih (T.σ.symm.map_eq_zero_iff.mp he)

lemma rev_binary (hx : ev x a = 0) (n : ℕ) : ev (T.revLetter x n) a = 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact T.back ih

lemma shift_ray (hn : y ≠ 0) (he : ray x = ray y) : ray (T.σ x) = ray (T.σ y) := by
  obtain ⟨c,hc⟩ := scalar_of_ray he
  apply Eq.symm
  apply ray_of_mem (fun h => hn (T.σ.map_eq_zero_iff.mp h))
  exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← map_smul,hc]⟩

lemma cancel_iterates (hx : x ≠ 0)
    (hr : ray (T.revLetter x (n+i)) = ray (T.revLetter x i)) :
    ray (T.revLetter x n) = ray x := by
  induction i with
  | zero => exact hr
  | succ i ih =>
    have hh := T.shift_ray (T.rev_ne hx _) hr
    rw [← Nat.add_assoc,rev_succ,rev_succ] at hh
    exact ih hh

lemma back_edge (hx : ev x a = 0) (hv : v ≠ 0) (hva : ray v ≠ ray a)
    (hy : ev x v = 0) (he : tensorVecQ u v ∈ opKerQ h) : ev (T.σ.symm x) u = 0 := by
  obtain ⟨y,hyv,hya⟩ := sep_eval (li_of_ne_ray hv T.na hva)
  have hh := (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp he _
    (T.row _ _ (T.back hx) (T.back hya))
  rw [T.σ.apply_symm_apply,T.σ.apply_symm_apply,sub_dotProduct,product_eval,product_eval,hy,
    mul_zero,sub_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right hyv

end Turn

structure Orbit (h : TwoQuditOp 3) (a x z t : V) (k : ℕ) where
  chain : Chain h a t k
  turn : Turn h a
  product : Factor h x z
  binary : ev x a = 0
  off : ev z a ≠ 0
  length : 3 ≤ k

namespace Orbit
variable (O : Orbit h a x z t k)

def q (i : ℕ) := O.turn.revLetter x i

lemma q_ne (i : ℕ) : O.q i ≠ 0 := O.turn.rev_ne O.product.left i
lemma q_bin (i : ℕ) : ev (O.q i) a = 0 := O.turn.rev_binary O.binary i
lemma q_next (i : ℕ) : O.turn.σ (O.q (i+1)) = O.q i := O.turn.rev_succ x i

lemma kills (hi : i < k) : ev (O.q i) (O.chain.point i hi) = 0 := by
  induction i with
  | zero => exact (O.product.edge (O.chain.first_edge hi)).resolve_right O.off
  | succ i ih =>
    exact O.turn.back_edge (O.q_bin i) (O.chain.nz _) (O.chain.away _) (ih (by omega))
      (O.chain.edge hi)

lemma on_first (hi : i < k) :
    ev x (O.chain.point i hi) = 0 ↔ ray (O.q i) = ray x := by
  constructor
  · intro he
    by_contra hh
    have D : Duo a (O.q i) x := ⟨O.turn.na,O.q_bin i,O.binary,
      li_of_ne_ray (O.q_ne i) O.product.left hh⟩
    exact D.other (O.chain.nz _) (O.chain.away _) (O.kills hi) he
  intro he
  rw [ev_comm]
  exact LinearMap.mem_ker.mp (ray_transfer (S := LinearMap.ker (ev (O.chain.point i hi)))
    he (LinearMap.mem_ker.mpr ((ev_comm _ _).trans (O.kills hi))))

lemma not_fixed : ray (O.q 1) ≠ ray x := by
  intro he
  have hk := O.length
  have ht : ray (O.q 2) = ray x := by
    have he' : ray (O.turn.σ.symm (O.q 1)) = ray (O.turn.σ.symm x) := by
      obtain ⟨c,hc⟩ := scalar_of_ray he
      apply Eq.symm
      apply ray_of_mem (fun h => O.product.left (O.turn.σ.symm.map_eq_zero_iff.mp h))
      exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← map_smul,hc]⟩
    exact he'.trans he
  have h₁ := (O.on_first (by omega : 1 < k)).mpr he
  have h₂ := (O.on_first (by omega : 2 < k)).mpr ht
  have h₀ := (O.on_first (by omega : 0 < k)).mpr rfl
  exact O.chain.apart (by omega : 1 < k) (by omega : 0 < k) (by decide)
    (exit_coincide O.chain.fan O.product.left O.binary (O.chain.nz _) (O.chain.nz _)
      (O.chain.nz _) (O.chain.away _) (O.chain.away _) h₂ h₁ h₀
      (O.chain.edge (by omega)) (O.chain.edge (by omega)))

lemma transverse (hi : i+1 < k) (he : ray (O.q i) = ray x) :
    ev z (O.chain.point i (by omega)) = 0 := by
  apply (O.product.edge (O.chain.edge hi)).resolve_left
  intro hx
  have ht := (O.on_first hi).mp hx
  rw [add_comm] at ht
  exact O.not_fixed (O.turn.cancel_iterates (n := 1) (i := i) O.product.left (ht.trans he.symm))

lemma no_repeat (hn : 0 < n) (hk : n+1 < k) : ray (O.q n) ≠ ray x := by
  intro he
  have hz := O.transverse hk he
  have hz' := O.transverse (by omega : 0+1 < k) rfl
  have hi := li_of_not_smul O.product.left (y := z) (by
    intro c hc
    apply O.off
    rw [← hc,ev_comm,map_smul,ev_comm,O.binary,smul_zero])
  have hx := (O.on_first (by omega : n < k)).mpr he
  have hx' := (O.on_first (by omega : 0 < k)).mpr rfl
  exact O.chain.apart (by omega : n < k) (by omega : 0 < k) hn.ne'
    (ray_of_mem (O.chain.nz _) (two_cuts_line (O.chain.nz _) hx' hz' hi hx hz))

lemma apart (hne : i < j) (hk : j-i+1 < k) : ray (O.q j) ≠ ray (O.q i) := by
  intro he
  apply O.no_repeat (by omega : 0 < j-i) hk
  apply O.turn.cancel_iterates (i := i) O.product.left
  rwa [Nat.sub_add_cancel hne.le]

lemma in_plane (hi : i+2 < k) : ev z (O.chain.point i (by omega)) = 0 :=
  (O.product.edge (O.chain.edge (by omega : i+1 < k))).resolve_left
    (fun he => O.no_repeat (Nat.succ_pos _) hi ((O.on_first _).mp he))

include O in
theorem height : k ≤ 5 := by
  by_contra! hk
  apply no_binary_four O.chain.fan.base.reverse O.product.right (O.chain.path.window 1 4 (by omega))
  intro i
  have he := O.in_plane (by omega : i.val+2 < k)
  change ev z (O.chain.path.v ⟨1+i.val,by omega⟩) = 0
  rwa [show (⟨1+i.val,by omega⟩ : Fin (k+1)) = ⟨i.val+1,by omega⟩ from
    Fin.ext (Nat.add_comm _ _)]

end Orbit

end
end PU2.QR3.G9
