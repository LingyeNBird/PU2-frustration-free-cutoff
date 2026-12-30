module

public import PU2.QutritRank3MoveAndThmS

@[expose] public section


/-!
# A fixed contraction test for a product relation

For a relation xy, contraction by x maps the restriction at y into itself.
The kernel is the fiber at the intersection of the two planes. If all
branching sources are initial, this fiber follows a unique path. If four
edges are impossible there, the restriction vanishes by degree ten. The
first pair then lies in the square of a plane, so the four-site binary
test applies with ten sites of right context.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

/-- A branch has no incoming edge. -/
def Initial (h : TwoQuditOp 3) :=
  ∀ u, u ≠ 0 → Branches h u → ¬HasPred h u

lemma initial_iff : Initial h ↔ HeightBound h 0 := by
  unfold Initial HeightBound
  constructor
  · intro H s hs hbr he
    exact H s hs hbr ((hasSucc_rev _ _).mp (starts_source he))
  intro H s hs hbr he
  exact H s hs hbr ((starts_one hs).mpr ((hasSucc_rev _ _).mpr he))

lemma Initial.simple (H : Initial h) (hu : u ≠ 0) (hp : HasPred h u) :
    Module.finrank ℂ (succ h u) ≤ 1 :=
  Nat.le_of_not_gt (fun hh => H u hu hh hp)

lemma Initial.next (H : Initial h) (hu : u ≠ 0) (hp : HasPred h u)
    (hv : v ≠ 0) (he : tensorVecQ u v ∈ opKerQ h) :
    succ h u = ray v := line_rank (H.simple hu hp) hv he

lemma Initial.incoming (H : Initial (revOp h)) (hu : u ≠ 0) (hp : HasSucc h u)
    (hv : v ≠ 0) (he : tensorVecQ v u ∈ opKerQ h) :
    pred h u = ray v := by
  rw [← succ_rev]
  exact H.next hu ((hasPred_rev _ _).mpr hp) hv ((edge_rev _ _ _).mpr he)

/-- At a point with an incoming edge the entire fiber is either zero
or one dimensional. In the latter case the path exists. -/
lemma Initial.fiber (H : Initial h) (hu : u ≠ 0) (hp : HasPred h u) (n : ℕ) :
    Module.finrank ℂ (QFront.fiber h (n+1) u) ≤ 1 ∧
    (QFront.fiber h (n+1) u ≠ ⊥ → Starts h n u) := by
  induction n generalizing u with
  | zero => exact ⟨(fiber_one _ hu).le,fun _ => starts_zero hu⟩
  | succ n ih =>
    by_cases he : HasSucc h u
    · obtain ⟨v,hv,he⟩ := he
      obtain ⟨hl,hr⟩ := ih hv ⟨u,hu,he⟩
      have e := fiber_step h n hu (H.next hu hp hv he)
      refine ⟨e.le.trans hl,fun hh => starts_prepend hu he (hr ?_)⟩
      exact Submodule.one_le_finrank_iff.mp (e ▸ Submodule.one_le_finrank_iff.mpr hh)
    rw [fiber_terminal _ hu he,finrank_bot]
    simp

/-- Binary restriction of the first two slots, with arbitrary right
context of length ten. -/
lemma binary_ten (hf : ¬ ∀ L, IsFF1DOpenQ h L) (hx : x ≠ 0)
    (ha : ∀ Φ : GS h 11, cut h 10 x Φ = 0) : ¬ IsFF1DOpenQ h 14 := by
  let X := LinearMap.ker (ev x)
  have hh (Φ : GS h 11) : Φ ∈ restrictFirst h 11 X := by
    rw [restrict_plane,D_succ,LinearMap.mem_ker]
    exact ha _
  have hl : subKernelPQ h 0 10 ≤ opKerQ h ⊓ tensorSubspace X X := by
    apply le_inf (subKernelPQ_le_opKerQ h 0 10)
    rw [subKernelPQ,Submodule.span_le]
    rintro _ ⟨ψ,hψ,p,q,rfl⟩
    let Φ : GS h 12 := ⟨ψ,hψ⟩
    let M : Pair := fun ij => ψ (patch2 0 10 p q ij)
    apply (mem_tensorSubspace_iff_slices X X M).mpr
    constructor
    · intro j
      let Ψ := dropLast h 11 (q 9) Φ
      have he : (fun i => M (i,j)) = letter Ψ.val (Fin.cons j (Fin.init q)) := by
        funext i
        change ψ (patch2 0 10 p q (i,j)) =
          ψ (Fin.snoc (Fin.cons i (Fin.cons j (Fin.init q))) (q 9))
        apply congrArg ψ
        ext k
        fin_cases k <;> rfl
      rw [he]
      exact mem_first.mp (hh Ψ) _
    intro i
    let Ψ : GS h 11 := ⟨QEnd.front ψ i,cons_mem_groundSpace1DOpenQ hψ i⟩
    have he : (fun j => M (i,j)) = letter Ψ.val q := by
      funext j
      change ψ (patch2 0 10 p q (i,j)) = ψ (Fin.cons i (Fin.cons j q))
      apply congrArg ψ
      ext k
      fin_cases k <;> rfl
    rw [he]
    exact mem_first.mp (hh Ψ) _
  exact fun h14 => hf (subKernelPQ_dim_le_two_ff h 0 10
    ((Submodule.finrank_mono hl).trans (binary_kernel_bound hf X (plane_dim hx))) h14)

lemma cut_vanish (hf : ¬ ∀ L, IsFF1DOpenQ h L) (hx : x ≠ 0) (hv : Vanishes h x y)
    (hz : D h 10 y = ⊥) : ¬ IsFF1DOpenQ h 14 := by
  apply binary_ten hf hx
  intro Φ
  have ht := hv.range (by decide : 1 ≤ 10) (LinearMap.mem_range_self (cut h 10 x) Φ)
  rwa [hz,Submodule.mem_bot] at ht

lemma Initial.product_step (H : Initial h) (P : Factor h x y) (F : Nine h)
    (hw : w ≠ 0) (hx : ev x w = 0) (hy : ev y w = 0) (hn : 1 ≤ n) :
    Module.finrank ℂ (D h (n+1) y) ≤ Module.finrank ℂ (D h n y) + 1 := by
  have hi := li_of_ne_ray P.right P.left (P.distinct F.cubic).symm
  have hi' := joint_le_fiber hw hy hx hi h (n+1)
  have h₁ := (Submodule.finrank_mono hi').trans (H.fiber hw (P.pred hy) n).1
  rw [← restricted_rank h n y x]
  exact Nat.add_le_add (Submodule.finrank_mono (P.vanish.image hn)) h₁

lemma Initial.product_four (H : Initial h) (P : Factor h x y) (F : Nine h)
    (hw : w ≠ 0) (hx : ev x w = 0) (hy : ev y w = 0) (hl : IsFF1DOpenQ h 14) :
    Starts h 4 w := by
  by_contra he
  have ht := (H.fiber hw (P.pred hy) 4).2
  have hz := joint_of_fiber hw hy hx (li_of_ne_ray P.right P.left (P.distinct F.cubic).symm)
    (not_not.mp (mt ht he))
  have h₁ := D_one h P.right
  have h₂ := H.product_step P F hw hx hy (by decide : 1 ≤ 1)
  have h₃ := H.product_step P F hw hx hy (by decide : 1 ≤ 2)
  have h₄ := H.product_step P F hw hx hy (by decide : 1 ≤ 3)
  have h₅ := restricted_le P.vanish (by decide : 1 ≤ 4) hz
  simp only [Nat.reduceAdd] at h₂ h₃ h₄ h₅
  exact cut_vanish F.finite P.left P.vanish
    (restricted_bot P.vanish (by decide : 2 ≤ 5) (by decide) hz F.finite (by omega)) hl

/-- A product row in a putative long zero-height counterexample forces
four edges on each side of its distinguished middle point. -/
lemma two_arms (F : Nine h) (H : Initial h) (K : Initial (revOp h)) (P : Factor h x y)
    (hl : IsFF1DOpenQ h 14) :
    ∃ w, w ≠ 0 ∧ ev x w = 0 ∧ ev y w = 0 ∧ Starts h 4 w ∧ Starts (revOp h) 4 w := by
  obtain ⟨w,hw,hx,hy⟩ := common_zero x y
  exact ⟨w,hw,hx,hy,H.product_four P F hw hx hy hl,
    K.product_four P.reverse F.reverse hw hy hx ((isFF1DOpenQ_revOp_iff _ _).mpr hl)⟩

end
end PU2.QR3.G9
