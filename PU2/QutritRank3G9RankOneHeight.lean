module

public import PU2.QutritRank3G9RankOne

@[expose] public section


/-!
# Short predecessor paths for a binary product

The first two predecessors cannot both lie in the plane of the right
factor. From the third predecessor on, the path is in the plane of
the left factor. Two successive targets there must coincide by the
exit-plane lemma.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

lemma pair_test {M : Pair} (hm : M ∈ opKerQ h) :
    ∃ φ : Module.Dual ℂ (Word h), ∀ x y, φ (symb h x * symb h y) = val₂ M x y := by
  rw [← asPair_range] at hm
  obtain ⟨Φ,rfl⟩ := hm
  refine ⟨pairing Φ,fun x y => ?_⟩
  have he := coeff_pair (singleton h 2 Φ) 0 ![] x y
  have ht : firstPair Φ.val (![] : Fin 0 → Fin 3) = asPair h Φ := by
    funext p
    change Φ.val (Fin.cons p.1 (Fin.cons p.2 ![])) = Φ.val ![p.1,p.2]
    apply congrArg Φ.val
    funext i
    fin_cases i <;> rfl
  rw [singleton_at,ht] at he
  exact he

lemma Duo.other (D : Duo a x y) (hu : u ≠ 0) (hr : ray u ≠ ray a) (hx : ev x u = 0) :
    ev y u ≠ 0 := fun hy => hr (ray_of_mem hu (D.collapse hx hy))

lemma product_return (D : Duo a x y) (P : Factor h x y) (F : Nine h)
    (hz : ev z a ≠ 0) (he : symb h y * symb h z ∈ S h a 2)
    (hu : u ≠ 0) (hv : v ≠ 0) (hua : ray u ≠ ray a) (hva : ray v ≠ ray a)
    (hv' : ev y v = 0) (hk : tensorVecQ u v ∈ opKerQ h) : ev y u ≠ 0 := by
  intro hy
  obtain ⟨w,_,c,hc,hh⟩ := rank_one_rule D P F hz he
  obtain ⟨φ,hφ⟩ := pair_test hk
  have ht := congrArg φ hh
  rw [pow_two,hφ,map_smul,hφ,val₂_tensor,val₂_tensor,hy,zero_mul,smul_eq_mul] at ht
  exact mul_ne_zero hc (mul_ne_zero (D.flip.other hu hua hy) (D.flip.other hv hva hv')) ht.symm

lemma exit_coincide (A : Fan h a) (hx : x ≠ 0) (ha : ev x a = 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hua : ray u ≠ ray a) (hva : ray v ≠ ray a)
    (hu' : ev x u = 0) (hv' : ev x v = 0) (hw' : ev x w = 0)
    (h₁ : tensorVecQ u v ∈ opKerQ h) (h₂ : tensorVecQ v w ∈ opKerQ h) :
    ray v = ray w := by
  obtain ⟨Z,E⟩ := exitPlane A.base hx A.nz A.rank.ge ha
  by_contra hd
  exact E.distinct (planes_agree E.small (plane_dim hx).le (li_of_ne_ray hv hw hd)
    (E.forward hu hu' hua h₁) (E.forward hv hv' hva h₂)
    (LinearMap.mem_ker.mpr hv') (LinearMap.mem_ker.mpr hw'))

lemma Fan.rank_one_second (A : Fan h a) (D : Duo a x y) (P : Factor h x y) (F : Nine h)
    {p : QBranch.Path (revOp h) (n+3)} (ha : p.v 0 = a) :
    ev y (p.v 2) ≠ 0 := by
  have hd := path_distinct p A.base.reverse.finite
  have h₁ : ray (p.v 1) ≠ ray a := by
    rw [← ha]
    exact ne_ray_of_li (hd.indep (by simp))
  have h₂ : ray (p.v 2) ≠ ray a := by
    rw [← ha]
    exact ne_ray_of_li (hd.indep (by
      intro h
      have hh := congrArg Fin.val h
      change 2 = 0 at hh
      omega))
  have he : tensorVecQ (p.v 2) (p.v 1) ∈ opKerQ h :=
    (edge_rev _ _ _).mp (p.edge 1 (by simp))
  by_cases hy : ev y (p.v 1) = 0
  · obtain ⟨z,_,hz⟩ := A.eqn
    have hza : ev z a ≠ 0 := fun hh => no_loop A.base.finite A.nz
      (by rwa [← mem_succ,hz,LinearMap.mem_ker])
    have hb : symb h y * symb h z ∈ S h a 2 := by
      rw [S_head,S_one]
      apply A.pair_reduce hz hza
      have hp : pred h a = ray (p.v 1) := by
        have hh := A.chain p ha 0 (by simp)
        rw [ha] at hh
        exact hh
      rw [hp]
      intro w hw
      exact LinearMap.mem_ker.mp ((ray_le_iff _ (LinearMap.ker (ev y))).mpr
        (LinearMap.mem_ker.mpr hy) hw)
    exact product_return D P F hza hb (p.nz _) (p.nz _) h₂ h₁ hy he
  exact D.other (p.nz _) h₂ ((P.edge he).resolve_right hy)

theorem Fan.rank_one_height (A : Fan h a) (D : Duo a x y) (P : Factor h x y) (F : Nine h) :
    ¬ Starts (revOp h) 5 a := by
  rintro ⟨p,ha⟩
  have hd := path_distinct p A.base.reverse.finite
  have off (i : Fin 6) (hi : i ≠ 0) : ray (p.v i) ≠ ray a := by
    rw [← ha]
    exact ne_ray_of_li (hd.indep hi)
  have h₂ : ev y (p.v 2) ≠ 0 := A.rank_one_second (n := 3) D P F (p := p) ha
  have h₃ : ev x (p.v 3) = 0 :=
    (P.edge ((edge_rev _ _ _).mp (p.edge 2 (by decide)))).resolve_right h₂
  have h₄ : ev x (p.v 4) = 0 :=
    (P.edge ((edge_rev _ _ _).mp (p.edge 3 (by decide)))).resolve_right
      (D.other (p.nz _) (off 3 (by decide)) h₃)
  have h₅ : ev x (p.v 5) = 0 :=
    (P.edge ((edge_rev _ _ _).mp (p.edge 4 (by decide)))).resolve_right
      (D.other (p.nz _) (off 4 (by decide)) h₄)
  exact ne_ray_of_li (hd.indep (by decide : (4 : Fin 6) ≠ 3)) (exit_coincide A D.nx D.first
    (p.nz 5) (p.nz 4) (p.nz 3) (off _ (by decide)) (off _ (by decide)) h₅ h₄ h₃
    ((edge_rev _ _ _).mp (p.edge 4 (by decide))) ((edge_rev _ _ _).mp (p.edge 3 (by decide))))

end
end PU2.QR3.G9
