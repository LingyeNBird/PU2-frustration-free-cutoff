module

public import PU2.QutritRank3G9ProductPlanes

@[expose] public section


/-!
# Product relation with initial branching at both ends

On a long path through the crossing of X and Y, consider the four
points at distances one and two on either side. Each belongs to one of
three pairwise intersections involving X, Y and the two exit spaces.
The only way the three intersections could hold four different points
is if the two exit spaces coincide. Then the predecessor property puts
two of the points back in a single one of the other intersections.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}


lemma two_sided_path (ha : Starts h 4 w) (hb : Starts (revOp h) 4 w) :
    ∃ p : QBranch.Path h 9, p.v 4 = w := by
  obtain ⟨q,rfl⟩ := ha
  obtain ⟨a,ha,hs,he⟩ := starts_next hb
  obtain ⟨b,hb,hs,hf⟩ := starts_next hs
  obtain ⟨c,hc,hs,hg⟩ := starts_next hs
  obtain ⟨d,hd,_,hh⟩ := starts_next hs
  let p₃ := q.prepend ha ((edge_rev _ _ _).mp he)
  let p₂ := p₃.prepend hb ((edge_rev _ _ _).mp hf)
  let p₁ := p₂.prepend hc ((edge_rev _ _ _).mp hg)
  exact ⟨p₁.prepend hd ((edge_rev _ _ _).mp hh),rfl⟩

variable {Z U : Submodule ℂ V}

lemma meet_bound (hs : Module.finrank ℂ Z ≤ 2) (ht : Module.finrank ℂ U ≤ 2)
    (hne : Z ≠ U) : Bound (fun v => v ∈ Z ∧ v ∈ U) 1 := by
  apply Bound.single
  rintro u v hu hv ⟨hu₁,hu₂⟩ ⟨hv₁,hv₂⟩
  by_contra he
  exact hne (planes_agree hs ht (li_of_ne_ray hu hv he) hu₁ hv₁ hu₂ hv₂)

lemma InitialExit.prev (E : InitialExit h x Z) (K : Initial (revOp h))
    (hv : v ≠ 0) (hs : HasSucc h v) (he : tensorVecQ u v ∈ opKerQ h)
    (hm : v ∈ Z) : ev x u = 0 := by
  obtain ⟨b,hb,hx,hb'⟩ := E.back hm
  have hu : u ∈ pred h v := he
  rw [K.incoming hv hs hb hb'] at hu
  exact LinearMap.mem_ker.mp ((ray_le_iff b (LinearMap.ker (ev x))).mpr
    (LinearMap.mem_ker.mpr hx) hu)

def place (x y : V) (Z U : Submodule ℂ V) (v : V) : Prop :=
  (v ∈ Z ∧ v ∈ LinearMap.ker (ev x)) ∨
  (v ∈ U ∧ v ∈ LinearMap.ker (ev y)) ∨
  (v ∈ Z ∧ v ∈ U)

lemma three_places (P : Factor h x y) (E : InitialExit h x Z)
    (D : InitialExit (revOp h) y U) (hn : Z ≠ U) : Bound (place x y Z U) 3 :=
  (meet_bound E.small (plane_dim P.left).le E.distinct).union
    ((meet_bound D.small (plane_dim P.right).le D.distinct).union
      (meet_bound E.small D.small hn))

lemma middle_place (P : Factor h x y) (E : InitialExit h x Z)
    (D : InitialExit (revOp h) y U) (hu : u ≠ 0) (hw : w ≠ 0)
    (hp : HasPred h u) (hs : HasSucc h w)
    (he : tensorVecQ u v ∈ opKerQ h) (hf : tensorVecQ v w ∈ opKerQ h)
    (ho : ev x v = 0 → ev y v ≠ 0) : place x y Z U v := by
  have hz (hvy : ev y v ≠ 0) : v ∈ Z :=
    E.forward hu ((P.edge he).resolve_right hvy) hp he
  have ht (hvx : ev x v ≠ 0) : v ∈ U :=
    D.forward hw ((P.edge hf).resolve_left hvx) ((hasPred_rev _ _).mpr hs)
      ((edge_rev _ _ _).mpr hf)
  by_cases hx : ev x v = 0
  · exact Or.inl ⟨hz (ho hx),LinearMap.mem_ker.mpr hx⟩
  by_cases hy : ev y v = 0
  · exact Or.inr (Or.inl ⟨ht hx,LinearMap.mem_ker.mpr hy⟩)
  exact Or.inr (Or.inr ⟨hz hy,ht hx⟩)

lemma path_place (F : Nine h) (P : Factor h x y) (E : InitialExit h x Z)
    (D : InitialExit (revOp h) y U) (p : QBranch.Path h 9)
    (hx : ev x (p.v 4) = 0) (hy : ev y (p.v 4) = 0)
    (i : Fin 9) (hi : 2 ≤ i.val) (hj : i.val ≤ 6) (hk : i ≠ 4) :
    place x y Z U (p.v i) := by
  let j : Fin 9 := ⟨i.val-1,by omega⟩
  let k : Fin 9 := ⟨i.val+1,by omega⟩
  have hj' : 0 < j.val := by change 0 < i.val-1; omega
  have hj'' : j.val+1 < 9 := by change i.val-1+1 < 9; omega
  have hk' : k.val+1 < 9 := by change i.val+1+1 < 9; omega
  have he : (⟨j.val+1,hj''⟩ : Fin 9) = i := Fin.ext (by change i.val-1+1 = _; omega)
  have hf := p.edge j hj''
  rw [he] at hf
  apply middle_place P E D (p.nz j) (p.nz k) (path_mid p j hj' hj'').2
    (path_mid p k (by change 0 < i.val+1; omega) hk').1 hf (p.edge i (by omega))
  intro hu hv
  have hm := two_cuts_line (p.nz 4) hx hy (li_of_ne_ray P.left P.right (P.distinct F.cubic)) hu hv
  exact hk ((path_distinct p F.finite).inj (ray_of_mem (p.nz i) hm))

lemma no_passage (F : Nine h) (K : Initial (revOp h)) (P : Factor h x y)
    (E : InitialExit h x Z) (D : InitialExit (revOp h) y U) (p : QBranch.Path h 9)
    (hx : ev x (p.v 4) = 0) (hy : ev y (p.v 4) = 0) : False := by
  let T : Finset (Fin 9) := {2,3,5,6}
  have ht : ∀ i ∈ T, 2 ≤ i.val ∧ i.val ≤ 6 ∧ i ≠ 4 := by decide
  have hl (i : Fin 9) (hi : i ∈ T) : place x y Z U (p.v i) :=
    path_place F P E D p hx hy i (ht i hi).1 (ht i hi).2.1 (ht i hi).2.2
  have hd := path_distinct p F.finite
  by_cases he : Z = U
  · subst U
    have hm (i : Fin 9) (hi : i ∈ T) : p.v i ∈ Z := by
      rcases hl i hi with h₁ | h₂ | h₃
      · exact h₁.1
      · exact h₂.1
      exact h₃.1
    have hp : ev x (p.v 2) = 0 := E.prev K (p.nz 3)
      (path_mid p 3 (by decide) (by decide)).1 (p.edge 2 (by decide)) (hm 3 (by decide))
    have hq : ev x (p.v 5) = 0 := E.prev K (p.nz 6)
      (path_mid p 6 (by decide) (by decide)).1 (p.edge 5 (by decide)) (hm 6 (by decide))
    exact E.distinct (planes_agree E.small (plane_dim P.left).le
      (hd.indep (by decide : (2 : Fin 9) ≠ 5)) (hm 2 (by decide)) (hm 5 (by decide))
      (LinearMap.mem_ker.mpr hp) (LinearMap.mem_ker.mpr hq))
  exact (by decide : ¬ T.card ≤ 3)
    ((three_places P E D he).count T p.v hd.inj.injOn (fun i _ => p.nz i) hl)

/-- All configurations with a product row and branches on both sides
of height zero are excluded at length fourteen. -/
theorem product_initial (F : Nine h) (H : Initial h) (K : Initial (revOp h))
    (hs : ¬NoSucc h) (hp : ¬NoPred h) (P : Factor h x y) : ¬IsFF1DOpenQ h 14 := by
  intro hf
  obtain ⟨w,hw,hx,hy,ha,hb⟩ := two_arms F H K P hf
  obtain ⟨Z,E⟩ := initial_exit P H K hs hw hy ha hb
  obtain ⟨U,D⟩ := initial_exit P.reverse K H (mt (noSucc_rev h).mp hp) hw hx hb ha
  obtain ⟨p,he⟩ := two_sided_path ha hb
  exact no_passage F K P E D p (he.symm ▸ hx) (he.symm ▸ hy)

end
end PU2.QR3.G9
