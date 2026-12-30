module

public import PU2.QutritRank3Determinants

@[expose] public section


/-!
# Paths in the presence of a relation of product type

In the nine stratum with unique predecessors, at most three binary
directions for the second factor are sources, and at most three binary
directions for the first factor are targets. This rules out ten-site
paths. For a path ending at a branch the target cubic has the branch
plane as a known line. Removing it improves the target count by one.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {a b : V}

/-- A direction a with a plane of successors given by z. -/
structure Branch (h : TwoQuditOp 3) (a z : V) : Prop where
  base : FinCase h
  hp : NoPred h
  na : a ≠ 0
  nz : z ≠ 0
  plane : succ h a = LinearMap.ker (ev z)

lemma FinCase.branch (F : FinCase h) (hp : NoPred h) (ha : a ≠ 0) (hb : Branches h a) :
    ∃ z, Branch h a z := by
  let P : Plane := ⟨_,le_antisymm (succ_lt_top F.finite ha) hb⟩
  obtain ⟨z,hz,he⟩ := P.equation
  exact ⟨z,F,hp,ha,hz,he⟩

namespace Branch

lemma rank (P : Branch h a z) : Module.finrank ℂ (succ h a) = 2 := by
  rw [P.plane,plane_dim P.nz]

lemma edge (P : Branch h a z) (v : V) : tensorVecQ a v ∈ opKerQ h ↔ ev z v = 0 := by
  rw [← mem_succ,P.plane,LinearMap.mem_ker]

lemma targets (P : Branch h a z) : TargetsOn h z :=
  fun _ hv => ⟨a,P.na,(P.edge _).mpr hv⟩

lemma outside (P : Branch h a z) : ev z a ≠ 0 :=
  fun he => no_loop P.base.finite P.na ((P.edge _).mpr he)

lemma incoming_outside (P : Branch h a z) (p : QBranch.Path (revOp h) (n+1))
    (ha : p.v 0 = a) (i : Fin (n+1)) : ev z (p.v i) ≠ 0 := by
  intro he
  apply p.no_return P.base.reverse.finite 0 i (Fin.zero_le _)
  rw [ha,edge_rev,P.edge]
  exact he

lemma unique_in (P : Branch h a z) (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u v ∈ opKerQ h) (hz : ev z v = 0) : ray u = ray a :=
  ray_pred P.hp hu hv P.na he ((P.edge _).mpr hz)

lemma target_once (P : Branch h a z) (p : QBranch.Path h n)
    {i j : Fin n} (hi : 0 < i.val) (hj : 0 < j.val)
    (he : ev z (p.v i) = 0) (hf : ev z (p.v j) = 0) : i = j := by
  let k : Fin n := ⟨i.val-1,by omega⟩
  let l : Fin n := ⟨j.val-1,by omega⟩
  have hm (v w : Fin n) (hvw : v.val+1 = w.val) (hz : ev z (p.v w) = 0) :
      ray (p.v v) = ray a := by
    apply P.unique_in (p.nz _) (p.nz w) _ hz
    have hl : v.val+1 < n := by omega
    exact (show (⟨v.val+1,hl⟩ : Fin n) = w from Fin.ext hvw) ▸ p.edge v hl
  have hk := hm k i (by change i.val-1+1 = i.val; omega) he
  have hl := hm l j (by change j.val-1+1 = j.val; omega) hf
  have hh := (path_distinct p P.base.finite).inj (hk.trans hl.symm)
  have hx : i.val-1 = j.val-1 := congrArg Fin.val hh
  omega

end Branch

lemma outgoing_unique_inside (F : FinCase h) (ha : a ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : ev a u = 0) (hf : ev a v = 0) (hg : ev a w = 0)
    (huv : tensorVecQ u v ∈ opKerQ h) (huw : tensorVecQ u w ∈ opKerQ h) :
    ray v = ray w := by
  by_contra hn
  obtain ⟨r,s,hh⟩ := mix_of_mem (li_of_ne_ray hv hw hn) (plane_dim ha)
    (LinearMap.mem_ker.mpr hf) (LinearMap.mem_ker.mpr hg) (LinearMap.mem_ker.mpr he)
  apply no_loop F.finite hu
  have hm := (succ h u).add_mem ((succ h u).smul_mem r huv) ((succ h u).smul_mem s huw)
  rwa [← hh] at hm

namespace Factor

lemma few_internal_targets (H : Factor h a b) (hp : NoPred h) :
    Few fun v => ev a v = 0 ∧ ∃ u, u ≠ 0 ∧ ev a u = 0 ∧ tensorVecQ u v ∈ opKerQ h := by
  let P : Plane := ⟨_,plane_dim H.left⟩
  have hf := few_in_plane hp H.finite.finite P
  apply hf.transfer (fun u v => ev a v = 0 ∧ tensorVecQ u v ∈ opKerQ h)
  · rintro v hv ⟨he,u,hu,hu',h₁⟩
    exact ⟨u,hu,⟨LinearMap.mem_ker.mpr hu',v,hv,LinearMap.mem_ker.mpr he,h₁⟩,he,h₁⟩
  · rintro u x v w hu _ hv hw h₁ _ ⟨h₂,h₃⟩ ⟨h₄,h₅⟩ hr
    exact outgoing_unique_inside H.finite H.left hu hv hw (LinearMap.mem_ker.mp h₁.1)
      h₂ h₄ h₃ (ray_edge h₅ hr.symm rfl)

lemma few_targets_on (H : Factor h a b) (F : Nine h) (hp : NoPred h) :
    Few fun v => ev a v = 0 ∧ HasPred h v := by
  have hd : LinearMap.ker (ev a) ≠ LinearMap.ker (ev b) :=
    fun he => H.distinct F.cubic (planes_same_normal H.left H.right he)
  apply ((H.few_internal_targets hp).union (Few.two_equations H.left H.right hd)).mono
  rintro v _ ⟨hv,u,hu,he⟩
  rcases H.edge he with h₁ | h₂
  · exact Or.inl ⟨hv,u,hu,h₁,he⟩
  · exact Or.inr ⟨hv,h₂⟩

lemma target_gap (H : Factor h a b) (F : Nine h) (hp : NoPred h) : ¬ TargetsOn h a :=
  H.finite.target_not_all H.left (H.few_targets_on F hp)

lemma target_bound (H : Factor h a b) (F : Nine h) (hp : NoPred h) :
    Bound (fun v => ev a v = 0 ∧ HasPred h v) 3 :=
  H.finite.target_line H.left (H.target_gap F hp)

lemma next_bound (H : Factor h a b) (F : Nine h) (hp : NoPred h) :
    Bound (fun u => ∃ v, v ≠ 0 ∧ (ev b v = 0 ∧ HasSucc h v) ∧ tensorVecQ u v ∈ opKerQ h) 3 :=
  (H.finite.source_few H.right (H.few_sources hp F.cubic)).from_targets hp

theorem no_path_ten (H : Factor h a b) (F : Nine h) (hp : NoPred h) : NoPath h 10 := by
  intro p
  have he := (H.target_bound F hp).union (H.next_bound F hp)
  let q := p.window 1 7 (by decide)
  have hh := he.length (path_distinct q F.finite) (by
    intro i
    let j : Fin 10 := ⟨1+i.val,by omega⟩
    have hj : j.val + 1 < 10 := by dsimp [j]; omega
    let k : Fin 10 := ⟨j.val+1,hj⟩
    have h₁ := (path_mid p j (by simp [j]) hj).2
    have h₂ := (path_mid p k (by simp [k]) (by dsimp [k,j]; omega)).1
    have h₃ := p.edge j hj
    rcases H.edge h₃ with hf | hf
    · exact Or.inl ⟨hf,h₁⟩
    · exact Or.inr ⟨_,p.nz k,⟨hf,h₂⟩,h₃⟩)
  omega


lemma succ_plane_eq (H : Factor h a b) (P : Branch h x z) (hx : ev a x ≠ 0) :
    LinearMap.ker (ev z) = LinearMap.ker (ev b) := by
  apply Submodule.eq_of_le_of_finrank_eq _ ((plane_dim P.nz).trans (plane_dim H.right).symm)
  intro v hv
  exact LinearMap.mem_ker.mpr ((H.edge ((P.edge v).mpr (LinearMap.mem_ker.mp hv))).resolve_left hx)

lemma no_six (H : Factor h a b) (F : Nine h) (P : Branch h x z)
    (p : QBranch.Path (revOp h) 7) (hx : p.v 0 = x) : False := by
  have ht := P.base.target_off P.nz H.left P.targets (H.target_gap F P.hp)
  have ho (i : Fin 7) : ev z (p.v i) ≠ 0 := P.incoming_outside p hx i
  have before (i : Fin 7) (hi : 0 < i.val) :
      ∃ v, v ≠ 0 ∧ HasSucc h v ∧ tensorVecQ (p.v i) v ∈ opKerQ h ∧ ev z v ≠ 0 := by
    let j : Fin 7 := ⟨i.val-1,by omega⟩
    have hj : j.val+1 < 7 := by change i.val-1+1 < 7; omega
    have hk : (⟨j.val+1,hj⟩ : Fin 7) = i := Fin.ext (by change i.val-1+1 = i.val; omega)
    have he := p.edge j hj
    rw [hk,edge_rev] at he
    refine ⟨p.v j,p.nz j,?_,he,ho j⟩
    by_cases hh : j = 0
    · rw [hh,hx]
      by_contra hn
      have hr := P.rank
      rw [(terminal_iff _ _).mp hn,finrank_bot] at hr
      omega
    exact (hasPred_rev h _).mp (path_mid p j (by omega) hj).2
  have incoming (i : Fin 7) (hi : i.val+1 < 7) : HasPred h (p.v i) :=
    (hasSucc_rev _ _).mp ⟨_,p.nz _,p.edge i hi⟩
  by_cases ha : ev a x = 0
  · let q := p.take 6 (by decide)
    have he := (ht.union (H.next_bound F P.hp)).length (path_distinct q F.reverse.finite) (by
      intro i
      let j : Fin 7 := ⟨i.val,by omega⟩
      have hh := incoming j (by dsimp [j]; omega)
      by_cases hi : j = 0
      · have he : ev a (p.v j) = 0 := by rw [hi,hx,ha]
        exact Or.inl ⟨he,hh,ho j⟩
      obtain ⟨v,hv,hs,hf,_⟩ := before j (by omega)
      rcases H.edge hf with h₁ | h₂
      · exact Or.inl ⟨h₁,hh,ho j⟩
      · exact Or.inr ⟨_,hv,⟨h₂,hs⟩,hf⟩)
    omega
  · let q := p.window 1 3 (by decide)
    have he := ht.length (path_distinct q F.reverse.finite) (by
      intro i
      let j : Fin 7 := ⟨1+i.val,by omega⟩
      obtain ⟨v,_,_,hf,hv⟩ := before j (by simp [j])
      have hn : ev b v ≠ 0 := by
        intro hb
        apply hv
        rw [← LinearMap.mem_ker,H.succ_plane_eq P ha,LinearMap.mem_ker]
        exact hb
      exact ⟨(H.edge hf).resolve_right hn,incoming j (by dsimp [j]; omega),ho j⟩)
    omega

theorem height (H : Factor h a b) (F : Nine h) (hp : NoPred h) : HeightBound h 5 := by
  rintro x hx hb ⟨p,he⟩
  obtain ⟨z,P⟩ := H.finite.branch hp hx hb
  exact H.no_six F P p he

end Factor

theorem Nine.product_sixteen (F : Nine h) (hp : NoPred h) (H : Factor h a b) :
    ¬ IsFF1DOpenQ h 16 :=
  F.sixteen_of_paths hp (H.height F hp) ((H.no_path_ten F hp).later (by decide))

theorem Nine.product_thirteen (F : Nine h) (hp : NoPred h) (hs : NoSucc h) (H : Factor h a b) :
    ¬ IsFF1DOpenQ h 13 :=
  F.thirteen_of_no_path hp hs ((H.no_path_ten F hp).later (by decide))

theorem Nine.coprime_thirteen (F : Nine h) (hp : NoPred h) (hs : NoSucc h)
    (he : IsRelPrime F.toFinCase.sourceForm F.toFinCase.targetForm) : ¬ IsFF1DOpenQ h 13 :=
  F.thirteen_of_no_path hp hs ((F.toFinCase.coprime_no_path he).later (by decide))

end
end QR3
end PU2
