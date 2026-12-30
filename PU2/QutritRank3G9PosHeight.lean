module

public import PU2.QutritRank3G9ProductFive
public import PU2.QutritRank3G9Transverse
public import PU2.QutritRank3G9PencilMinimum

@[expose] public section


/-!
# The positive-height closure at cubic dimension nine

For a height-four product-free branch the opposite branch is terminal.
Otherwise its vertex would give a fifth intersection of the two conics.
The fixed pencil bound then applies. At height four with products, a
factor transverse on the left is excluded by the path length. A product
internal to the binary alphabet is handled first, independently of any
other product relations. The remaining product has a transverse right
factor, so the orbit test applies.

Together with the shift and path arguments these estimates give
eleven, ten, twelve, twelve and twelve for heights one through five.
In particular any positive branching height in either orientation is
incompatible with finite survival at twelve.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

open MvPolynomial Forms

variable {q r : Pol} {k : ℕ}

lemma distinct_cons {p : Fin n → V} (H : Distinct p) (hb : b ≠ 0)
    (hn : ∀ i, ray (p i) ≠ ray b) : Distinct (Fin.cons b p) := by
  constructor
  · intro i
    refine Fin.cases ?_ ?_ i
    · rwa [Fin.cons_zero]
    intro j
    rw [Fin.cons_succ]
    exact H.nz _
  intro i
  refine Fin.cases ?_ ?_ i
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact fun _ => rfl
    intro l he
    simp only [Fin.cons_zero,Fin.cons_succ] at he
    exact (hn l he.symm).elim
  intro j i
  refine Fin.cases ?_ ?_ i
  · intro he
    simp only [Fin.cons_succ,Fin.cons_zero] at he
    exact (hn j he).elim
  intro l he
  simp only [Fin.cons_succ] at he
  exact congrArg Fin.succ (H.inj he)

lemma Arc.terminal_at_four (A : Arc h a q) (B : Arc (revOp h) b r)
    (hs : Starts (revOp h) 4 a) : ¬ HasPred (revOp h) b := by
  rintro ⟨u,hu,he⟩
  obtain ⟨p,ha⟩ := hs
  have hd := path_distinct p A.fan.base.reverse.finite
  have hbr := B.land hu (ne_ray_of_li (edge_li B.fan.base.finite hu B.fan.nz he)) he
  have hr (i : Fin 5) : eval (p.v i) r = 0 := by
    by_cases hi : i = 0
    · rw [hi,ha]
      exact B.other_branch A.fan
    let j : Fin 5 := ⟨i.val-1,by omega⟩
    have hj : j.val+1 < 5 := by dsimp [j]; omega
    have heq : (⟨j.val+1,hj⟩ : Fin 5) = i := Fin.ext (by dsimp [j]; omega)
    have hh := B.land (p.nz _) (A.fan.along_ne B.fan p ha j) (p.edge j hj)
    rwa [heq] at hh
  have hq (i : Fin 5) (hi : i.val+1 < 5) : eval (p.v i) q = 0 := by
    have hne : ray (p.v ⟨i.val+1,hi⟩) ≠ ray a := by
      rw [← ha]
      exact ne_ray_of_li (hd.indep (by intro hei; have hh := congrArg Fin.val hei; simp at hh))
    exact A.land (p.nz _) hne ((edge_rev _ _ _).mp (p.edge i hi))
  let P := p.take 4 (by decide)
  have hv := distinct_cons (path_distinct P A.fan.base.reverse.finite) B.fan.nz
    (fun i => A.fan.along_ne B.fan p ha ⟨i.val,by omega⟩)
  apply (by decide : ¬ 4+1 ≤ 4)
  apply (A.intersection B).length hv
  intro i
  refine Fin.cases ?_ ?_ i
  · rw [Fin.cons_zero]
    exact ⟨A.other_branch B.fan,hbr⟩
  intro j
  rw [Fin.cons_succ]
  exact ⟨hq ⟨j.val,by omega⟩ (by simp; omega),hr _⟩

lemma Chain.free_four (C : Chain h a z 4) (F : Nine h) (P : NoProducts h) :
    ¬ IsFF1DOpenQ h 12 := by
  by_cases hp : NoPred h
  · exact C.high_bounds F rfl (F.bounds hp)
  obtain ⟨_,A⟩ := C.fan.arc (P.empty a)
  have K : Initial (revOp h) := by
    intro b hb hbb
    obtain ⟨_,B⟩ := (fan_of F.reverse.toFinCase hb hbb).arc (P.reverse.empty b)
    exact A.terminal_at_four B C.stops.1
  obtain ⟨b,hb,hbb⟩ := branch_exists (mt (noSucc_rev h).mp hp)
  obtain ⟨_,B⟩ := (fan_of F.reverse.toFinCase hb hbb).arc (P.reverse.empty b)
  exact C.high_bounds F rfl (pencil_bounds F K P A B)

theorem Chain.four (C : Chain h a z 4) (F : Nine h) : ¬ IsFF1DOpenQ h 12 := by
  by_cases hp : ∃ x y, Factor h x y ∧ ev x a = 0
  · obtain ⟨x,y,P,hx⟩ := hp
    by_cases hy : ev y a = 0
    · exact C.product_four ⟨C.fan.nz,hx,hy,li_of_ne_ray P.left P.right (P.distinct F.cubic)⟩ P F
    rcases C.fan.binary_cases F (C.pred (by decide)) with ⟨u,v,D,Q⟩ | hT
    · exact C.product_four D Q F
    obtain ⟨T⟩ := hT
    exact (Orbit.mk C T P hx hy (by decide)).four F
  apply C.free_four F
  apply F.toFinCase.no_products
  rintro ⟨x,y,P⟩
  exact hp ⟨x,y,P,C.avoid_product P le_rfl⟩

theorem Fan.twelve (A : Fan h a) (F : Nine h) (hp : HasPred h a) :
    ¬ IsFF1DOpenQ h 12 := by
  obtain ⟨k,hk,hs⟩ := A.maximal hp
  obtain ⟨_,⟨C⟩⟩ := A.chain_data hs
  rcases lt_trichotomy k 4 with hl | hl | hl
  · exact A.short F hs hk (by omega)
  · subst k
    exact C.four F
  exact C.long F hl

/-- A successor branch of positive incoming height. -/
theorem positive_height (F : Nine h) (ha : a ≠ 0) (hb : Branches h a) (hp : HasPred h a) :
    ¬ IsFF1DOpenQ h 12 :=
  (fan_of F.toFinCase ha hb).twelve F hp

theorem initial_of_twelve (F : Nine h) (hf : IsFF1DOpenQ h 12) : Initial h :=
  fun _ ha hb hp => positive_height F ha hb hp hf

theorem positive_height_either (F : Nine h) (hp : ¬ Initial h ∨ ¬ Initial (revOp h)) :
    ¬ IsFF1DOpenQ h 12 := by
  intro hf
  exact hp.elim (fun he => he (initial_of_twelve F hf)) (fun he =>
    he (initial_of_twelve F.reverse ((isFF1DOpenQ_revOp_iff _ _).mpr hf)))

/-- The opposite orientation needs no assumption on the successor side. -/
theorem positive_height_reverse (F : Nine h) (ha : a ≠ 0)
    (hb : 2 ≤ Module.finrank ℂ (pred h a)) (hs : HasSucc h a) : ¬ IsFF1DOpenQ h 12 := by
  have he : Branches (revOp h) a := by rwa [Branches,succ_rev]
  exact fun hf => positive_height F.reverse ha he ((hasPred_rev _ _).mpr hs)
    ((isFF1DOpenQ_revOp_iff _ _).mpr hf)

theorem positive_profile (F : Nine h) (A : Fan h a) (hs : Stops (revOp h) k a)
    (hk : 1 ≤ k) :
    (k = 1 → ¬ IsFF1DOpenQ h 11) ∧ (k = 2 → ¬ IsFF1DOpenQ h 10) ∧
      ¬ IsFF1DOpenQ h 12 := by
  obtain ⟨_,⟨C⟩⟩ := A.chain_data hs
  refine ⟨?_,?_,A.twelve F (C.pred hk)⟩
  · rintro rfl
    exact short_one F C
  rintro rfl
  exact C.from_three F le_rfl (by decide)

end
end PU2.QR3.G9
