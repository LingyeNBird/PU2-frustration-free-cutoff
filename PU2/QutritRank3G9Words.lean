module

public import PU2.QutritRank3G9BranchPaths

@[expose] public section


/-!
# The homogeneous binary spaces inside the word algebra

The generators act on all degrees simultaneously. Ordered products
read against any linear functional give a ground tensor. Evaluating a
homogeneous word on this tensor recovers the original functional, so
evaluation on just its own degree is faithful.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

/-- Keep the ring and module instances of the operator algebra coherent. -/
def Word (h : TwoQuditOp 3) := WAlg h

instance (h : TwoQuditOp 3) : Ring (Word h) := inferInstanceAs (Ring (WAlg h))
instance (h : TwoQuditOp 3) : Algebra ℂ (Word h) := inferInstanceAs (Algebra ℂ (WAlg h))

def symb (h : TwoQuditOp 3) : V →ₗ[ℂ] Word h := gen h

/-- Letters killing a fixed physical direction. -/
def letters (h : TwoQuditOp 3) (a : V) : Submodule ℂ (Word h) :=
  (LinearMap.ker (ev a)).map (symb h)

def S (h : TwoQuditOp 3) (a : V) (n : ℕ) : Submodule ℂ (Word h) := letters h a ^ n

def full (h : TwoQuditOp 3) (n : ℕ) : Submodule ℂ (Word h) := LinearMap.range (symb h) ^ n

def size (h : TwoQuditOp 3) (a : V) (n : ℕ) := Module.finrank ℂ (S h a n)

lemma mem_letters (h : TwoQuditOp 3) (hx : ev x a = 0) : symb h x ∈ letters h a :=
  ⟨x,LinearMap.mem_ker.mpr ((ev_comm _ _).trans hx),rfl⟩

lemma from_letters {A : Word h} (ha : A ∈ letters h a) : ∃ x, ev x a = 0 ∧ symb h x = A := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨x,(ev_comm _ _).trans (LinearMap.mem_ker.mp hx),rfl⟩

lemma S_next (h : TwoQuditOp 3) (a : V) (n : ℕ) :
    S h a (n+1) = S h a n * letters h a := pow_succ _ _

lemma S_head (h : TwoQuditOp 3) (a : V) (n : ℕ) :
    S h a (n+1) = letters h a * S h a n := pow_succ' _ _

lemma S_add (h : TwoQuditOp 3) (a : V) (n m : ℕ) : S h a (n+m) = S h a n * S h a m :=
  pow_add _ _ _

lemma S_one (h : TwoQuditOp 3) (a : V) : S h a 1 = letters h a := pow_one _

lemma S_unit (h : TwoQuditOp 3) (a : V) : (1 : Word h) ∈ S h a 0 := by
  rw [S,pow_zero,Submodule.one_eq_span]
  exact Submodule.subset_span rfl

lemma full_head (h : TwoQuditOp 3) (n : ℕ) :
    full h (n+1) = LinearMap.range (symb h) * full h n := pow_succ' _ _

lemma full_next (h : TwoQuditOp 3) (n : ℕ) :
    full h (n+1) = full h n * LinearMap.range (symb h) := pow_succ _ _

lemma S_le (h : TwoQuditOp 3) (a : V) (n : ℕ) : S h a n ≤ full h n := by
  induction n with
  | zero => simp only [S,full,pow_zero,le_refl]
  | succ n ih =>
    rw [S_next,full_next,Submodule.mul_le]
    intro A hA B hB
    obtain ⟨x,_,rfl⟩ := from_letters hB
    exact Submodule.mul_mem_mul (ih hA) (LinearMap.mem_range_self _ _)

lemma S_left (hx : ev x a = 0) {A : Word h} (ha : A ∈ S h a n) :
    symb h x * A ∈ S h a (n+1) := by
  rw [S_head]
  exact Submodule.mul_mem_mul (mem_letters _ hx) ha

lemma S_right (hx : ev x a = 0) {A : Word h} (ha : A ∈ S h a n) :
    A * symb h x ∈ S h a (n+1) := by
  rw [S_next]
  exact Submodule.mul_mem_mul ha (mem_letters _ hx)

lemma gen_pair (h : TwoQuditOp 3) : ProductOK (E := Word h) h (symb h) := by
  intro φ
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  intro R hr
  have he : ∑ p, R p • (symb h (unitV p.1) * symb h (unitV p.2)) = 0 := by
    change ∑ p, R p • (gen h (unitV p.1) * gen h (unitV p.2)) = 0
    apply coeff_ext
    intro ψ m s
    simp only [map_sum,map_smul,coeff_pair,val₂,row_coordinate,unit_eval,map_zero]
    exact (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp (firstPair_mem (ψ (m+2)).property s) R hr
  have hh := congrArg φ he
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hh
  exact hh

variable {E : Type*} [Ring E] [Algebra ℂ E] {f : V →ₗ[ℂ] E}

/-- Every ordered product vanishes if the chain has died in its degree. -/
lemma kill_products (H : ProductOK h f) (hd : ¬ IsFF1DOpenQ h n) :
    LinearMap.range f ^ n = ⊥ := by
  have all_zero (φ : E →ₗ[ℂ] ℂ) : state f φ n = 0 :=
    by_contra fun hn => hd ⟨_,hn,H.ground φ n⟩
  have aux (k : ℕ) (φ : E →ₗ[ℂ] ℂ) (he : state f φ k = 0) :
      LinearMap.range f ^ k ≤ LinearMap.ker φ := by
    induction k generalizing φ with
    | zero =>
      rw [pow_zero,Submodule.one_eq_span,Submodule.span_le,Set.singleton_subset_iff]
      exact LinearMap.mem_ker.mpr (congrFun he ![])
    | succ k ih =>
      rw [pow_succ',Submodule.mul_le]
      rintro _ ⟨x,rfl⟩ A ha
      rw [LinearMap.mem_ker]
      change ((afterRight φ A).comp f) x = 0
      rw [← evaluate_sum]
      apply Finset.sum_eq_zero
      intro i _
      apply mul_eq_zero_of_right
      have h₀ : state f (afterLeft φ (f (unitV i))) k = 0 := by
        rw [← state_start,he]
        rfl
      exact LinearMap.mem_ker.mp (ih _ h₀ ha)
  apply eq_bot_iff.mpr
  intro A hA
  rw [Submodule.mem_bot,← Module.forall_dual_apply_eq_zero_iff ℂ]
  exact fun φ => LinearMap.mem_ker.mp (aux n φ (all_zero φ) hA)

def observe (h : TwoQuditOp 3) (n : ℕ) : Word h →ₗ[ℂ] Module.Dual ℂ (GS h n) where
  toFun := fun A => evaluate h n A
  map_add' A B := LinearMap.ext fun Φ => map_add (coeffAt (singleton h n Φ) 0 ![]) A B
  map_smul' c A := LinearMap.ext fun Φ => map_smul (coeffAt (singleton h n Φ) 0 ![]) c A

def output (ψ : Series h) : Word h →ₗ[ℂ] GS h 0 := readAt ψ 0

lemma output_prod (ψ : Series h) (x : V) (B : Word h) :
    output ψ (symb h x * B) = output ((gen h x).unop ψ) B := rfl

lemma output_one (ψ : Series h) : output ψ 1 = ψ 0 := rfl

lemma read_depends (ψ χ : Series h) (he : ψ n = χ n) {A : Word h} (ha : A ∈ full h n) :
    output ψ A = output χ A := by
  induction n generalizing ψ χ A with
  | zero =>
    rw [full,pow_zero,Submodule.one_eq_span,Submodule.mem_span_singleton] at ha
    obtain ⟨c,rfl⟩ := ha
    rw [map_smul,map_smul,output_one,output_one,he]
  | succ n ih =>
    rw [full_head] at ha
    refine Submodule.mul_induction_on (C := fun A => output ψ A = output χ A) ha ?_ ?_
    · intro Y hx B hb
      obtain ⟨x,rfl⟩ := hx
      rw [output_prod,output_prod]
      exact ih _ _ (congrArg (cut h n x) he) hb
    · intro X Y hx hy; rw [map_add,map_add,hx,hy]

lemma observe_left {A : Word h} (ha : A ∈ full h n) (x : V) (Φ : GS h (n+1)) :
    observe h (n+1) (symb h x * A) Φ = observe h n A (cut h n x Φ) := by
  have hh : (gen h x).unop (singleton h (n+1) Φ) n = singleton h n (cut h n x Φ) n := by
    rw [singleton_at]
    change cut h n x (singleton h (n+1) Φ (n+1)) = _
    rw [singleton_at]
  exact congrFun (congrArg Subtype.val (read_depends _ _ hh ha)) ![]

def realize (h : TwoQuditOp 3) (φ : Word h →ₗ[ℂ] ℂ) (n : ℕ) : GS h n :=
  ⟨state (E := Word h) (symb h) φ n,(gen_pair h).ground φ n⟩

lemma cut_realize (φ : Word h →ₗ[ℂ] ℂ) (n : ℕ) (x : V) :
    cut h n x (realize h φ (n+1)) = realize h (afterLeft (E := Word h) φ (symb h x)) n := by
  apply Subtype.ext
  funext s
  rw [cut_apply]
  have he (i : Fin 3) : (realize h φ (n+1)).val (Fin.cons i s) =
      ((afterRight (E := Word h) φ (ordered (E := Word h) (symb h) n s)).comp (symb h)) (unitV i) := by
    simp only [realize,state,ordered,Fin.cons_zero,Fin.tail_cons]
    rfl
  simp only [he,evaluate_sum]
  rfl

theorem observe_realize {A : Word h} (ha : A ∈ full h n) (φ : Word h →ₗ[ℂ] ℂ) :
    observe h n A (realize h φ n) = φ A := by
  induction n generalizing A φ with
  | zero =>
    rw [full,pow_zero,Submodule.one_eq_span,Submodule.mem_span_singleton] at ha
    obtain ⟨c,rfl⟩ := ha
    rw [map_smul,map_smul,LinearMap.smul_apply]
    have hh : observe h 0 (1 : Word h) (realize h φ 0) = φ 1 := by
      change (singleton h 0 (realize h φ 0) 0).val ![] = _
      rw [singleton_at]
      rfl
    rw [hh]
  | succ n ih =>
    rw [full_head] at ha
    refine Submodule.mul_induction_on (C := fun A =>
      observe h (n+1) A (realize h φ (n+1)) = φ A) ha ?_ ?_
    · intro Y hx B hb
      obtain ⟨x,rfl⟩ := hx
      rw [observe_left hb,cut_realize,ih hb]
      rfl
    · intro X Y hx hy; rw [map_add,LinearMap.add_apply,hx,hy,map_add]

theorem observe_inj (h : TwoQuditOp 3) (n : ℕ) :
    Function.Injective ((observe h n).comp (full h n).subtype) := by
  intro A B he
  apply Subtype.ext
  rw [← sub_eq_zero]
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub,← observe_realize A.property,← observe_realize B.property,sub_eq_zero]
  exact LinearMap.congr_fun he _

instance full_finite (h : TwoQuditOp 3) (n : ℕ) : Module.Finite ℂ (full h n) :=
  Module.Finite.of_injective _ (observe_inj h n)

instance S_finite (h : TwoQuditOp 3) (a : V) (n : ℕ) : Module.Finite ℂ (S h a n) :=
  Module.Finite.of_injective _ (Submodule.inclusion_injective (S_le h a n))

lemma full_bound (h : TwoQuditOp 3) (n : ℕ) : Module.finrank ℂ (full h n) ≤ hilb h n :=
  (LinearMap.finrank_le_finrank_of_injective (observe_inj h n)).trans_eq
    Subspace.dual_finrank_eq

theorem full_dead (h : TwoQuditOp 3) (n : ℕ) (he : full h n = ⊥) : ¬ IsFF1DOpenQ h n := by
  have all (m : ℕ) (Φ : GS h m) (hh : ∀ A ∈ full h m, observe h m A Φ = 0) : Φ = 0 := by
    induction m with
    | zero =>
      have h₁ := hh 1 (S_le h 0 0 (S_unit _ _))
      change (singleton h 0 Φ 0).val ![] = 0 at h₁
      rw [singleton_at] at h₁
      exact Subtype.ext (funext fun s => by rw [Subsingleton.elim s ![]]; exact h₁)
    | succ m ih =>
      apply read_gen_zero
      intro x
      apply ih
      intro A ha
      rw [← observe_left ha]
      apply hh
      rw [full_head]
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ha
  rintro ⟨Φ,hn,hΦ⟩
  apply hn
  exact congrArg Subtype.val (all n ⟨Φ,hΦ⟩ (fun A ha => by
    rw [he,Submodule.mem_bot] at ha
    rw [ha,map_zero,LinearMap.zero_apply]))

end
end PU2.QR3.G9
