module

public import PU2.QutritRank4IncomingChain

@[expose] public section


/-!
# Ground states restricted to a first-site subspace

The fiber over a first direction u is a copy of the shorter space
restricted to the successor space of u. For all restricted spaces,
taking the last letter off and assembling it back are compatible
with the same first-site condition.
-/

namespace PU2
namespace QFront
open QBoundary QBranch QEnd
open scoped BigOperators Matrix

noncomputable section
variable {d n : ℕ} {h : TwoQuditOp d}

/-- One letter with a fixed suffix. -/
def letter (ψ : QState d (Fin (n+1))) (t : Fin n → Fin d) : Qudit d :=
  fun i => ψ (Fin.cons i t)

/-- The first pair with a fixed suffix. -/
def firstPair (ψ : QState d (Fin (n+2))) (t : Fin n → Fin d) : TwoQudit d :=
  fun p => ψ (Fin.cons p.1 (Fin.cons p.2 t))

lemma firstPair_eq (ψ : QState d (Fin (n+2))) (s : Fin (n+2) → Fin d) :
    firstPair ψ (Fin.tail (Fin.tail s)) = atPair 0 s ψ := by
  funext p
  change ψ (Fin.cons p.1 (Fin.cons p.2 (Fin.tail (Fin.tail s)))) =
    ψ (fun k => if k.val = 0 then p.1 else if k.val = 1 then p.2 else s k)
  apply congrArg ψ
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k
      simp [Fin.tail]

lemma firstPair_mem {ψ : QState d (Fin (n+2))} (hψ : ψ ∈ GroundSpace1DOpenQ h (n+2))
    (t : Fin n → Fin d) : firstPair ψ t ∈ opKerQ h := by
  apply LinearMap.mem_ker.mpr
  funext p
  let s : Fin (n+2) → Fin d := Fin.cons p.1 (Fin.cons p.2 t)
  have hm : atPair 0 s ψ ∈ opKerQ h :=
    support_le_ker hψ (j := 0) (by omega) (Submodule.subset_span ⟨s,rfl⟩)
  rw [← firstPair_eq] at hm
  simp only [s,Fin.tail_cons] at hm
  exact congrFun (LinearMap.mem_ker.mp hm) p

lemma ground_of_firstPair {ψ : QState d (Fin (n+2))}
    (hfront : ∀ b, front ψ b ∈ GroundSpace1DOpenQ h (n+1))
    (hfirst : ∀ t, firstPair ψ t ∈ opKerQ h) : ψ ∈ GroundSpace1DOpenQ h (n+2) := by
  apply gs_of_support
  intro j hj
  rw [support, Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  change atPair j s ψ ∈ opKerQ h
  cases j with
  | zero => rw [← firstPair_eq]; exact hfirst _
  | succ i =>
    have hi : i+1 < n+1 := by omega
    have hm : atPair i (Fin.tail s) (front ψ (s 0)) ∈ opKerQ h :=
      support_le_ker (hfront _) hi (Submodule.subset_span ⟨_,rfl⟩)
    rwa [atPair_front,Fin.cons_self_tail] at hm

lemma eq_of_firstPair {ψ φ : QState d (Fin (n+2))}
    (he : ∀ t, firstPair ψ t = firstPair φ t) : ψ = φ := by
  funext t
  have hh := congrFun (he (Fin.tail (Fin.tail t))) (t 0,Fin.tail t 0)
  simp only [firstPair,Fin.cons_self_tail] at hh
  exact hh

def restrictFirst (h : TwoQuditOp d) (m : ℕ) (S : Submodule ℂ (Qudit d)) :
    Submodule ℂ (GroundSpace1DOpenQ h m) :=
  match m with
  | 0 => ⊤
  | n+1 =>
    { carrier := {Φ | ∀ t : Fin n → Fin d, letter Φ.val t ∈ S}
      add_mem' := fun ha hb t => S.add_mem (ha t) (hb t)
      zero_mem' := fun _ => S.zero_mem
      smul_mem' := fun c _ ha t => S.smul_mem c (ha t) }

lemma mem_first {S : Submodule ℂ (Qudit d)} {Φ : GroundSpace1DOpenQ h (n+1)} :
    Φ ∈ restrictFirst h (n+1) S ↔ ∀ t, letter Φ.val t ∈ S := Iff.rfl

lemma restrict_plane (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    restrictFirst h n (LinearMap.ker (ev z)) = D h n z := by
  cases n with
  | zero => rfl
  | succ n =>
    ext Φ
    rw [mem_first,mem_D_iff]
    exact forall_congr' fun _ => LinearMap.mem_ker

lemma first_back (ψ : QState d (Fin (n+2))) (i : Fin d) (t : Fin n → Fin d) :
    letter (back ψ i) t = letter ψ (Fin.snoc t i) := by
  funext a
  exact congrArg ψ (snoc_cons t a i)

lemma first_drop {S : Submodule ℂ (Qudit d)} {Φ : GroundSpace1DOpenQ h (n+2)}
    (hΦ : Φ ∈ restrictFirst h (n+2) S) (i : Fin d) :
    dropLast h (n+1) i Φ ∈ restrictFirst h (n+1) S := by
  apply mem_first.mpr
  intro t
  change letter (back Φ.val i) t ∈ S
  rw [first_back]
  exact mem_first.mp hΦ _

lemma first_assemble {S : Submodule ℂ (Qudit d)} {Φ : GroundSpace1DOpenQ h (n+2)}
    (hΦ : ∀ i, dropLast h (n+1) i Φ ∈ restrictFirst h (n+1) S) :
    Φ ∈ restrictFirst h (n+2) S := by
  apply mem_first.mpr
  intro t
  have ht := mem_first.mp (hΦ (t (Fin.last n))) (Fin.init t)
  change letter (back Φ.val (t (Fin.last n))) (Fin.init t) ∈ S at ht
  rwa [first_back,Fin.snoc_init_self] at ht

def asLetter (h : TwoQuditOp d) : GroundSpace1DOpenQ h 1 →ₗ[ℂ] Qudit d where
  toFun Φ i := Φ.val ![i]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma asLetter_inj (h : TwoQuditOp d) : Function.Injective (asLetter h) := by
  intro Φ Ψ he
  apply Subtype.ext
  funext t
  have ht : (![t 0] : Fin 1 → Fin d) = t := by ext i; fin_cases i; rfl
  exact ht ▸ (show Φ.val ![t 0] = Ψ.val ![t 0] from congrFun he _)

lemma restrict_one (h : TwoQuditOp d) (S : Submodule ℂ (Qudit d)) :
    Module.finrank ℂ (restrictFirst h 1 S) = Module.finrank ℂ S := by
  have he : (restrictFirst h 1 S).map (asLetter h) = S := by
    apply le_antisymm
    · rintro _ ⟨Φ,hΦ,rfl⟩
      have he : asLetter h Φ = letter Φ.val (![] : Fin 0 → Fin d) := by
        funext i
        apply congrArg Φ.val
        funext j
        fin_cases j
        rfl
      rw [he]
      exact (mem_first (n := 0)).mp hΦ ![]
    · intro v hv
      let Φ : GroundSpace1DOpenQ h 1 :=
        ⟨fun s => v (s 0),fun i hi => by omega⟩
      exact ⟨Φ,(mem_first (n := 0) (Φ := Φ) (S := S)).mpr (fun _ => hv),rfl⟩
  exact ((restrictFirst h 1 S).equivMapOfInjective _ (asLetter_inj h)).finrank_eq.trans
    (congrArg (fun T : Submodule ℂ (Qudit d) => Module.finrank ℂ T) he)

def prepend (u : Qudit d) (ψ : QState d (Fin n)) : QState d (Fin (n+1)) :=
  fun s => u (s 0) * ψ (Fin.tail s)

lemma prepend_cons (u : Qudit d) (ψ : QState d (Fin n)) (a : Fin d) (t : Fin n → Fin d) :
    prepend u ψ (Fin.cons a t) = u a * ψ t := by
  simp [prepend]

lemma prepend_first (u : Qudit d) (ψ : QState d (Fin (n+1))) (t : Fin n → Fin d) :
    firstPair (prepend u ψ) t = tensorVecQ u (letter ψ t) :=
  funext fun _ => prepend_cons _ _ _ _


lemma prepend_mem {u : Qudit d} {Φ : GroundSpace1DOpenQ h (n+1)}
    (hΦ : Φ ∈ restrictFirst h (n+1) (succ h u)) :
    prepend u Φ.val ∈ GroundSpace1DOpenQ h (n+2) := by
  apply ground_of_firstPair
  · intro b
    have he : front (prepend u Φ.val) b = u b • Φ.val := by
      funext t
      exact prepend_cons _ _ _ _
    rw [he]
    exact Submodule.smul_mem _ _ Φ.property
  · intro t
    rw [prepend_first]
    exact (mem_succ _ _ _).mp (mem_first.mp hΦ _)

variable {k : TwoQuditOp 3}

def fiber (k : TwoQuditOp 3) (n : ℕ) (u : V) := restrictFirst k n (ray u)

lemma fiber_mem {u : V} {Φ : GroundSpace1DOpenQ k (n+1)} :
    Φ ∈ fiber k (n+1) u ↔ ∀ t, ∃ c : ℂ, c • u = letter Φ.val t :=
  forall_congr' fun _ => Submodule.mem_span_singleton

lemma prepend_fiber {u : V} {Φ : GroundSpace1DOpenQ k (n+1)}
    (hΦ : Φ ∈ restrictFirst k (n+1) (succ k u)) :
    (⟨prepend u Φ.val,prepend_mem hΦ⟩ : GroundSpace1DOpenQ k (n+2)) ∈ fiber k (n+2) u := by
  apply fiber_mem.mpr
  intro t
  refine ⟨Φ.val t,?_⟩
  funext a
  exact (mul_comm _ _).trans (prepend_cons _ _ _ _).symm

def prefixMap (k : TwoQuditOp 3) (n : ℕ) (u : V) :
    restrictFirst k (n+1) (succ k u) →ₗ[ℂ] fiber k (n+2) u where
  toFun Φ := ⟨⟨prepend u Φ.val.val,prepend_mem Φ.property⟩,prepend_fiber Φ.property⟩
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    funext t
    exact mul_add _ _ _
  map_smul' a x := by
    apply Subtype.ext
    apply Subtype.ext
    funext t
    exact mul_left_comm _ _ _

lemma prefix_inj (k : TwoQuditOp 3) (n : ℕ) {u : V} (hu : u ≠ 0) :
    Function.Injective (prefixMap k n u) := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! he
    exact hu (funext he)
  intro Φ Ψ he
  apply Subtype.ext
  apply Subtype.ext
  funext t
  have hh := congrArg (fun x : fiber k (n+2) u => x.val.val (Fin.cons i t)) he
  change prepend u Φ.val.val (Fin.cons i t) = prepend u Ψ.val.val (Fin.cons i t) at hh
  rw [prepend_cons,prepend_cons] at hh
  exact mul_left_cancel₀ hi hh

lemma split_fiber {u : V} (hu : u ≠ 0) {Φ : GroundSpace1DOpenQ k (n+1)}
    (hm : Φ ∈ fiber k (n+1) u) :
    ∃ Ψ : GroundSpace1DOpenQ k n, prepend u Ψ.val = Φ.val := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! he
    exact hu (funext he)
  let Ψ : GroundSpace1DOpenQ k n := ⟨(u i)⁻¹ • front Φ.val i,Submodule.smul_mem _ _
    (cons_mem_groundSpace1DOpenQ Φ.property i)⟩
  refine ⟨Ψ,?_⟩
  funext t
  obtain ⟨c,hc⟩ := fiber_mem.mp hm (Fin.tail t)
  have he (j : Fin 3) : Φ.val (Fin.cons j (Fin.tail t)) = c * u j := (congrFun hc _).symm
  have hf := he (t 0)
  rw [Fin.cons_self_tail] at hf
  change u (t 0) * ((u i)⁻¹ * Φ.val (Fin.cons i (Fin.tail t))) = Φ.val t
  rw [he,hf,mul_comm c (u i),inv_mul_cancel_left₀ hi,mul_comm]

lemma split_succ {u : V} (hu : u ≠ 0) {Φ : GroundSpace1DOpenQ k (n+2)}
    (hm : Φ ∈ fiber k (n+2) u) :
    ∃ Ψ : GroundSpace1DOpenQ k (n+1), Ψ ∈ restrictFirst k (n+1) (succ k u) ∧
      prepend u Ψ.val = Φ.val := by
  obtain ⟨Ψ,he⟩ := split_fiber hu hm
  refine ⟨Ψ,mem_first.mpr ?_,he⟩
  intro t
  apply (mem_succ _ _ _).mpr
  rw [← prepend_first,he]
  exact firstPair_mem Φ.property _

lemma prefix_surj (k : TwoQuditOp 3) (n : ℕ) {u : V} (hu : u ≠ 0) :
    Function.Surjective (prefixMap k n u) := by
  intro Φ
  obtain ⟨Ψ,hm,he⟩ := split_succ hu Φ.property
  exact ⟨⟨Ψ,hm⟩,Subtype.ext (Subtype.ext he)⟩

theorem fiber_rank (k : TwoQuditOp 3) (n : ℕ) {u : V} (hu : u ≠ 0) :
    Module.finrank ℂ (fiber k (n+2) u) =
      Module.finrank ℂ (restrictFirst k (n+1) (succ k u)) :=
  (LinearEquiv.ofBijective _ ⟨prefix_inj k n hu,prefix_surj k n hu⟩).finrank_eq.symm

lemma fiber_one (k : TwoQuditOp 3) {u : V} (hu : u ≠ 0) :
    Module.finrank ℂ (fiber k 1 u) = 1 :=
  (restrict_one k (ray u)).trans (finrank_span_singleton hu)

lemma fiber_step (k : TwoQuditOp 3) (n : ℕ) {u v : V} (hu : u ≠ 0)
    (hs : succ k u = ray v) :
    Module.finrank ℂ (fiber k (n+2) u) = Module.finrank ℂ (fiber k (n+1) v) := by
  rw [fiber_rank k n hu,hs]
  rfl

lemma fiber_pair {u : V} (hu : u ≠ 0) {Φ : GroundSpace1DOpenQ k (n+2)}
    (hm : Φ ∈ fiber k (n+2) u) (t : Fin n → Fin 3) :
    ∃ v ∈ succ k u, firstPair Φ.val t = tensorVecQ u v := by
  obtain ⟨Ψ,hΨ,he⟩ := split_succ hu hm
  exact ⟨_,mem_first.mp hΨ t,by rw [← he,prepend_first]⟩

lemma fixed_pair {u v : V} (hu : u ≠ 0) (hs : succ k u = ray v)
    {Φ : GroundSpace1DOpenQ k (n+2)} (hm : Φ ∈ fiber k (n+2) u)
    (t : Fin n → Fin 3) : ∃ c : ℂ, firstPair Φ.val t = c • tensorVecQ u v := by
  obtain ⟨w,hw,he⟩ := fiber_pair hu hm t
  rw [hs] at hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c,he.trans (tensor_scale_right _ _ _)⟩

lemma fiber_drop {u : V} {Φ : GroundSpace1DOpenQ k (n+2)}
    (hm : Φ ∈ fiber k (n+2) u) (i : Fin 3) : dropLast k (n+1) i Φ ∈ fiber k (n+1) u :=
  first_drop hm i

lemma fiber_assemble {u : V} {Φ : GroundSpace1DOpenQ k (n+2)}
    (hm : ∀ i, dropLast k (n+1) i Φ ∈ fiber k (n+1) u) :
    Φ ∈ fiber k (n+2) u := first_assemble hm

lemma firstPair_add (x y : QState d (Fin (n+2))) (t : Fin n → Fin d) :
    firstPair (x+y) t = firstPair x t + firstPair y t := rfl

lemma firstPair_zero (t : Fin n → Fin d) :
    firstPair (0 : QState d (Fin (n+2))) t = 0 := rfl

lemma firstPair_smul (c : ℂ) (x : QState d (Fin (n+2))) (t : Fin n → Fin d) :
    firstPair (c • x) t = c • firstPair x t := rfl

end
end QFront
end PU2
