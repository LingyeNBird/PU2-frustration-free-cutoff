module

public import PU2.InvolutiveYangBaxterExampleSpaces

@[expose] public section


/-!
# Exact dimensions of the example

Coordinate evaluation is bijective on the indicated live components.
Every word of length five has incompatible left and right four-site data.
-/
namespace PU2.YB.Example

noncomputable section

def read {n m : ℕ} (w : Fin m → Word 3 n) :
    GroundSpace1DOpenQ h n →ₗ[ℂ] (Fin m → ℂ) where
  toFun v i := v.val (w i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dims {n m : ℕ} (w : Fin m → Word 3 n) (lift : (Fin m → ℂ) → Word 3 n → ℂ)
    (hs : ∀ a, lift a ∈ GroundSpace1DOpenQ h n)
    (hi : ∀ v, v.val = lift (read w v)) (hr : ∀ a i, lift a (w i) = a i) :
    dim h n = m := by
  have he : Function.Bijective (read w) := by
    constructor
    · intro v v' h
      exact Subtype.ext ((hi v).trans ((congrArg lift h).trans (hi v').symm))
    · exact fun a => ⟨⟨_,hs a⟩,funext (hr a)⟩
  exact (LinearEquiv.ofBijective _ he).finrank_eq.trans (Module.finrank_fin_fun ℂ)

def view2 (v : D → D → ℂ) : Word 3 2 → ℂ := fun s => v (s 0) (s 1)
def view3 (v : D → D → D → ℂ) : Word 3 3 → ℂ := fun s => v (s 0) (s 1) (s 2)
def view4 (v : D → D → D → D → ℂ) : Word 3 4 → ℂ := fun s => v (s 0) (s 1) (s 2) (s 3)
def view5 (v : D → D → D → D → D → ℂ) : Word 3 5 → ℂ :=
  fun s => v (s 0) (s 1) (s 2) (s 3) (s 4)

lemma legal {n : ℕ} (v : Word 3 n → ℂ) :
    v ∈ GroundSpace1DOpenQ h n ↔
    ∀ (i : Fin n) (hi : i.val+1 < n) (s : Word 3 n),
      Good (fun a b => v (setTwoQ s i ⟨i.val+1,hi⟩ a b)) := by
  have he (i : Fin n) (hi : i.val+1 < n) : i ≠ ⟨i.val+1,hi⟩ := by
    intro he; have := congrArg Fin.val he; simp at this
  constructor
  · intro hv i hi s
    exact (mem _).mp ((applyTwoSiteQ_eq_zero_iff h (he i hi) v).mp (hv i hi) s)
  · intro hv i hi
    exact (applyTwoSiteQ_eq_zero_iff h (he i hi) v).mpr (fun s => (mem _).mpr (hv i hi s))

lemma view2_mem (v : D → D → ℂ) : view2 v ∈ GroundSpace1DOpenQ h 2 ↔ Good v := by
  rw [legal]
  constructor
  · exact fun e => e 0 (by decide) ![0,0]
  intro e i hi s
  fin_cases i
  · exact e
  · contradiction

lemma view3_mem (v : D → D → D → ℂ) : view3 v ∈ GroundSpace1DOpenQ h 3 ↔ G3 v := by
  rw [legal]
  constructor
  · exact fun e => ⟨fun c => e 0 (by decide) ![0,0,c],fun a => e 1 (by decide) ![a,0,0]⟩
  intro e i hi s
  fin_cases i
  · exact e.1 (s 2)
  · exact e.2 (s 0)
  · contradiction

lemma view4_mem (v : D → D → D → D → ℂ) : view4 v ∈ GroundSpace1DOpenQ h 4 ↔ G4 v := by
  rw [legal]
  constructor
  · exact fun e =>
      ⟨fun d => ⟨fun c => e 0 (by decide) ![0,0,c,d],fun a => e 1 (by decide) ![a,0,0,d]⟩,
       fun a => ⟨fun d => e 1 (by decide) ![a,0,0,d],fun b => e 2 (by decide) ![a,b,0,0]⟩⟩
  intro e i hi s
  fin_cases i
  · exact (e.1 (s 3)).1 (s 2)
  · exact (e.1 (s 3)).2 (s 0)
  · exact (e.2 (s 0)).2 (s 1)
  · contradiction

theorem dim2 : dim h 2 = 4 := by
  let w : Fin 4 → Word 3 2 := ![![0,2],![1,0],![1,1],![2,1]]
  apply dims w (fun a => view2 (table a))
  · intro a
    rw [view2_mem]
    simp [Good,table]
  · intro v
    let f := fun a b => v.val ![a,b]
    have he : v.val = view2 f := by
      funext s
      exact congrArg v.val (show s = ![s 0,s 1] by funext i; fin_cases i <;> rfl)
    have hf := view2_mem f |>.mp (he ▸ v.2)
    exact he.trans (congrArg view2 (canonical f hf))
  · intro a i
    fin_cases i <;> rfl

theorem dim3 : dim h 3 = 3 := by
  let w : Fin 3 → Word 3 3 := ![![1,0,2],![2,1,0],![2,1,1]]
  apply dims w (fun a => view3 (tri a))
  · exact fun a => (view3_mem _).mpr (tri_good a)
  · intro v
    let f := fun a b c => v.val ![a,b,c]
    have he : v.val = view3 f := by
      funext s
      exact congrArg v.val (show s = ![s 0,s 1,s 2] by funext i; fin_cases i <;> rfl)
    have hf := (view3_mem f).mp (he ▸ v.2)
    exact he.trans (congrArg view3 (canonical3 f hf))
  · intro a i
    fin_cases i <;> rfl

theorem dim4 : dim h 4 = 1 := by
  apply dims (fun _ => ![2,1,0,2]) (fun a => view4 (four (a 0)))
  · exact fun a => (view4_mem _).mpr (four_good _)
  · intro v
    let f := fun a b c d => v.val ![a,b,c,d]
    have he : v.val = view4 f := by
      funext s
      exact congrArg v.val (show s = ![s 0,s 1,s 2,s 3] by funext i; fin_cases i <;> rfl)
    have hf := (view4_mem f).mp (he ▸ v.2)
    exact he.trans (congrArg view4 (canonical4 f hf))
  · intro a i
    fin_cases i; rfl

theorem dead : ¬ IsFF1DOpenQ h 5 := by
  rintro ⟨ψ,hn,hψ⟩
  let f := fun a b c d e => ψ ![a,b,c,d,e]
  have he : ψ = view5 f := by
    funext s
    exact congrArg ψ (show s = ![s 0,s 1,s 2,s 3,s 4] by funext i;fin_cases i <;> rfl)
  have q := (legal (view5 f)).mp (he ▸ hψ)
  have hl (e : D) : G4 (fun a b c d => f a b c d e) :=
    ⟨fun d => ⟨fun c => q 0 (by decide) ![0,0,c,d,e],fun a => q 1 (by decide) ![a,0,0,d,e]⟩,
     fun a => ⟨fun d => q 1 (by decide) ![a,0,0,d,e],fun b => q 2 (by decide) ![a,b,0,0,e]⟩⟩
  have hr (a : D) : G4 (f a) :=
    ⟨fun e => ⟨fun d => q 1 (by decide) ![a,0,0,d,e],fun b => q 2 (by decide) ![a,b,0,0,e]⟩,
     fun b => ⟨fun e => q 2 (by decide) ![a,b,0,0,e],fun c => q 3 (by decide) ![a,b,c,0,0]⟩⟩
  have hz (e : D) : f 2 1 0 2 e = 0 := by
    rw [canonical4 _ (hr 2)]
    fin_cases e <;> rfl
  have hzero : four 0 = 0 := by simp [four,tri]
  apply hn
  rw [he]
  funext s
  change f (s 0) (s 1) (s 2) (s 3) (s 4) = 0
  have h1 := canonical4 _ (hl (s 4))
  rw [hz,hzero] at h1
  exact congrFun (congrFun (congrFun (congrFun h1 (s 0)) (s 1)) (s 2)) (s 3)

lemma dim_ge5 (n : ℕ) (hn : 5 ≤ n) : dim h n = 0 := by
  by_contra hh
  exact dead (isFF1DOpenQ_mono hn ((isFF1DOpenQ_iff_finrank_pos _ _).mpr (Nat.pos_of_ne_zero hh)))

end

end PU2.YB.Example
