module

public import PU2.Qutrit2DRecord18Witness
public import PU2.QutritCert

@[expose] public section


/-!
# A sharp example for the rank-five periodic input theorem

The quadratic relations are yx = xy, yy = 0, zx = yz, zy = xz and zz = xx.
There are binary indicator states on the rings of lengths 2, 3 and 4, but
already every open word of length 5 vanishes.
-/

namespace PU2
namespace SharpFive
open scoped Matrix ComplexOrder

abbrev D := Fin 3

def delta (p : D × D) : TwoQudit 3 := fun q => if q = p then 1 else 0

def rows : Fin 5 → TwoQudit 3 :=
  ![delta (1,0) - delta (0,1), delta (1,1), delta (2,0) - delta (1,2),
    delta (2,1) - delta (0,2), delta (2,2) - delta (0,0)]

def h : TwoQuditOp 3 := sumRankOneOpQ rows

lemma testRows (v : TwoQudit 3) (j : Fin 5) :
    star (rows j) ⬝ᵥ v =
      ![v (1,0)-v (0,1), v (1,1), v (2,0)-v (1,2), v (2,1)-v (0,2), v (2,2)-v (0,0)] j := by
  fin_cases j <;>
    simp [rows, delta, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring

lemma rank : Module.finrank ℂ (rowSpaceQ h) = 5 := by
  apply rank_gram_of_surjective rows
  intro y
  refine ⟨fun p => (![![0,0,0],![y 0,y 1,0],![y 2,y 3,y 4]] : D → D → ℂ) p.1 p.2, ?_⟩
  intro i
  rw [testRows]
  fin_cases i <;> simp

lemma mem (v : TwoQudit 3) :
    v ∈ opKerQ h ↔ v (1,0) = v (0,1) ∧ v (1,1) = 0 ∧ v (2,0) = v (1,2) ∧
      v (2,1) = v (0,2) ∧ v (2,2) = v (0,0) := by
  rw [h, mem_opKerQ_sumRankOneOpQ_iff]
  constructor
  · intro hf
    simp only [testRows] at hf
    exact ⟨sub_eq_zero.mp (hf 0), hf 1, sub_eq_zero.mp (hf 2),
      sub_eq_zero.mp (hf 3), sub_eq_zero.mp (hf 4)⟩
  · rintro ⟨a,b,c,d,e⟩ i
    rw [testRows]
    fin_cases i <;> simp [a,b,c,d,e]

def test {n : ℕ} (f : (Fin n → D) → ℕ) (i : Fin n) (t : Fin n → D) : Bool :=
  let j : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  let v := fun a b => f (setTwoQ t i j a b)
  v 1 0 == v 0 1 && v 1 1 == 0 && v 2 0 == v 1 2 && v 2 1 == v 0 2 && v 2 2 == v 0 0

lemma ring_of_test {n : ℕ} (hn : 2 ≤ n) (f : (Fin n → D) → ℕ)
    (w : Fin n → D) (hw : f w = 1)
    (ht : ∀ i t, test f i t = true) : IsFF1DPeriodicQ h n := by
  refine ⟨fun t => (f t : ℂ), ?_, ?_⟩
  · intro he
    have := congrFun he w
    simp [hw] at this
  · intro i
    let j : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩
    have hne : i ≠ j := by
      intro he
      have e := congrArg Fin.val he
      change i.val = (i.val+1)%n at e
      by_cases hi : i.val+1 < n
      · rw [Nat.mod_eq_of_lt hi] at e
        omega
      · rw [show i.val+1 = n by omega, Nat.mod_self] at e
        omega
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro t
    rw [mem]
    have e := ht i t
    simp only [test, Bool.and_eq_true, beq_iff_eq, and_assoc] at e
    simp only [sliceQ]
    exact ⟨by exact_mod_cast e.1, by exact_mod_cast e.2.1, by exact_mod_cast e.2.2.1,
      by exact_mod_cast e.2.2.2.1, by exact_mod_cast e.2.2.2.2⟩

def pairState (s : Fin 2 → D) : ℕ :=
  if 10*(s 0).val + (s 1).val ∈ [0,22] then 1 else 0

def tripleState (s : Fin 3 → D) : ℕ :=
  if 100*(s 0).val + 10*(s 1).val + (s 2).val ∈
      [0,1,10,22,100,122,202,212,220,221] then 1 else 0

def fourState (s : Fin 4 → D) : ℕ :=
  if 1000*(s 0).val + 100*(s 1).val + 10*(s 2).val + (s 3).val ∈
      [1,10,100,122,202,221,1000,1022,1212,1220,2012,2020,2102,2121,2201,2210] then 1 else 0

theorem per2 : IsFF1DPeriodicQ h 2 := by
  refine ring_of_test (by decide) pairState ![0,0] (by decide) ?_
  have he : ∀ (i : Fin 2) (a b : D), test pairState i ![a,b] = true := by decide +kernel
  intro i t
  have et : t = ![t 0,t 1] := by funext j; fin_cases j <;> rfl
  rw [et]
  exact he _ _ _

theorem per3 : IsFF1DPeriodicQ h 3 := by
  refine ring_of_test (by decide) tripleState ![0,0,0] (by decide) ?_
  have he : ∀ (i : Fin 3) (a b c : D), test tripleState i ![a,b,c] = true := by decide +kernel
  intro i t
  have et : t = ![t 0,t 1,t 2] := by funext j; fin_cases j <;> rfl
  rw [et]
  exact he _ _ _ _

set_option maxHeartbeats 1000000 in
theorem per4 : IsFF1DPeriodicQ h 4 := by
  refine ring_of_test (by decide) fourState ![0,0,0,1] (by decide) ?_
  have he : ∀ (i : Fin 4) (a b c d : D), test fourState i ![a,b,c,d] = true := by decide +kernel
  intro i t
  have et : t = ![t 0,t 1,t 2,t 3] := by funext j; fin_cases j <;> rfl
  rw [et]
  exact he _ _ _ _ _

/-! ## The degree-five obstruction -/

private def r0 : Poly3 := [(1,[1,0]),(-1,[0,1])]
private def r1 : Poly3 := [(1,[1,1])]
private def r2 : Poly3 := [(1,[2,0]),(-1,[1,2])]
private def r3 : Poly3 := [(1,[2,1]),(-1,[0,2])]
private def r4 : Poly3 := [(1,[2,2]),(-1,[0,0])]

private def init : List (ℕ × Poly3) := [(2,r0),(2,r1),(2,r2),(2,r3),(2,r4)]

private lemma patch (p : ℕ) (hp : p+2 ≤ 5) (s : Fin 5 → D) (a b : D) :
    patchWord s p [a,b] = setTwoQ s ⟨p,by omega⟩ ⟨p+1,by omega⟩ a b := by
  funext i
  simp only [patchWord,setTwoQ,List.length_cons,List.length_nil]
  by_cases h0 : i.val = p
  · simp [Fin.ext_iff,h0]
  by_cases h1 : i.val = p+1
  · simp [Fin.ext_iff,h1]
  have h2 : ¬ (p ≤ i.val ∧ i.val < p+2) := by omega
  simp [Fin.ext_iff, h2, h0, h1]

private def rules := [r0,r1,r2,r3,r4]

private def basis5 : ℕ → List (List D)
  | 0 => [[]]
  | 1 => [[0],[1],[2]]
  | 2 => [[0,0],[0,1],[0,2],[1,2]]
  | 3 => [[0,0,0],[0,0,1],[0,0,2],[0,1,2]]
  | 4 => [[0,0,0,0],[0,0,0,1],[0,0,0,2],[0,0,1,2]]
  | _ => [[0,0,0,0,0],[0,0,0,0,1],[0,0,0,0,2],[0,0,0,1,2]]

private lemma steps : ∀ k < 5,
    checkPrefixStep (rules.filterMap fun P => P.head?.map Prod.snd)
      (basis5 k) (basis5 (k+1)) = true := by
  intro k hk
  interval_cases k <;> decide

private lemma vanishes (ψ : QState 3 (Fin 5))
    (ht : ∀ (i d : ℕ) (P : Poly3), init[i]? = some (d,P) → SatisfiesPoly ψ d P)
    (w : List D) (hw : w ∈ basis5 5) : ψ (listToFin3 5 w) = 0 := by
  -- 002 = 222 = 200 = 120 = 112 = 0.
  have e : SatisfiesPoly ψ 3 [(1,[0,0,2])] := by
    refine satisfiesPoly_of_cert ψ 3 init ht
      [(-1,4,[],[2]),(1,4,[2],[]),(1,2,[],[0]),(1,2,[1],[]),(1,1,[],[2])]
      _ (by decide) (by decide)
  have hz (p : ℕ) (hp : p+3 ≤ 5) (s : Fin 5 → D) : ψ (patchWord s p [0,0,2]) = 0 := by
    simpa [evalPoly] using e p hp s
  have he (c : D) : ψ ![0,0,0,0,c] = 0 := by
    have ht4 := ht 4 2 r4 (by rfl) 2 (by decide) ![0,0,0,0,c]
    have h1 : patchWord ![0,0,0,0,c] 2 [2,2] = ![0,0,2,2,c] := by funext i; fin_cases i <;> rfl
    have h2 : patchWord ![0,0,0,0,c] 2 [0,0] = ![0,0,0,0,c] := by funext i; fin_cases i <;> rfl
    have h3 : patchWord ![0,0,0,2,c] 0 [0,0,2] = ![0,0,2,2,c] := by funext i; fin_cases i <;> rfl
    have h4 := hz 0 (by decide) ![0,0,0,2,c]
    rw [h3] at h4
    simpa [r4,evalPoly,h1,h2,h4] using ht4
  have hlast : ψ ![0,0,0,1,2] = 0 := by
    have h0 : SatisfiesPoly ψ 5 [(1,[0,0,0,1,2])] := by
      refine satisfiesPoly_of_cert ψ 5 init ht
        [(-1,0,[0,0],[2]),(-1,0,[0],[0,2]),(-1,0,[],[0,0,2]),
         (-1,4,[1,0],[2]),(1,4,[1,0,2],[]),(1,2,[1,0],[0]),(1,2,[1,0,1],[]),
         (1,1,[1,0],[2])] _ (by decide) (by decide)
    have ht5 := h0 0 (by decide) (fun _ => 0)
    have hp : patchWord (fun _ : Fin 5 => (0:D)) 0 [0,0,0,1,2] = ![0,0,0,1,2] := by decide
    simpa [evalPoly, hp] using ht5
  simp only [basis5, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact (congrArg ψ (show listToFin3 5 [0,0,0,0,0] = ![0,0,0,0,0] by decide)).trans (he 0)
  · exact (congrArg ψ (show listToFin3 5 [0,0,0,0,1] = ![0,0,0,0,1] by decide)).trans (he 1)
  · exact (congrArg ψ (show listToFin3 5 [0,0,0,0,2] = ![0,0,0,0,2] by decide)).trans (he 2)
  · exact (congrArg ψ (show listToFin3 5 [0,0,0,1,2] = ![0,0,0,1,2] by decide)).trans hlast

theorem no_open5 : ¬ IsFF1DOpenQ h 5 := by
  rintro ⟨ψ,hn,hψ⟩
  have hl (p : ℕ) (hp : p+2 ≤ 5) (s : Fin 5 → D) :
      (fun x : D × D => ψ (patchWord s p [x.1,x.2])) ∈ opKerQ h := by
    have hne : (⟨p,by omega⟩ : Fin 5) ≠ ⟨p+1,by omega⟩ := by intro e; have := congrArg Fin.val e; simp at this
    have ht := (applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ _ (by dsimp; omega)) s
    simp_rw [patch p hp]
    exact ht
  have h0 : SatisfiesPoly ψ 2 r0 := by
    intro p hp s
    simp [evalPoly, r0, ((mem _).mp (hl p hp s)).1]
  have h1 : SatisfiesPoly ψ 2 r1 := by
    intro p hp s
    simp [evalPoly, r1, ((mem _).mp (hl p hp s)).2.1]
  have h2 : SatisfiesPoly ψ 2 r2 := by
    intro p hp s
    simp [evalPoly, r2, ((mem _).mp (hl p hp s)).2.2.1]
  have h3 : SatisfiesPoly ψ 2 r3 := by
    intro p hp s
    simp [evalPoly, r3, ((mem _).mp (hl p hp s)).2.2.2.1]
  have h4 : SatisfiesPoly ψ 2 r4 := by
    intro p hp s
    simp [evalPoly, r4, ((mem _).mp (hl p hp s)).2.2.2.2]
  have ht : ∀ (i d : ℕ) (P : Poly3), init[i]? = some (d,P) → SatisfiesPoly ψ d P := by
    intro i d P hi
    have hi' : i < 5 := by
      by_contra hge
      rw [List.getElem?_eq_none (show init.length ≤ i from Nat.le_of_not_gt hge)] at hi
      contradiction
    interval_cases i <;>
      simp only [init,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Option.some.injEq,Prod.mk.injEq] at hi <;> rcases hi with ⟨rfl,rfl⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  apply hn
  refine state_eq_zero_of_gb_and_basis Fin.val ψ rules
    (List.all_eq_true.mp (by decide : rules.all (isValidRule Fin.val) = true))
    ?_ basis5 (by decide) steps (vanishes ψ ht)
  intro P hP
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end SharpFive

open scoped ComplexOrder

/-- The lower example even fails on the open five-site chain. -/
theorem qutrit_rank_five_1d_periodic_sharp_witness :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 5 ∧
      IsFF1DPeriodicQ h 2 ∧ IsFF1DPeriodicQ h 3 ∧ IsFF1DPeriodicQ h 4 ∧ ¬ IsFF1DOpenQ h 5 :=
  ⟨SharpFive.h, posSemidef_sumRankOneOpQ SharpFive.rows, SharpFive.rank,
    SharpFive.per2, SharpFive.per3, SharpFive.per4, SharpFive.no_open5⟩

end PU2
