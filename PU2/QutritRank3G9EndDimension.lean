module

public import PU2.QutritRank3G9EndSlices
public import PU2.QutritRank3G9ProductPath

@[expose] public section


/-!
# Four independent dimensions from two split ends

All double deletions on the right start on a. The opposite double
deletions end on b. A contraction killing a at the first site, followed
by reduction modulo b at the last site, kills both sets. It detects
the middle because there are no loops. If the dimension were at most
three, the two-dimensional right-deletion space would already exhaust
the kernel. Every left deletion would therefore start on a, forcing a
two-cycle across the first bond of the middle.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

open QEnd

def testEnds (x : V) (s : Config n) : State (n+2) →ₗ[ℂ] V where
  toFun Φ j := ev x (letter Φ (Fin.snoc s j))
  map_add' Φ Ψ := funext fun j => map_add (ev x) (letter Φ (Fin.snoc s j))
    (letter Ψ (Fin.snoc s j))
  map_smul' c Φ := funext fun j => map_smul (ev x) c (letter Φ (Fin.snoc s j))

lemma testEnds_eq (x : V) (s : Config n) (Φ : State (n+2)) :
    testEnds x s Φ = ∑ i, x i • finalSite Φ (Fin.cons i s) := by
  funext j
  change ∑ i, x i * Φ (Fin.cons i (Fin.snoc s j)) = _
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change _ = x i * Φ (Fin.snoc (Fin.cons i s) j)
  rw [snoc_cons]

namespace Trim
variable (T : Trim h n)

lemma separate (F : FinCase h) :
    ∃ x, ev x T.a = 0 ∧ ∃ s : Config n, testEnds x s T.mid ∉ ray T.b := by
  obtain ⟨c,hc⟩ := exists_nonzero_config T.nm
  let u := letter T.mid (Fin.tail c)
  have hu : u ≠ 0 := by
    intro he
    have ht := congrFun he (c 0)
    change T.mid (Fin.cons (c 0) (Fin.tail c)) = 0 at ht
    exact hc (by rwa [Fin.cons_self_tail] at ht)
  have hne : ray u ≠ ray T.a := fun hr =>
    no_loop F.finite T.ha (ray_transfer (S := succ h T.a) hr (T.first_ok _))
  obtain ⟨x,hx,ha⟩ := sep_eval (li_of_ne_ray hu T.ha hne)
  let s := Fin.init (Fin.tail c)
  have hn : testEnds x s T.mid ≠ 0 := by
    intro he
    apply hx
    have ht := congrFun he (Fin.tail c (Fin.last n))
    change ev x (letter T.mid (Fin.snoc (Fin.init (Fin.tail c))
      (Fin.tail c (Fin.last n)))) = 0 at ht
    rwa [Fin.snoc_init_self] at ht
  have hp : testEnds x s T.mid ∈ pred h T.b := by
    rw [testEnds_eq]
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (T.last_ok _)
  exact ⟨x,ha,s,fun hm => no_loop F.finite T.hb (ray_transfer (ray_of_mem hn hm) hp)⟩

lemma left_cut (hx : ev x T.a = 0) (s : Config n) :
    B T.left ≤ (ray T.b).comap (testEnds x s) := by
  rw [B,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have he : testEnds x s (back T.left i) = 0 := by
    funext j
    have hl := T.left_ray i (Fin.snoc s j)
    exact LinearMap.mem_ker.mp ((ray_le_iff _ (LinearMap.ker (ev x))).mpr
      (LinearMap.mem_ker.mpr hx) hl)
  change testEnds x s (back T.left i) ∈ ray T.b
  rw [he]
  exact Submodule.zero_mem _

lemma right_cut (x : V) (s : Config n) (i : Fin 3) :
    testEnds x s (front T.right i) ∈ ray T.b := by
  rw [testEnds_eq]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  apply Submodule.mem_span_singleton.mpr
  refine ⟨T.mid (Fin.cons i (Fin.cons k s)),?_⟩
  funext l
  change T.mid (Fin.cons i (Fin.cons k s)) * T.b l =
    T.right (Fin.cons i (Fin.snoc (Fin.cons k s) l))
  rw [← snoc_cons,T.last]

lemma opposite (F : FinCase h) (h₂ : 2 ≤ Module.finrank ℂ (B T.left))
    (h₃ : hilb h (n+2) ≤ 3) (i : Fin 3) :
    front T.right i ∈ B T.left := by
  obtain ⟨x,hx,s,hs⟩ := T.separate F
  let G := GroundSpace1DOpenQ h (n+2)
  let L := G ⊓ (ray T.b).comap (testEnds x s)
  have hl : L < G := lt_of_le_of_ne inf_le_left (fun he =>
    hs (show T.mid ∈ L from he.symm ▸ T.gm).2)
  have hr : Module.finrank ℂ L < 3 :=
    (Submodule.finrank_lt_finrank_of_lt hl).trans_le h₃
  have hs' : B T.left ≤ L := le_inf (B_le T.gl) (T.left_cut hx s)
  have eq := Submodule.eq_of_le_of_finrank_eq hs'
    (le_antisymm (Submodule.finrank_mono hs') ((Nat.le_of_lt_succ hr).trans h₂))
  rw [eq]
  exact ⟨cons_mem_groundSpace1DOpenQ T.gr i,
    T.right_cut x s i⟩

lemma left_members {ψ : State (n+2)} (hm : ψ ∈ B T.left) (s : Config (n+1)) :
    letter ψ s ∈ ray T.a := by
  let f : State (n+2) →ₗ[ℂ] V := {
    toFun := fun Φ => letter Φ s
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he : B T.left ≤ (ray T.a).comap f := by
    rw [B,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact T.left_ray i _
  exact he hm

lemma second_ray (F : FinCase h) (h₂ : 2 ≤ Module.finrank ℂ (B T.left))
    (h₃ : hilb h (n+2) ≤ 3) (s : Config n) (i : Fin 3) :
    rowAt i (firstPair T.mid s) ∈ ray T.a := by
  obtain ⟨j,hj⟩ := pick_entry T.hb
  apply ((ray T.a).smul_mem_iff hj).mp
  have he : T.b j • rowAt i (firstPair T.mid s) = letter (front T.right i) (Fin.snoc s j) := by
    funext k
    change T.b j * T.mid (Fin.cons i (Fin.cons k s)) =
      T.right (Fin.cons i (Fin.cons k (Fin.snoc s j)))
    rw [← snoc_cons,← snoc_cons,T.last,mul_comm]
  rw [he]
  exact T.left_members (T.opposite F h₂ h₃ i) _

/-- Four dimensions suffice for the contradiction at the penultimate
deletion. The argument does not require a bound on the number of branches. -/
theorem four (F : FinCase h) (K : Initial (revOp h)) (hp : NoPath h (n+3))
    (T : Trim h n) : 4 ≤ hilb h (n+2) := by
  by_contra! hh
  obtain ⟨s,hs⟩ := exists_nonzero_config T.nm
  let t := Fin.tail (Fin.tail s)
  obtain ⟨v,hv⟩ := row_direction (T.second_ray F (T.two K hp) (Nat.le_of_lt_succ hh) t)
  have hn : v ≠ 0 := by
    intro he
    have h₀ := congrFun hv (s 0,Fin.tail s 0)
    rw [he,tensor_zero_l] at h₀
    change T.mid (Fin.cons (s 0) (Fin.cons (Fin.tail s 0) (Fin.tail (Fin.tail s)))) = 0 at h₀
    exact hs (by rwa [Fin.cons_self_tail,Fin.cons_self_tail] at h₀)
  have hk := firstPair_mem T.gm t
  rw [hv] at hk
  obtain ⟨i,hi⟩ := pick_entry T.ha
  have hc : letter T.mid (Fin.cons i t) = T.a i • v :=
    funext fun k => (congrFun hv (k,i)).trans (mul_comm _ _)
  have hm := T.first_ok (Fin.cons i t)
  rw [hc,Submodule.smul_mem_iff _ hi] at hm
  exact no_two_cycle F.finite T.ha hn hm hk

end Trim

theorem free_initial (F : Nine h) (H : Initial h) (K : Initial (revOp h))
    (hs : ¬ NoSucc h) (hp : ¬ NoPred h) (P : NoProducts h) : ¬ IsFF1DOpenQ h 14 := by
  intro hf
  obtain ⟨a,ha,ha'⟩ := branch_exists hs
  obtain ⟨b,hb,hb'⟩ := branch_exists (mt (noSucc_rev h).mp hp)
  obtain ⟨q,C⟩ := (fan_of F.toFinCase ha ha').arc (P.empty a)
  obtain ⟨r,D⟩ := (fan_of F.reverse.toFinCase hb hb').arc (P.reverse.empty b)
  obtain ⟨N,hN,L⟩ := F.toFinCase.last_ge hf
  obtain ⟨n,rfl⟩ : ∃ n, N = n+4 := ⟨N-4,by omega⟩
  obtain ⟨h₂,h₃⟩ := free_tail F H K P C D L hN
  rw [show n+4-1 = n+3 by omega] at h₂
  rw [show n+4-2 = n+2 by omega] at h₃
  obtain ⟨T⟩ := trim_of_small_tail F.toFinCase (by omega) L.alive h₂.le h₃.le
  have hl := T.four F.toFinCase K ((C.no_path_ten H).later (by omega))
  omega

theorem zero_height (F : Nine h) (H : Initial h) (K : Initial (revOp h)) :
    ¬ IsFF1DOpenQ h 14 := by
  intro hf
  rcases F.long_cases hf with ⟨hp,hs⟩|L|L
  · by_cases he : ∃ x y, Factor h x y
    · obtain ⟨x,y,P⟩ := he
      exact product_initial F H K hs hp P hf
    exact free_initial F H K hs hp (F.toFinCase.no_products he) hf
  · obtain ⟨x,hx,hb,he⟩ := L.low
    exact H x hx hb ((hasSucc_rev _ _).mp (starts_source he))
  obtain ⟨x,hx,hb,he⟩ := L.low
  exact K x hx hb ((hasSucc_rev _ _).mp (starts_source he))

end
end PU2.QR3.G9
