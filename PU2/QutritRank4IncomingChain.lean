module

public import PU2.QutritRank4ReversePencil

@[expose] public section


/-!
# Three incoming edges before the branching plane

After applying the equation of Y to the final site, every penultimate
bond has rows in a fixed line with no predecessor. Thus it vanishes.
The next-to-last site lies along a, and all earlier sites are then
directed by predecessor uniqueness.
-/

namespace PU2
namespace QBranch
open QBoundary QPoly
open scoped BigOperators Matrix
noncomputable section

variable {d n : ℕ}

lemma twice_rev (h : TwoQuditOp d) : revOp (revOp h) = h := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [revOp]

def reverseWord (ψ : QState d (Fin n)) : QState d (Fin n) :=
  fun t => ψ (fun i => t i.rev)

lemma reverseWord_twice (ψ : QState d (Fin n)) : reverseWord (reverseWord ψ) = ψ := by
  funext t
  simp [reverseWord]

lemma reverseWord_ne {ψ : QState d (Fin n)} (hψ : ψ ≠ 0) : reverseWord ψ ≠ 0 := by
  intro he
  have ht := congrArg reverseWord he
  rw [reverseWord_twice] at ht
  exact hψ ht

lemma reverseWord_ground {h : TwoQuditOp d} {ψ : QState d (Fin n)}
    (hψ : ψ ∈ GroundSpace1DOpenQ (revOp h) n) :
    reverseWord ψ ∈ GroundSpace1DOpenQ h n := by
  have hu := rev_mem_gs_b4 hψ
  rw [twice_rev] at hu
  exact hu

lemma rev_snoc (t : Fin n → Fin d) (b : Fin d) :
    (fun i : Fin (n+1) => Fin.snoc (α := fun _ => Fin d) t b i.rev) =
      Fin.cons b (fun i => t i.rev) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · have he : (0 : Fin (n+1)).rev = Fin.last n := by ext; simp [Fin.rev]
    rw [he,Fin.snoc_last,Fin.cons_zero]
  · intro j
    have he : j.succ.rev = j.rev.castSucc := by ext; simp [Fin.rev]
    rw [he,Fin.snoc_castSucc,Fin.cons_succ]

/-- A last-restricted word in the original orientation. -/
def Ends (ψ : QState d (Fin (n+1))) (z : Qudit d) : Prop :=
  ∀ t : Fin n → Fin d, ∑ b, z b * ψ (Fin.snoc t b) = 0

lemma ends_of_reverse {h : TwoQuditOp d} {z : Qudit d}
    {Φ : GroundSpace1DOpenQ (revOp h) (n+1)} (he : Φ ∈ D (revOp h) (n+1) z) :
    Ends (reverseWord Φ.val) z := by
  intro t
  simp only [reverseWord,rev_snoc]
  exact (mem_D_iff _ _ _ _).mp he _

lemma ends_exists {h : TwoQuditOp d} {z : Qudit d}
    (he : 0 < Module.finrank ℂ (D (revOp h) (n+1) z)) :
    ∃ ψ ∈ GroundSpace1DOpenQ h (n+1), ψ ≠ 0 ∧ Ends ψ z := by
  have hn : D (revOp h) (n+1) z ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at he
    omega
  obtain ⟨Φ,hΦ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨_,reverseWord_ground Φ.property,reverseWord_ne
    (fun h => hne (Subtype.ext h)),ends_of_reverse hΦ⟩

lemma Ends.lastPair {ψ : QState d (Fin (n+2))} {z : Qudit d} (he : Ends ψ z)
    (t : Fin n → Fin d) : lastEval z (QBoundary.lastPair ψ t) = 0 :=
  funext fun i => he (Fin.snoc t i)

def contracted (ψ : QState d (Fin (n+1))) (v : Qudit d) : QState d (Fin n) :=
  fun s => ∑ b, v b * ψ (Fin.snoc s b)

lemma ends_iff {z : Qudit d} {ψ : QState d (Fin (n+1))} :
    Ends ψ z ↔ contracted ψ z = 0 :=
  ⟨fun he => funext he,fun he t => congrFun he t⟩

lemma contracted_ground {h : TwoQuditOp d} {ψ : QState d (Fin (n+1))}
    (hm : ψ ∈ GroundSpace1DOpenQ h (n+1)) (v : Qudit d) :
    contracted ψ v ∈ GroundSpace1DOpenQ h n := by
  have he : contracted ψ v = ∑ i : Fin d, v i • QEnd.back ψ i := by
    ext t
    simp [contracted,Finset.sum_apply,QEnd.back]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (snoc_mem_groundSpace1DOpenQ hm i)

lemma contracted_lastPair (ψ : QState d (Fin (n+3))) (v : Qudit d)
    (t : Fin n → Fin d) (i : Fin d) :
    (fun j => lastPair (contracted ψ v) t (i,j)) =
      lastEval v (lastPair ψ (Fin.snoc t i)) := rfl

lemma site_penult (ψ : QState 3 (Fin (n+2))) (s : Fin (n+2) → Fin 3) :
    site ψ (Fin.last n).castSucc s =
      colAt (s (Fin.last (n+1))) (lastPair ψ (Fin.init (Fin.init s))) := by
  funext a
  change ψ (Function.update s (Fin.last n).castSucc a) =
    ψ (Fin.snoc (Fin.snoc (Fin.init (Fin.init s)) a) (s (Fin.last (n+1))))
  apply congrArg ψ
  funext k
  refine Fin.lastCases ?_ ?_ k
  · rw [Function.update_of_ne (Fin.castSucc_lt_last _).ne',Fin.snoc_last]
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · rw [Function.update_self,Fin.snoc_castSucc,Fin.snoc_last]
    · intro i
      rw [Function.update_of_ne ((Fin.castSucc_injective _).ne
        (Fin.castSucc_lt_last i).ne),Fin.snoc_castSucc,Fin.snoc_castSucc]
      rfl

namespace Fork
variable {h : TwoQuditOp 3} {P : Fork h}

namespace Last

lemma contracted_zero (L : P.Last) {ψ : QState 3 (Fin (n+3))}
    (hm : ψ ∈ GroundSpace1DOpenQ h (n+3)) (he : Ends ψ L.z) (t : Fin n → Fin 3) :
    lastPair (contracted ψ P.ell) t = 0 := by
  apply L.vanish_rows (lastPair_mem (contracted_ground hm _) _)
  intro i
  have hv : rowAt i (lastPair (contracted ψ P.ell) t) =
      lastEval P.ell (lastPair ψ (Fin.snoc t i)) := contracted_lastPair ψ P.ell t i
  rw [hv]
  exact L.image_line (lastPair_mem hm _) (he.lastPair _)

lemma ends_ell (L : P.Last) {ψ : QState 3 (Fin (n+3))}
    (hm : ψ ∈ GroundSpace1DOpenQ h (n+3)) (he : Ends ψ L.z) : Ends ψ P.ell := by
  intro t
  have h0 := congrFun (L.contracted_zero hm he (Fin.init (Fin.init t)))
    ((Fin.init t) (Fin.last n), t (Fin.last (n+1)))
  change contracted ψ P.ell
    (Fin.snoc (Fin.snoc (Fin.init (Fin.init t)) ((Fin.init t) (Fin.last n)))
      (t (Fin.last (n+1)))) = 0 at h0
  rw [Fin.snoc_init_self,Fin.snoc_init_self] at h0
  exact h0

lemma penult_line (L : P.Last) {ψ : QState 3 (Fin (n+3))}
    (hm : ψ ∈ GroundSpace1DOpenQ h (n+3)) (he : Ends ψ L.z)
    (s : Fin (n+3) → Fin 3) : site ψ (Fin.last (n+1)).castSucc s ∈ ray P.a := by
  rw [site_penult]
  exact L.column (lastPair_mem hm _) (he.lastPair _) ((L.ends_ell hm he).lastPair _) _

lemma penult_directed (L : P.Last) {ψ : QState 3 (Fin (n+3))}
    (hm : ψ ∈ GroundSpace1DOpenQ h (n+3)) (he : Ends ψ L.z)
    {s : Fin (n+3) → Fin 3} (hs : ψ s ≠ 0) :
    Directed ψ s (Fin.last (n+1)).castSucc := by
  have hr := ray_of_mem (site_ne hs _) (L.penult_line hm he s)
  intro t
  apply Submodule.mem_span_singleton.mp
  change _ ∈ ray (site ψ _ s)
  rw [hr]
  exact L.penult_line hm he t

end Last

/-- The ordered chain is r → s → x → a → Y. -/
structure Chain (P : Fork h) where
  r : V
  s : V
  nr : r ≠ 0
  ns : s ≠ 0
  rs : tensorVecQ r s ∈ opKerQ h
  sx : tensorVecQ s P.x ∈ opKerQ h

lemma chain_of_ends (L : P.Last) {ψ : QState 3 (Fin 5)}
    (hm : ψ ∈ GroundSpace1DOpenQ h 5) (he : Ends ψ L.z) (hn : ψ ≠ 0) :
    Nonempty P.Chain := by
  obtain ⟨t,ht⟩ : ∃ t, ψ t ≠ 0 := by
    by_contra! h0
    exact hn (funext h0)
  have d₃ : Directed ψ t 3 := L.penult_directed (n := 2) hm he ht
  have d₂ : Directed ψ t 2 := directed_left P.hp hm ht 2 (by decide) d₃
  have d₁ : Directed ψ t 1 := directed_left P.hp hm ht 1 (by decide) d₂
  have h₂ : tensorVecQ (site ψ 2 t) P.a ∈ opKerQ h :=
    ray_edge (edge_from_directed hm ht 2 (by decide) d₃ t) rfl
      (ray_of_mem (site_ne ht _) (L.penult_line (n := 2) hm he t))
  have hx := ray_pred P.hp (site_ne ht 2) P.na P.nx h₂ P.xa
  exact ⟨⟨_,_,site_ne ht 0,site_ne ht 1,
    edge_from_directed hm ht 0 (by decide) d₁ t,
    ray_edge (edge_from_directed hm ht 1 (by decide) d₂ t) rfl hx⟩⟩

theorem chain_exists (P : Fork h) (hd : DescentProfile h) : Nonempty P.Chain := by
  obtain ⟨L⟩ := P.last_exists
  obtain ⟨ψ,hm,hn,he⟩ := ends_exists (n := 4) (positive_reverse P hd L.z)
  exact chain_of_ends L hm he hn

namespace Chain

lemma rs_li (C : P.Chain) : LinearIndependent ℂ ![C.r,C.s] :=
  edge_li P.hn C.nr C.ns C.rs

lemma sx_li (C : P.Chain) : LinearIndependent ℂ ![C.s,P.x] :=
  edge_li P.hn C.ns P.nx C.sx

lemma sa_li (C : P.Chain) : LinearIndependent ℂ ![C.s,P.a] := by
  apply li_of_ne_ray C.ns P.na
  intro he
  exact no_two_cycle P.hn P.nx P.na P.xa (ray_edge C.sx he rfl)

lemma ra_li (C : P.Chain) : LinearIndependent ℂ ![C.r,P.a] := by
  apply li_of_ne_ray C.nr P.na
  intro he
  exact no_three_cycle P.hn C.ns P.nx P.na C.sx P.xa (ray_edge C.rs he rfl)

lemma rx_li (C : P.Chain) : LinearIndependent ℂ ![C.r,P.x] := by
  apply li_of_ne_ray C.nr P.nx
  intro he
  exact no_two_cycle P.hn C.ns P.nx C.sx (ray_edge C.rs he rfl)

lemma s_out (C : P.Chain) : C.s ∉ P.Y.space :=
  fun he => no_three_cycle P.hn C.ns P.nx P.na C.sx P.xa (P.edge_Y.mp he)

lemma s_not_X (C : P.Chain) : C.s ∉ P.X.space := by
  intro hm
  obtain ⟨y,hy,hx,hy'⟩ := plane_intersection P.X.rank.ge P.Y.rank.ge
  have hli := triple_products C.sa_li (pairLI_flip P.ax_li) (pairLI_flip P.ax_li) hy
  let S := opKerQ h ⊓ tensorSubspace P.X.space P.X.space
  have hsx : tensorVecQ C.s P.x ∈ S := ⟨C.sx,tensor_mem hm P.x_X⟩
  have hxa : tensorVecQ P.x P.a ∈ S := ⟨P.xa,tensor_mem P.x_X P.a_X⟩
  have hay : tensorVecQ P.a y ∈ S := ⟨P.edge_Y.mp hy',tensor_mem P.a_X hx⟩
  exact (by decide : ¬ 3 ≤ 2) ((rank_of_triple hli hsx hxa hay).trans
    (binary_kernel_bound P.hn P.X.space P.X.rank))

lemma three_cancel (C : P.Chain) (a b c : ℂ)
    (he : a • C.s + b • P.x + c • P.a = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : a = 0 := by
    by_contra hn
    apply C.s_not_X
    apply (P.X.space.smul_mem_iff hn).mp
    rw [add_assoc] at he
    rw [eq_neg_of_add_eq_zero_left he]
    exact P.X.space.neg_mem (P.X.space.add_mem (P.X.space.smul_mem _ P.x_X)
      (P.X.space.smul_mem _ P.a_X))
  rw [ha,zero_smul,zero_add] at he
  exact ⟨ha,LinearIndependent.pair_iff.mp (pairLI_flip P.ax_li) _ _ he⟩

lemma sxa_li (C : P.Chain) : LinearIndependent ℂ ![C.s,P.x,P.a] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  rw [Fin.sum_univ_three] at hf
  obtain ⟨h₀,h₁,h₂⟩ := C.three_cancel _ _ _ hf
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

lemma succ_r (C : P.Chain) : succ h C.r = ray C.s :=
  eq_line_of_rank_le_one (P.only C.nr (ne_ray_of_li C.ra_li)) C.ns ((mem_succ _ _ _).mpr C.rs)

lemma succ_s (C : P.Chain) : succ h C.s = ray P.x :=
  eq_line_of_rank_le_one (P.only C.ns (ne_ray_of_li C.sa_li)) P.nx ((mem_succ _ _ _).mpr C.sx)


/-- Projecting off a leaves three independent second directions. The
first-pair contributions can thus be separated even when r lies in the
span of two of the other sources. -/
lemma pair_cancel (C : P.Chain) {b c d : ℂ} {y : V}
    (he : b • tensorVecQ C.r C.s + c • tensorVecQ C.s P.x +
      d • tensorVecQ P.x P.a + tensorVecQ P.a y = 0) :
    b = 0 ∧ c = 0 ∧ d = 0 ∧ y = 0 := by
  have hh (z : V) (hz : ev z P.a = 0) :
      b * ev z C.r = 0 ∧ c * ev z C.s = 0 ∧ d * ev z P.x = 0 := by
    have hx := congrArg (firstEval z) he
    simp only [map_add,map_smul,map_zero,firstEval_tensor,hz,zero_smul,add_zero,
      smul_smul] at hx
    exact C.three_cancel _ _ _ hx
  obtain ⟨z₁,h₁,h₁'⟩ := sep_eval C.ra_li
  obtain ⟨z₂,h₂,h₂'⟩ := sep_eval C.sa_li
  obtain ⟨z₃,h₃,h₃'⟩ := sep_eval (pairLI_flip P.ax_li)
  have hb := (mul_eq_zero.mp (hh z₁ h₁').1).resolve_right h₁
  have hc := (mul_eq_zero.mp (hh z₂ h₂').2.1).resolve_right h₂
  have hd := (mul_eq_zero.mp (hh z₃ h₃').2.2).resolve_right h₃
  simp only [hb,hc,hd,zero_smul,zero_add] at he
  exact ⟨hb,hc,hd,Classical.byContradiction fun hn => tensor_ne_zero P.na hn he⟩

end Chain

lemma succ_x (P : Fork h) : succ h P.x = ray P.a :=
  eq_line_of_rank_le_one (P.only P.nx (ne_ray_of_li (pairLI_flip P.ax_li)))
    P.na ((mem_succ _ _ _).mpr P.xa)

theorem late_chain (P : Fork h) (hd : DescentProfile h) :
    ∃ r s, r ≠ 0 ∧ s ≠ 0 ∧ tensorVecQ r s ∈ opKerQ h ∧
      tensorVecQ s P.x ∈ opKerQ h ∧ LinearIndependent ℂ ![s,P.x,P.a] := by
  obtain ⟨C⟩ := P.chain_exists hd
  exact ⟨C.r,C.s,C.nr,C.ns,C.rs,C.sx,C.sxa_li⟩

end Fork
end
end QBranch
end PU2
