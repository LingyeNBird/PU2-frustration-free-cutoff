module

public import PU2.QutritRank4EndSupports
public import PU2.QutritRank4BranchSpaces
public import PU2.QutritRank4BoundaryPair

@[expose] public section


/-!
# From an end factor or a one-dimensional boundary to a product path

Use the one-site vectors at a single nonzero coordinate. If the right
site of a pair always lies in a fixed line, the left site is forced
into the corresponding predecessor space, for every background.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix
open QEnd QBoundary

noncomputable section

variable {d n : ℕ} {h : TwoQuditOp d}

/-- A path on n sites with nonzero vector representatives. -/
structure Path (h : TwoQuditOp d) (n : ℕ) where
  v : Fin n → Qudit d
  nz : ∀ i, v i ≠ 0
  edge : ∀ (i : Fin n) (hi : i.val+1 < n), tensorVecQ (v i) (v ⟨i.val+1,hi⟩) ∈ opKerQ h

def site (ψ : QState d (Fin n)) (i : Fin n) (s : Fin n → Fin d) : Qudit d :=
  fun a => ψ (Function.update s i a)

lemma site_self (ψ : QState d (Fin n)) (i : Fin n) (s : Fin n → Fin d) :
    site ψ i s (s i) = ψ s := by
  simp [site]

lemma site_ne {ψ : QState d (Fin n)} {s : Fin n → Fin d} (hs : ψ s ≠ 0)
    (i : Fin n) : site ψ i s ≠ 0 := by
  intro he
  exact hs ((site_self ψ i s).symm.trans (congrFun he _))

/-- Every one-letter slice at i is along its direction at s. -/
def Directed (ψ : QState d (Fin n)) (s : Fin n → Fin d) (i : Fin n) : Prop :=
  ∀ t, ∃ c : ℂ, c • site ψ i s = site ψ i t

lemma slice_first_row (ψ : QState d (Fin n)) {i j : Fin n} (hne : i ≠ j)
    (t : Fin n → Fin d) (a b : Fin d) :
    sliceQ ψ i j t (a,b) = site ψ j (Function.update t i a) b := by
  apply congrArg ψ
  funext k
  by_cases hi : k = i
  · subst k
    simp [setTwoQ,hne]
  by_cases hj : k = j
  · subst k
    simp [setTwoQ,Ne.symm hne]
  simp [setTwoQ,hi,hj]

lemma first_from_slice (ψ : QState d (Fin n)) {i j : Fin n} (hne : i ≠ j)
    (t : Fin n → Fin d) (a : Fin d) :
    site ψ i t a = sliceQ ψ i j t (a,t j) := by
  rw [slice_first_row ψ hne]
  unfold site
  have he : (Function.update t i a) j = t j := Function.update_of_ne (Ne.symm hne) _ _
  rw [← he, Function.update_eq_self]

lemma edge_from_directed {ψ : QState d (Fin n)}
    (hψ : ψ ∈ GroundSpace1DOpenQ h n)
    {s : Fin n → Fin d} (_hs : ψ s ≠ 0)
    (i : Fin n) (hi : i.val+1 < n)
    (hdir : Directed ψ s ⟨i.val+1,hi⟩) (t : Fin n → Fin d) :
    tensorVecQ (site ψ i t) (site ψ ⟨i.val+1,hi⟩ s) ∈ opKerQ h := by
  let j : Fin n := ⟨i.val+1,hi⟩
  have hij : i ≠ j := by
    intro e
    have := congrArg Fin.val e
    simp [j] at this
  have hm := (applyTwoSiteQ_eq_zero_iff h hij ψ).mp (hψ i hi) t
  have he : tensorVecQ (site ψ i t) (site ψ j s) =
      site ψ j s (t j) • sliceQ ψ i j t := by
    ext ⟨a,b⟩
    obtain ⟨c,hc⟩ := hdir (Function.update t i a)
    change c • site ψ j s = site ψ j (Function.update t i a) at hc
    rw [tensorVecQ,first_from_slice ψ hij, slice_first_row ψ hij]
    simp only [Pi.smul_apply, smul_eq_mul, slice_first_row ψ hij, ← hc]
    ring
  exact he.symm ▸ (opKerQ h).smul_mem _ hm

lemma directed_left (hp : NoPred h) {ψ : QState d (Fin n)}
    (hψ : ψ ∈ GroundSpace1DOpenQ h n)
    {s : Fin n → Fin d} (hs : ψ s ≠ 0)
    (i : Fin n) (hi : i.val+1 < n)
    (hdir : Directed ψ s ⟨i.val+1,hi⟩) : Directed ψ s i := by
  intro t
  exact pred_unique hp (site_ne hs i) (site_ne hs ⟨i.val+1,hi⟩)
    (edge_from_directed hψ hs i hi hdir s) (edge_from_directed hψ hs i hi hdir t)

lemma directed_last {ψ : QState d (Fin (n+1))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+1))
    {s : Fin (n+1) → Fin d} (hs : ψ s ≠ 0)
    (hd : Module.finrank ℂ (B ψ) ≤ 1) :
    Directed ψ s (Fin.last n) := by
  have hne : ψ ≠ 0 := fun he => hs (congrFun he s)
  obtain ⟨Φ,_,_,v,_,hv⟩ := final_factor hψ hne hd
  have he (t : Fin (n+1) → Fin d) : site ψ (Fin.last n) t = Φ (Fin.init t) • v := by
    funext c
    change ψ (Function.update t (Fin.last n) c) = Φ (Fin.init t) * v c
    rw [← hv]
    apply congrArg ψ
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro k
      rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne,Fin.snoc_castSucc]
      rfl
  have hx : Φ (Fin.init s) ≠ 0 := by
    intro h0
    exact site_ne hs (Fin.last n) (by rw [he,h0,zero_smul])
  intro t
  refine ⟨Φ (Fin.init t) / Φ (Fin.init s),?_⟩
  rw [he, he, smul_smul, div_mul_cancel₀ _ hx]

lemma all_directed (hp : NoPred h) {ψ : QState d (Fin (n+1))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+1))
    {s : Fin (n+1) → Fin d} (hs : ψ s ≠ 0)
    (hd : Module.finrank ℂ (B ψ) ≤ 1) :
    ∀ i, Directed ψ s i := by
  have aux (k : ℕ) (hk : k ≤ n) : Directed ψ s ⟨n-k,by omega⟩ := by
    induction k with
    | zero => exact directed_last hψ hs hd
    | succ k ih =>
      refine directed_left hp hψ hs _ (by simp; omega) ?_
      convert ih (by omega) using 1
      exact Fin.ext (by simp; omega)
  intro i
  convert aux (n-i.val) (by omega) using 1
  exact Fin.ext (by simp; omega)

/-- Extraction retains the prescribed first ray at a nonzero background. -/
def pathOfSplit (hp : NoPred h) {ψ : QState d (Fin (n+1))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+1))
    {s : Fin (n+1) → Fin d} (hs : ψ s ≠ 0)
    (hd : Module.finrank ℂ (B ψ) ≤ 1) : Path h (n+1) where
  v i := site ψ i s
  nz := site_ne hs
  edge i hi := edge_from_directed hψ hs i hi
    (all_directed hp hψ hs hd ⟨i.val+1,hi⟩) s

lemma exists_nonzero_config {ψ : QState d (Fin n)} (hne : ψ ≠ 0) :
    ∃ s, ψ s ≠ 0 := by
  by_contra! he
  exact hne (funext he)

lemma site_zero_mem {ψ : GroundSpace1DOpenQ h (n+1)} {z : Qudit d}
    (hd : ψ ∈ D h (n+1) z) (s : Fin (n+1) → Fin d) :
    ev z (site ψ.val 0 s) = 0 := by
  have he (a : Fin d) :
      Function.update s 0 a = Fin.cons a (Fin.tail s) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro k
      simp [Fin.tail]
  simp only [ev_apply, site, he]
  exact (mem_D_iff h n z ψ).mp hd (Fin.tail s)

lemma back_sub_cut {ψ : GroundSpace1DOpenQ h (n+2)} {z : Qudit d}
    (hd : ψ ∈ D h (n+2) z) :
    B ψ.val ≤ (D h (n+1) z).map (GroundSpace1DOpenQ h (n+1)).subtype := by
  rw [B,Submodule.span_le]
  rintro _ ⟨c,rfl⟩
  exact ⟨dropLast h (n+1) c ψ, (D_slices h n z ψ).mp hd c, rfl⟩

theorem path_of_restricted (hp : NoPred h) {z : Qudit d}
    (hprev : Module.finrank ℂ (D h (n+1) z) ≤ 1) (hnext : D h (n+2) z ≠ ⊥) :
    ∃ p : Path h (n+2), ev z (p.v 0) = 0 := by
  obtain ⟨ψ,hψ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnext
  have hb := (Submodule.finrank_mono (back_sub_cut hψ)).trans
    ((Submodule.finrank_map_le _ _).trans hprev)
  obtain ⟨s,hs⟩ := exists_nonzero_config (ψ := ψ.val) (fun h0 => hne (Subtype.ext h0))
  exact ⟨pathOfSplit hp ψ.2 hs hb, site_zero_mem hψ s⟩

theorem dim_zero_of_no_path (hp : NoPred h) {z : Qudit d}
    (hprev : Module.finrank ℂ (D h (n+1) z) ≤ 1)
    (hmiss : ∀ p : Path h (n+2), ev z (p.v 0) ≠ 0) :
    dim h (n+2) = 0 := by
  apply (dim_zero_iff h (n+2)).mpr
  refine ⟨z,?_⟩
  by_contra hne
  obtain ⟨p,he⟩ := path_of_restricted hp hprev hne
  exact hmiss p he

theorem path_of_small_end {g : TwoQuditOp 3} (hp : NoPred g) (hn4 : 4 ≤ n)
    (hff : IsFF1DOpenQ g (n+2))
    (hsmall : Module.finrank ℂ (GroundSpace1DOpenQ g n) ≤ 4)
    (h₂ : Module.finrank ℂ (GroundSpace1DOpenQ g (n+1)) ≤ 2)
    (hn : ¬ ∀ L, IsFF1DOpenQ g L) : Nonempty (Path g (n+2)) := by
  obtain ⟨ψ,hne,hψ⟩ := hff
  obtain ⟨s,hs⟩ := exists_nonzero_config hne
  exact ⟨pathOfSplit hp hψ hs (split_ends hn4 hψ hne hsmall h₂ hn).2⟩


theorem ff_of_closed_vertices (S : Set (Qudit d)) (hs : S.Nonempty)
    (hn : ∀ u ∈ S, u ≠ 0) (hstep : ∀ u ∈ S, ∃ v ∈ S, tensorVecQ u v ∈ opKerQ h) :
    ∀ L, IsFF1DOpenQ h L := by
  let E : Set (Qudit d × Qudit d) :=
    {p | p.1 ∈ S ∧ p.2 ∈ S ∧ tensorVecQ p.1 p.2 ∈ opKerQ h}
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv,huv⟩ := hstep _ hu
  refine segre_self_proj_ff h E ⟨(u,v),hu,hv,huv⟩ ?_ (fun _ hp => hp.2.2) ?_
  · exact fun p hp => ⟨hn p.1 hp.1, hn p.2 hp.2.1⟩
  · intro p hp
    obtain ⟨w,hw,he⟩ := hstep _ hp.2.1
    exact ⟨w,hp.2.1,hw,he⟩

namespace Path

def take (p : Path h n) (m : ℕ) (hle : m ≤ n) : Path h m where
  v i := p.v ⟨i.val,by omega⟩
  nz _ := p.nz _
  edge i hi := p.edge ⟨i.val,by omega⟩ (by simp; omega)

lemma no_return (p : Path h n) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (i j : Fin n) (hij : i ≤ j) :
    tensorVecQ (p.v j) (p.v i) ∉ opKerQ h := by
  intro he
  let S : Set (Qudit d) := {x | ∃ k : Fin n, i ≤ k ∧ k ≤ j ∧ p.v k = x}
  apply hn
  refine ff_of_closed_vertices S ⟨p.v i,i,le_rfl,hij,rfl⟩ ?_ ?_
  · rintro _ ⟨k,_,_,rfl⟩
    exact p.nz k
  · rintro _ ⟨k,hik,hkj,rfl⟩
    rcases hkj.eq_or_lt with rfl | hlt
    · exact ⟨p.v i,⟨i,le_rfl,hij,rfl⟩,he⟩
    · have hk : k.val+1 < n := by omega
      exact ⟨p.v ⟨k.val+1,hk⟩,⟨_,by change i.val ≤ k.val+1; omega,by change k.val+1 ≤ j.val; omega,rfl⟩,p.edge k hk⟩

lemma no_repeat (p : Path h n) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (i j : Fin n) (hij : i < j) : p.v j ∉ Submodule.span ℂ {p.v i} := by
  intro he
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hc
    exact p.nz j hc.symm
  let k : Fin n := ⟨j.val-1,by omega⟩
  have hik : i ≤ k := by change i.val ≤ j.val-1; omega
  have hk : k.val + 1 < n := by unfold k; simp; omega
  have hkj : (⟨k.val+1,hk⟩ : Fin n) = j := by
    apply Fin.ext
    unfold k
    simp
    omega
  have hm := p.edge k hk
  rw [hkj,← hc] at hm
  exact p.no_return hn i k hik (((succ h (p.v k)).smul_mem_iff hc0).mp hm)

lemma no_repeat_rev (p : Path h n) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (i j : Fin n) (hij : i < j) : p.v i ∉ Submodule.span ℂ {p.v j} := by
  intro he
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hc
    exact p.nz i hc.symm
  apply p.no_repeat hn i j hij
  rw [Submodule.mem_span_singleton]
  exact ⟨c⁻¹,by rw [← hc, inv_smul_smul₀ hc0]⟩

end Path

/-- Exhaustion of the end-test alternatives for the length-eight obstruction. -/
theorem profile_of_no_path8 {g : TwoQuditOp 3} (hp : NoPred g)
    (hk : Module.finrank ℂ (opKerQ g) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ g L) (hf : IsFF1DOpenQ g 8)
    (hz : dim g 4 = 0) (hpath : ¬ Nonempty (Path g 8)) :
    DescentProfile g ∧ dim g 3 = 1 := by
  rcases (rank_four_eight_alternatives g hk hf hn hz).2 with h8 | h9 | he
  · exact (hpath (path_of_small_end (n := 6) hp (by decide) h8.1 h8.2.2 h8.2.1.le hn)).elim
  · obtain ⟨p⟩ := path_of_small_end (n := 7) hp (by decide) h9.1 h9.2.2 h9.2.1.le hn
    exact (hpath ⟨p.take 8 (by decide)⟩).elim
  · exact he


def Path.window (p : Path h n) (k m : ℕ) (hle : k+m ≤ n) : Path h m where
  v i := p.v ⟨k+i.val,by omega⟩
  nz _ := p.nz _
  edge i hi := p.edge ⟨k+i.val,by omega⟩ (by simp; omega)

lemma Path.injective (p : Path h n) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Function.Injective p.v := by
  intro i j he
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (p.no_repeat hn i j hij (he ▸ Submodule.subset_span (Set.mem_singleton _))).elim
  · exact hij
  · exact (p.no_repeat hn j i hij (he.symm ▸ Submodule.subset_span (Set.mem_singleton _))).elim

lemma Path.pair_independent (p : Path h n) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (i j : Fin n) (hij : i ≠ j) : LinearIndependent ℂ ![p.v i,p.v j] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  by_cases hb : b = 0
  · rw [hb,zero_smul,add_zero] at he
    exact ⟨(smul_eq_zero.mp he).resolve_right (p.nz _),hb⟩
  exfalso
  have hm : p.v j ∈ Submodule.span ℂ {p.v i} := by
    apply (Submodule.smul_mem_iff _ hb).mp
    rw [eq_neg_of_add_eq_zero_right he]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact p.no_repeat hn i j hl hm
  · exact p.no_repeat_rev hn j i hl hm

end
end QBranch
end PU2
