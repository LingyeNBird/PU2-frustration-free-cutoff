module

public import PU2.QutritRank4PencilAvoidance

@[expose] public section


/-!
# The fourth boundary from the third

If the third restriction has dimension at most one but the fourth
never vanishes, a generic plane contains the start of a three-edge
path. At most one additional source on that plane can fail to have
such a path. The pencil avoidance theorem puts all those short
sources on a single plane up to finitely many exceptions. The binary
kernel bound then makes the starts of exact depth two finite, hence
the starts of every larger depth finite as well.
-/

namespace PU2
namespace QBranch
open QBoundary QPoly
open scoped BigOperators Matrix
noncomputable section
variable {h : TwoQuditOp 3} {n : ℕ}

def Path.prepend (p : Path h (n+1)) {u : V} (hu : u ≠ 0)
    (he : tensorVecQ u (p.v 0) ∈ opKerQ h) : Path h (n+2) where
  v := Fin.cons u p.v
  nz := by
    intro i
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero]
      exact hu
    · intro j
      rw [Fin.cons_succ]
      exact p.nz j
  edge := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro hi
      have hh : (⟨(0 : Fin (n+2)).val+1,hi⟩ : Fin (n+2)) = (0 : Fin (n+1)).succ := rfl
      rw [hh,Fin.cons_zero,Fin.cons_succ]
      exact he
    · intro j hj
      have hh : j.val+1 < n+1 := by simp only [Fin.val_succ] at hj; omega
      have ht : (⟨j.succ.val+1,hj⟩ : Fin (n+2)) = (⟨j.val+1,hh⟩ : Fin (n+1)).succ := rfl
      rw [ht,Fin.cons_succ,Fin.cons_succ]
      exact p.edge j hh

lemma starts_prepend {u v : V} (hu : u ≠ 0)
    (he : tensorVecQ u v ∈ opKerQ h) (hs : Starts h n v) : Starts h (n+1) u := by
  obtain ⟨p,rfl⟩ := hs
  exact ⟨p.prepend hu he,by simp [Path.prepend]⟩

lemma starts_one {u : V} (hu : u ≠ 0) : Starts h 1 u ↔ HasSucc h u := by
  refine ⟨starts_source,?_⟩
  rintro ⟨v,hv,he⟩
  exact starts_prepend hu he (starts_zero hv)

lemma starts_ray {u v : V} (hv : v ≠ 0) (hr : ray u = ray v)
    (hu : Starts h n u) : Starts h n v := by
  cases n with
  | zero => exact starts_zero hv
  | succ n =>
    obtain ⟨w,_,hs,he⟩ := starts_next hu
    exact starts_prepend hv (ray_edge he hr rfl) hs

/-- The longest path beginning here has exactly n edges. -/
def Stops (h : TwoQuditOp 3) (n : ℕ) (u : V) : Prop :=
  Starts h n u ∧ ¬ Starts h (n+1) u

lemma stops_next {u : V} (hu : u ≠ 0) (hs : Stops h (n+1) u) :
    ∃ v, v ≠ 0 ∧ Stops h n v ∧ tensorVecQ u v ∈ opKerQ h := by
  obtain ⟨v,hv,hs',he⟩ := starts_next hs.1
  exact ⟨v,hv,⟨hs',fun h => hs.2 (starts_prepend hu he h)⟩,he⟩

lemma stops_few_step (hp : NoPred h) (hf : Few (Stops h n)) : Few (Stops h (n+1)) :=
  (Few.from_targets hp hf).mono fun _ hx hs => stops_next hx hs

lemma stops_few_later (hp : NoPred h) {m : ℕ} (hm : m ≤ n)
    (hf : Few (Stops h m)) : Few (Stops h n) := by
  induction n, hm using Nat.le_induction with
  | base => exact hf
  | succ n hn ih => exact stops_few_step hp ih

lemma starts_few_of_stop_and_next (hs : Few (Stops h n)) (ht : Few (Starts h (n+1))) :
    Few (Starts h n) := by
  apply (hs.union ht).mono
  intro x _ hx
  by_cases hy : Starts h (n+1) x
  · exact Or.inr hy
  exact Or.inl ⟨hx,hy⟩

lemma starts_few_backwards (hp : NoPred h) {m : ℕ} (hm : m ≤ n)
    (hs : Few (Stops h m)) (ht : Few (Starts h n)) : Few (Starts h m) := by
  induction n, hm using Nat.le_induction with
  | base => exact ht
  | succ n hn ih =>
    exact ih (starts_few_of_stop_and_next (stops_few_later hp hn hs) ht)

lemma starts_few_of_stop (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hs : Few (Stops h n)) : Few (Starts h n) := by
  rcases le_total n 7 with he | he
  · exact starts_few_backwards hp he hs (few_seven_starts hk hn)
  · exact few_predecessor_chain he (few_seven_starts hk hn)

def Tip (h : TwoQuditOp 3) (x : V) : Prop :=
  ∃ b : V, b ≠ 0 ∧ tensorVecQ x b ∈ opKerQ h ∧ ¬ HasSucc h b

lemma tip_of_stop {x : V} (hx : x ≠ 0) (hs : Stops h 1 x) : Tip h x := by
  obtain ⟨b,hb,hs',he⟩ := stops_next (n := 0) hx hs
  exact ⟨b,hb,he,fun hv => hs'.2 ((starts_one hb).mpr hv)⟩

theorem many_tips (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hm : ¬ Few (HasSucc h)) : ¬ Few (Tip h) := by
  intro hf
  apply hm
  have he : Few (Stops h 1) := hf.mono (fun _ hx hs => tip_of_stop hx hs)
  exact (starts_few_of_stop hp hk hn he).mono (fun _ hx hs => (starts_one hx).mpr hs)

def Short (h : TwoQuditOp 3) (x : V) : Prop := HasSucc h x ∧ ¬ Starts h 3 x

lemma short_two {x : V} (hs : Stops h 2 x) : Short h x := ⟨starts_source hs.1,hs.2⟩

lemma short_one {x : V} (hs : Stops h 1 x) : Short h x :=
  ⟨starts_source hs.1,fun he => hs.2 (starts_mono (by decide) he)⟩

lemma short_ray {x y : V} (hx : x ≠ 0) (hs : Short h x) (hr : ray x = ray y) :
    Short h y :=
  ⟨hasSucc_of_ray hr hs.1,fun he => hs.2 (starts_ray hx hr.symm he)⟩

lemma few_depth_two (hp : NoPred h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (X : Plane) (hf : Few fun x => Short h x ∧ x ∉ X.space) : Few (Stops h 2) := by
  have he := Few.from_targets hp hf
  apply (hf.union (he.union (few_in_plane hp hn X))).mono
  intro x hx hs
  obtain ⟨v,hv,hs',he⟩ := stops_next (n := 1) hx hs
  by_cases h₁ : x ∈ X.space
  · right
    by_cases h₂ : v ∈ X.space
    · exact Or.inr ⟨h₁,v,hv,h₂,he⟩
    · exact Or.inl ⟨v,hv,⟨short_one hs',h₂⟩,he⟩
  exact Or.inl ⟨short_two hs,h₁⟩

/-- A binary-dimensional restricted pair space has at most two first
directions of products if all predecessors are unique. -/
lemma no_three_sources (hp : NoPred h) {z : V} (hz : Module.finrank ℂ (pencil h z) ≤ 2)
    {x y u : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : LinearIndependent ℂ ![x,y]) (hxu : LinearIndependent ℂ ![x,u])
    (hyu : LinearIndependent ℂ ![y,u])
    (hs : HasSucc h x) (ht : HasSucc h y) (hr : HasSucc h u)
    (he : ev z x = 0) (hf : ev z y = 0) (hg : ev z u = 0) : False := by
  obtain ⟨v,hv,he'⟩ := hs
  obtain ⟨w,hw,hf'⟩ := ht
  obtain ⟨b,hb,hg'⟩ := hr
  have hli := target_li hp hx hy hv hw hxy he' hf'
  have hh := rank_of_triple (triple_products hxu hyu hli hb)
    ((mem_pencil_product h z x v hv).mpr ⟨he',he⟩)
    ((mem_pencil_product h z y w hw).mpr ⟨hf',hf⟩)
    ((mem_pencil_product h z u b hb).mpr ⟨hg',hg⟩)
  exact (by decide : ¬ 3 ≤ 2) (hh.trans hz)

def ShortTest (h : TwoQuditOp 3) (z : V) : Prop :=
  Ready h z ∧ Module.finrank ℂ (D h 3 z) ≤ 1

lemma good_short_test (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hd : dim h 3 ≤ 1) : Good (ShortTest h) :=
  (show Good (Ready h) from ready_pair hp hk hn).both (generic_cut_le h 3 1 hd)

lemma short_test_unique (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hd : dim h 4 ≠ 0) : Pencil.AtMostOne (Short h) (ShortTest h) := by
  intro z hz x y hx hy hs ht he hf
  have hne : D h 4 z ≠ ⊥ := fun hh => hd ((dim_zero_iff h 4).mpr ⟨z,hh⟩)
  obtain ⟨p,hh⟩ := path_of_restricted (n := 2) hp hz.2 hne
  have hu : Starts h 3 (p.v 0) := ⟨p,rfl⟩
  have hn (v : V) (hv : v ≠ 0) (hs : Short h v) : ray v ≠ ray (p.v 0) :=
    fun he => (short_ray hv hs he).2 hu
  by_contra hxy
  exact no_three_sources hp (hz.1.rank hk).le hx hy (li_of_ne_ray hx hy hxy)
    (li_of_ne_ray hx (p.nz _) (hn _ hx hs)) (li_of_ne_ray hy (p.nz _) (hn _ hy ht))
    hs.1 ht.1 (starts_source hu) he hf hh

theorem fourth_zero_of_third_le_one (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hd : dim h 3 ≤ 1) : dim h 4 = 0 := by
  by_contra he
  obtain ⟨X,hX⟩ := Pencil.plane_of_atMostOne (good_short_test hp hk hn hd)
    (short_test_unique hp hk he)
  have hs := starts_few_of_stop hp hk hn (few_depth_two hp hn X hX)
  exact he (fourth_zero_of_few hp hd (few_starts_step hp hs))

theorem cutoff_of_third_le_one (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hd : dim h 3 ≤ 1) (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact hn (cutoff_of_fourth_zero hp hk (fourth_zero_of_third_le_one hp hk hn hd) hf)

theorem seven_of_third_le_one (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hd : dim h 3 ≤ 1) (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact hn (four_of_zero h hg (fourth_zero_of_third_le_one hp hk hn hd) hf)

theorem cutoff_of_third_right (hp : NoSucc h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hd : dim (revOp h) 3 ≤ 1) (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  have hr := (finrank_opKerQ_revOp_b4 h).trans hk
  have hall := cutoff_of_third_le_one ((noPred_rev h).mpr hp) hr hd
    ((isFF1DOpenQ_revOp_iff h 8).mpr hf)
  exact fun L => (isFF1DOpenQ_revOp_iff h L).mp (hall L)

/-- One terminal edge, retained while the boundary equation varies. -/
structure Terminal (h : TwoQuditOp 3) where
  x : V
  b : V
  nx : x ≠ 0
  nb : b ≠ 0
  edge : tensorVecQ x b ∈ opKerQ h
  stop : ¬ HasSucc h b

namespace Terminal

def Fits (T : Terminal h) (z : V) : Prop := Ready h z ∧ ev z T.x = 0

lemma no_continuation (T : Terminal h) {v : V}
    (he : tensorVecQ T.b v ∈ opKerQ h) : v = 0 :=
  Classical.byContradiction fun hn => T.stop ⟨_,hn,he⟩

lemma no_target (T : Terminal h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    LinearIndependent ℂ ![T.x,T.b] := edge_li hn T.nx T.nb T.edge

lemma Fits.line {T : Terminal h} {z : V} (hz : T.Fits z) :
    succ h T.x = ray T.b :=
  eq_line_of_rank_le_one (hz.1.small T.nx hz.2) T.nb ((mem_succ _ _ _).mpr T.edge)

lemma Fits.member {T : Terminal h} {z : V} (hz : T.Fits z) :
    tensorVecQ T.x T.b ∈ pencil h z :=
  (mem_pencil_product _ _ _ _ T.nb).mpr ⟨T.edge,hz.2⟩

lemma exists_pair (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hm : ¬ Few (HasSucc h)) :
    ∃ (T : Terminal h) (z w : V), T.Fits z ∧ T.Fits w ∧ LinearIndependent ℂ ![z,w] := by
  obtain ⟨x,z,w,hx,⟨b,hb,he,hs⟩,hz,hw,h₁,h₂,hli⟩ :=
    Pencil.two_through_many (show Good (Ready h) from ready_pair hp hk hn)
      (many_tips hp hk hn hm)
  exact ⟨⟨x,b,hx,hb,he,hs⟩,z,w,⟨hz,h₁⟩,⟨hw,h₂⟩,hli⟩

end Terminal

def EmptyPencil (h : TwoQuditOp 3) (z : V) : Prop :=
  ∀ x v : V, x ≠ 0 → v ≠ 0 → tensorVecQ x v ∉ pencil h z

lemma empty_of_avoid {z : V} (ha : Avoid (HasSucc h) z) : EmptyPencil h z := by
  intro x v hx hv hm
  have hh := (mem_pencil_product h z x v hv).mp hm
  exact ha _ hx ⟨v,hv,hh.1⟩ hh.2

lemma empty_pencils (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : Few (HasSucc h)) :
    Good fun z => Ready h z ∧ Avoid (HasSucc h) z :=
  (show Good (Ready h) from ready_pair hp hk hn).both (good_avoid hf)

lemma empty_with (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : Few (HasSucc h))
    {A : V → Prop} (ha : Good A) :
    ∃ z : V, A z ∧ z ≠ 0 ∧ Module.finrank ℂ (pencil h z) = 2 ∧ EmptyPencil h z := by
  obtain ⟨z,⟨hz,hnz⟩,hr,hv⟩ := (ha.both Good.nonzero).meet (empty_pencils hp hk hn hf)
  exact ⟨z,hz,hnz,hr.rank hk,empty_of_avoid hv⟩

lemma many_or_empty (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    (∃ (T : Terminal h) (z w : V), T.Fits z ∧ T.Fits w ∧ LinearIndependent ℂ ![z,w]) ∨
      (Few (HasSucc h) ∧ ∃ z, z ≠ 0 ∧ Module.finrank ℂ (pencil h z) = 2 ∧ EmptyPencil h z) := by
  by_cases hf : Few (HasSucc h)
  · obtain ⟨z,_,hz⟩ := empty_with hp hk hn hf (good_cut h 3)
    exact Or.inr ⟨hf,z,hz⟩
  · exact Or.inl (Terminal.exists_pair hp hk hn hf)

lemma split_bad_boundary (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 8) :
    2 ≤ dim h 3 ∧ ((∃ (T : Terminal h) (z w : V),
      T.Fits z ∧ T.Fits w ∧ LinearIndependent ℂ ![z,w]) ∨ Few (HasSucc h)) := by
  constructor
  · by_contra! he
    exact hn (cutoff_of_third_le_one hp hk (by omega) hf)
  · exact (many_or_empty hp hk hn).imp id And.left

theorem fourth_zero_and_no_eight (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hd : dim h 3 ≤ 1) :
    dim h 4 = 0 ∧ ¬ IsFF1DOpenQ h 8 :=
  ⟨fourth_zero_of_third_le_one hp hk hn hd,
    fun he => hn (cutoff_of_third_le_one hp hk hd he)⟩


lemma ready_test_pair (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : Few (HasSucc h)) (j : ℕ) :
    ∃ z, Module.finrank ℂ (D h j z) = dim h j ∧ z ≠ 0 ∧
      Module.finrank ℂ (pencil h z) = 2 ∧ EmptyPencil h z :=
  empty_with hp hk hn hf (good_cut h j)

lemma empty_no_source {z : V} (he : EmptyPencil h z) {x : V} (hx : x ≠ 0)
    (hz : ev z x = 0) : ¬ HasSucc h x := by
  rintro ⟨v,hv,h₀⟩
  exact he x v hx hv ((mem_pencil_product _ _ _ _ hv).mpr ⟨h₀,hz⟩)

end
end QBranch
end PU2
