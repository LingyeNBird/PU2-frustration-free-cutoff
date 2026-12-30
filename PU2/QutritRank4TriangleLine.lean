module

public import PU2.QutritRank4TriangleImages

@[expose] public section


/-!
# One-dimensional image in the incident triangle

After orienting and recentering the triangle, the image A is precisely
the line b. Two independent normals annihilating b give the two cuts.
A four-site word beginning along b is impossible. The first successor
is unique, and later successors on such a path must belong to B ∩ Y,
which has dimension at most one. This argument also constrains all
entangled extensions via the fiber equivalence.

The restricted descent then gives the upper bound directly, without a
normal-form calculation in the binary algebra.
-/

namespace PU2
namespace QBranch
open QBoundary QFront
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3}

lemma outgoing_terminal {v : V} (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hv : v ≠ 0)
    (hs : succ h v ≤ ray v) : ¬ HasSucc h v := by
  rintro ⟨y,hy,h₁⟩
  exact no_loop hn hv (ray_edge h₁ rfl (ray_of_mem hy (hs h₁)))

lemma no_path_fiber_three {v : V} (hv : v ≠ 0)
    (hs : Module.finrank ℂ (succ h v) ≤ 1)
    (he : ∀ w, w ≠ 0 → tensorVecQ v w ∈ opKerQ h → ¬ HasSucc h w) :
    fiber h 3 v = ⊥ := by
  by_cases hh : HasSucc h v
  · obtain ⟨w,hw,hed⟩ := hh
    have hl := eq_line_of_rank_le_one hs hw ((mem_succ _ _ _).mpr hed)
    exact fiber_one_step h hv hl.le hw (he w hw hed) 0
  · exact fiber_terminal h hv hh 1

lemma no_path_fiber_four {v : V} (hv : v ≠ 0)
    (hs : Module.finrank ℂ (succ h v) ≤ 1)
    (he : ∀ w, w ≠ 0 → tensorVecQ v w ∈ opKerQ h → fiber h 3 w = ⊥) :
    fiber h 4 v = ⊥ := by
  by_cases hh : HasSucc h v
  · obtain ⟨w,hw,hed⟩ := hh
    have hl := eq_line_of_rank_le_one hs hw ((mem_succ _ _ _).mpr hed)
    exact fiber_four_step hv hl.le (he w hw hed)
  · exact fiber_terminal h hv hh 2

namespace Triangle.Sides
variable {T : Triangle h}

lemma vanish_A (S : T.Sides) (he : S.A = ray T.P.b) {w : V} (hw : ev w T.P.b = 0) :
    Vanishes h w S.α := by
  intro M hm
  have ha := S.A_mem hm
  rw [he] at ha
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ha
  rw [← hc,map_smul,hw,smul_zero]

lemma square_A (S : T.Sides) (he : S.A = ray T.P.b) : Vanishes h S.α S.α :=
  S.vanish_A he S.αb

lemma A_not_X (S : T.Sides) (he : S.A = ray T.P.b) : ¬ S.A ≤ T.P.X := by
  rw [he,ray_le_iff]
  exact T.P.b_outside S.hn

lemma BY_small (S : T.Sides) (he : S.A = ray T.P.b) :
    Module.finrank ℂ ↥(S.B ⊓ T.P.Y) ≤ 1 := by
  have hs : ¬ S.B ≤ T.P.Y := mt S.B_plane_iff.mp (S.A_not_X he)
  have hlt : S.B ⊓ T.P.Y < S.B :=
    lt_of_le_of_ne inf_le_left (fun hh => hs (hh.ge.trans inf_le_right))
  have hle := lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) S.B_bound
  exact Nat.le_of_lt_succ hle

lemma succ_in_BY (S : T.Sides) (he : S.A = ray T.P.b) {v : V}
    (hv : v ∉ T.P.X) (hb : v ∉ ray T.P.b) : succ h v ≤ S.B ⊓ T.P.Y := by
  intro u hu
  have h₁ : tensorVecQ v u ∈ opKerQ h := hu
  refine ⟨S.B_target hv h₁,?_⟩
  by_contra h₂
  have h₃ := S.A_source h₂ h₁
  rw [he] at h₃
  exact hb h₃

lemma after_b (S : T.Sides) (he : S.A = ray T.P.b) {v : V} (hv : v ≠ 0)
    (hb : tensorVecQ T.P.b v ∈ opKerQ h) : succ h v ≤ S.B ⊓ T.P.Y := by
  apply S.succ_in_BY he (T.P.no_b_X S.hn hv hb)
  intro hm
  exact ne_ray_of_li (edge_li S.hn T.P.hb hv hb) (ray_of_mem hv hm).symm

lemma after_b_twice (S : T.Sides) (he : S.A = ray T.P.b) {v u : V}
    (hv : v ≠ 0) (hu : u ≠ 0) (hb : tensorVecQ T.P.b v ∈ opKerQ h)
    (hf : tensorVecQ v u ∈ opKerQ h) : ¬ HasSucc h u := by
  have h₁ : u ∈ S.B ⊓ T.P.Y := S.after_b he hv hb hf
  have hline : S.B ⊓ T.P.Y = ray u := eq_line_of_rank_le_one (S.BY_small he) hu h₁
  have h₂ : u ∉ ray T.P.b :=
    fun hm => no_two_cycle S.hn T.P.hb hv hb (ray_edge hf rfl (ray_of_mem hu hm))
  have h₃ := S.succ_in_BY he (T.no_b_return S.hn hv hu hb hf) h₂
  exact outgoing_terminal S.hn hu (h₃.trans hline.le)

lemma fiber_b_zero (S : T.Sides) (he : S.A = ray T.P.b) :
    fiber h 4 T.P.b = ⊥ := by
  apply no_path_fiber_four T.P.hb (T.P.succ_b_small S.hn)
  intro v hv hb
  exact no_path_fiber_three hv ((Submodule.finrank_mono (S.after_b he hv hb)).trans
    (S.BY_small he)) (fun _ hu hf => S.after_b_twice he hv hu hb hf)

lemma two_tests (S : T.Sides) (he : S.A = ray T.P.b) :
    ∃ w : V, Vanishes h w S.α ∧ joint h 4 S.α w = ⊥ := by
  obtain ⟨w,hw,hli⟩ := Pencil.second_normal T.P.hb S.α_ne S.αb
  exact ⟨w,S.vanish_A he hw,joint_of_fiber T.P.hb S.αb hw hli (S.fiber_b_zero he)⟩

lemma alpha_plane (S : T.Sides) : LinearMap.ker (ev S.α) ≤ succ h T.P.a := S.kerY.ge

lemma alpha_count (S : T.Sides) (he : S.A = ray T.P.b) (n : ℕ) :
    Module.finrank ℂ (D h (n+1) S.α) + Module.finrank ℂ (D h (n+2) S.α) =
      Module.finrank ℂ (GroundSpace1DOpenQ h (n+2)) :=
  plane_exact S.normA S.alpha_plane (S.square_A he) n

theorem centered_no_eight (S : T.Sides) (he : S.A = ray T.P.b) :
    ¬ IsFF1DOpenQ h 8 := by
  intro hf
  obtain ⟨w,hw,hj⟩ := S.two_tests he
  exact S.hn (restricted_cutoff_eight S.normA S.alpha_plane (S.square_A he) S.hk hw hj hf)

theorem centered_no_seven (S : T.Sides) (he : S.A = ray T.P.b)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5) : ¬ IsFF1DOpenQ h 7 := by
  intro hf
  obtain ⟨w,hw,hj⟩ := S.two_tests he
  have hr := D_three S.normA S.alpha_plane (S.square_A he) S.hk
  have hl : Module.finrank ℂ (D h 3 S.α) ≤ 2 := by omega
  exact S.hn (four_step_sharp hw (S.square_A he) hj hl hf)

lemma B_one_no_eight (S : T.Sides) (hr : Module.finrank ℂ S.B = 1) :
    ¬ IsFF1DOpenQ h 8 := by
  intro hf
  obtain ⟨U,R,he⟩ := S.center_B (isFF1DOpenQ_mono (by decide) hf) hr
  exact R.reverse.centered_no_eight (R.centered_B_rev he) ((isFF1DOpenQ_revOp_iff h 8).mpr hf)

lemma A_one_no_eight (S : T.Sides) (hr : Module.finrank ℂ S.A = 1) :
    ¬ IsFF1DOpenQ h 8 := by
  intro hf
  exact S.reverse.B_one_no_eight (S.reverse_B ▸ hr) ((isFF1DOpenQ_revOp_iff h 8).mpr hf)

lemma B_one_no_seven (S : T.Sides) (hr : Module.finrank ℂ S.B = 1)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5) : ¬ IsFF1DOpenQ h 7 := by
  intro hf
  obtain ⟨U,R,he⟩ := S.center_B hf hr
  exact R.reverse.centered_no_seven (R.centered_B_rev he)
    ((finrank_gs_revOp_b4 h 3).le.trans hg) ((isFF1DOpenQ_revOp_iff h 7).mpr hf)

lemma A_one_no_seven (S : T.Sides) (hr : Module.finrank ℂ S.A = 1)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5) : ¬ IsFF1DOpenQ h 7 := by
  intro hf
  exact S.reverse.B_one_no_seven (S.reverse_B ▸ hr) ((finrank_gs_revOp_b4 h 3).le.trans hg)
    ((isFF1DOpenQ_revOp_iff h 7).mpr hf)

theorem planes_of_eight (S : T.Sides) (hf : IsFF1DOpenQ h 8) :
    Module.finrank ℂ S.A = 2 ∧ Module.finrank ℂ S.B = 2 := by
  rcases S.image_options (isFF1DOpenQ_mono (by decide) hf) with h₂|ha|hb
  · exact h₂
  · exact (S.A_one_no_eight ha hf).elim
  · exact (S.B_one_no_eight hb hf).elim

theorem planes_of_seven (S : T.Sides) (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5)
    (hf : IsFF1DOpenQ h 7) : Module.finrank ℂ S.A = 2 ∧ Module.finrank ℂ S.B = 2 := by
  rcases S.image_options hf with h₂|ha|hb
  · exact h₂
  · exact (S.A_one_no_seven ha hg hf).elim
  · exact (S.B_one_no_seven hb hg hf).elim

end Triangle.Sides

/-- Package the two rank equalities with the incident basis. -/
structure Balanced (h : TwoQuditOp 3) where
  T : Triangle h
  S : T.Sides
  ra : Module.finrank ℂ S.A = 2
  rb : Module.finrank ℂ S.B = 2

namespace Balanced

def reverse (D : Balanced h) : Balanced (revOp h) where
  T := D.T.reverse
  S := D.S.reverse
  ra := by rw [D.S.reverse_A]; exact D.rb
  rb := by rw [D.S.reverse_B]; exact D.ra

def X (D : Balanced h) := D.T.P.X
def Y (D : Balanced h) := D.T.P.Y
def A (D : Balanced h) := D.S.A
def B (D : Balanced h) := D.S.B
def a (D : Balanced h) := D.T.P.a
def b (D : Balanced h) := D.T.P.b
def t (D : Balanced h) := D.T.t
def α (D : Balanced h) := D.S.α
def β (D : Balanced h) := D.S.β

lemma reverse_Y (D : Balanced h) : D.reverse.Y = D.X := D.T.reverse_Y
lemma reverse_X (D : Balanced h) : D.reverse.X = D.Y := D.T.reverse_X
lemma reverse_A (D : Balanced h) : D.reverse.A = D.B := D.S.reverse_A
lemma reverse_B (D : Balanced h) : D.reverse.B = D.A := D.S.reverse_B
lemma hn (D : Balanced h) : ¬ ∀ L, IsFF1DOpenQ h L := D.S.hn
lemma hk (D : Balanced h) : Module.finrank ℂ (opKerQ h) = 5 := D.S.hk
lemma ha (D : Balanced h) : D.a ≠ 0 := D.T.P.ha
lemma hb (D : Balanced h) : D.b ≠ 0 := D.T.P.hb
lemma ht (D : Balanced h) : D.t ≠ 0 := D.T.nt

lemma x_rank (D : Balanced h) : Module.finrank ℂ D.X = 2 := D.T.P.in_dim
lemma y_rank (D : Balanced h) : Module.finrank ℂ D.Y = 2 := D.T.P.out_dim
lemma a_rank (D : Balanced h) : Module.finrank ℂ D.A = 2 := D.ra
lemma b_rank (D : Balanced h) : Module.finrank ℂ D.B = 2 := D.rb
lemma x_ker (D : Balanced h) : D.X = LinearMap.ker (ev D.β) := D.S.kerX
lemma y_ker (D : Balanced h) : D.Y = LinearMap.ker (ev D.α) := D.S.kerY
lemma a_X (D : Balanced h) : D.a ∈ D.X := D.T.incident
lemma b_Y (D : Balanced h) : D.b ∈ D.Y := D.T.b_Y
lemma t_X (D : Balanced h) : D.t ∈ D.X := D.T.t_X
lemma t_Y (D : Balanced h) : D.t ∈ D.Y := D.T.t_Y
lemma a_out (D : Balanced h) : D.a ∉ D.Y := D.T.P.a_outside D.hn
lemma b_out (D : Balanced h) : D.b ∉ D.X := D.T.P.b_outside D.hn

lemma αa (D : Balanced h) : ev D.α D.a = 1 := D.S.normA
lemma αt (D : Balanced h) : ev D.α D.t = 0 := D.S.αt
lemma αb (D : Balanced h) : ev D.α D.b = 0 := D.S.αb
lemma βb (D : Balanced h) : ev D.β D.b = 1 := D.S.normB
lemma βt (D : Balanced h) : ev D.β D.t = 0 := D.S.βt
lemma βa (D : Balanced h) : ev D.β D.a = 0 := D.S.βa
lemma zeroA (D : Balanced h) (v : V) : ev D.α v = 0 ↔ v ∈ D.Y := D.S.zeroA v
lemma zeroB (D : Balanced h) (v : V) : ev D.β v = 0 ↔ v ∈ D.X := D.S.zeroB v

lemma e_at (D : Balanced h) : tensorVecQ D.a D.t ∈ opKerQ h := D.T.atE
lemma e_ab (D : Balanced h) : tensorVecQ D.a D.b ∈ opKerQ h := D.T.abE
lemma e_tb (D : Balanced h) : tensorVecQ D.t D.b ∈ opKerQ h := D.T.tbE
lemma e_X (D : Balanced h) (x : V) : tensorVecQ x D.b ∈ opKerQ h ↔ x ∈ D.X := Iff.rfl
lemma e_Y (D : Balanced h) (y : V) : tensorVecQ D.a y ∈ opKerQ h ↔ y ∈ D.Y := Iff.rfl

lemma of_eight (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 8) : Nonempty (Balanced h) := by
  obtain ⟨T⟩ := eight_implies_triangle hk hn hf
  obtain ⟨S⟩ := T.sides hk hn
  exact ⟨⟨T,S,(S.planes_of_eight hf).1,(S.planes_of_eight hf).2⟩⟩

lemma of_seven (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4) (hf : IsFF1DOpenQ h 7) :
    Nonempty (Balanced h) := by
  obtain ⟨T⟩ := seven_implies_triangle hk hn hg hf
  obtain ⟨S⟩ := T.sides hk hn
  have hh := S.planes_of_seven (by omega) hf
  exact ⟨⟨T,S,hh.1,hh.2⟩⟩


def basis3 (D : Balanced h) : Frame := D.T.frame D.hn
def τ (D : Balanced h) := D.basis3.dual 1

lemma τa (D : Balanced h) : ev D.τ D.a = 0 := by
  have he := D.basis3.dual_a 1
  simp at he
  exact he

lemma τt (D : Balanced h) : ev D.τ D.t = 1 := by
  have he := D.basis3.dual_b 1
  simp at he
  exact he

lemma τb (D : Balanced h) : ev D.τ D.b = 0 := by
  have he := D.basis3.dual_c 1
  simp at he
  exact he

lemma expand (D : Balanced h) (v : V) :
    v = ev D.α v • D.a + ev D.τ v • D.t + ev D.β v • D.b := by
  obtain ⟨x,y,z,he⟩ := D.basis3.expansion v
  change v = x • D.a + y • D.t + z • D.b at he
  rw [he]
  simp only [map_add,map_smul,smul_eq_mul,D.αa,D.αt,D.αb,D.τa,D.τt,D.τb,D.βa,D.βt,D.βb,
    mul_one,mul_zero,add_zero,zero_add]

lemma ext (D : Balanced h) {x y : V}
    (ha : ev D.α x = ev D.α y) (ht : ev D.τ x = ev D.τ y) (hb : ev D.β x = ev D.β y) :
    x = y := by
  calc
    _ = _ := D.expand x
    _ = _ := by rw [ha,ht,hb]
    _ = y := (D.expand y).symm

lemma axis_b (D : Balanced h) {x : V} (ha : ev D.α x = 0) (ht : ev D.τ x = 0) :
    x ∈ ray D.b := by
  have he := D.expand x
  rw [ha,ht,zero_smul,zero_smul,zero_add,zero_add] at he
  exact Submodule.mem_span_singleton.mpr ⟨_,he.symm⟩

lemma axis_a (D : Balanced h) {x : V} (ht : ev D.τ x = 0) (hb : ev D.β x = 0) :
    x ∈ ray D.a := by
  have he := D.expand x
  rw [ht,hb,zero_smul,zero_smul,add_zero,add_zero] at he
  exact Submodule.mem_span_singleton.mpr ⟨_,he.symm⟩

end Balanced
end
end QBranch
end PU2
