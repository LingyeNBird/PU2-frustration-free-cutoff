module

public import PU2.QutritRank3G10ExtraProd

@[expose] public section


/-!
# The two binary branches in (59)

Use the one-sided normalizations in the reverse direction to force
height one there as well. In particular Q, the successor of the
predecessor branch, is terminal. This gives all the coefficient
exclusions for the two-sided tests.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Twin
variable {E : Axes z} {a b c p q r i j g s l : ℂ}

def σ (b p q : ℂ) := q-b*p
def K (b p q : ℂ) := (p-1)*q+(b-1)*p

def X (E : Axes z) (c : ℂ) := E.x+c • z
def W (E : Axes z) (b : ℂ) := E.y-E.x-b • z
def smallW (E : Axes z) (p : ℂ) := E.y-z-p • E.x
def lam (E : Axes z) (p q : ℂ) := p • E.x+q • z
def Q (E : Axes z) (b p q : ℂ) := E.point (-q) (b*p-q) p
def first (E : Axes z) := E.point 0 1 1
def bin (E : Axes z) (i : ℂ) := E.point 1 i 0
def C (E : Axes z) (b p q i : ℂ) := E.point (b*i-q) (b*p-q) (p-i)
def P (E : Axes z) (p t : ℂ) := E.point 1 (p+t) t

abbrev Equation (h : TwoQuditOp 3) (z : V) (E : Axes z) (b c p q : ℂ) :=
  Outer h z E 1 b c p q (p*c)

structure Chart (h : TwoQuditOp 3) (z : V) (E : Axes z) (b c p q : ℂ) : Prop where
  law : Equation h z E b c p q
  tilt : b ≠ 1
  terminal : ¬ HasSucc h (Q E b p q)

lemma read_X (E : Axes z) (c : ℂ) (v : V) : ev (X E c) v = ev E.x v + c * ev z v := by
  rw [X,ev_comm,map_add,map_smul,smul_eq_mul,ev_comm v E.x,ev_comm v z]

lemma read_W (E : Axes z) (b : ℂ) (v : V) :
    ev (W E b) v = ev E.y v - ev E.x v - b * ev z v := by
  rw [W,ev_diff,ev_diff,ev_comm (b • z),map_smul,smul_eq_mul,ev_comm v z]

lemma read_w (E : Axes z) (p : ℂ) (v : V) :
    ev (smallW E p) v = ev E.y v - ev z v - p * ev E.x v := by
  rw [smallW,ev_diff,ev_diff,ev_comm (p • E.x),map_smul,smul_eq_mul,ev_comm v E.x]

lemma read_lam (E : Axes z) (p q : ℂ) (v : V) :
    ev (lam E p q) v = p * ev E.x v + q * ev z v := by
  rw [lam,ev_comm,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ev_comm v z,ev_comm v E.x]

lemma bin_ne (E : Axes z) (i : ℂ) : bin E i ≠ 0 := E.point_ne (Or.inl one_ne_zero)
lemma first_ne (E : Axes z) : first E ≠ 0 := E.point_ne (Or.inr (Or.inl one_ne_zero))
lemma P_ne (E : Axes z) (p t : ℂ) : P E p t ≠ 0 := E.point_ne (Or.inl one_ne_zero)

namespace Equation
variable (D : Equation h z E b c p q)
include D

lemma rows (u v : V) :
    tensorVecQ u v ∈ opKerQ h ↔ ev z u * ev z v = 0 ∧
      ev E.x u * ev (W E b) v = c * ev z u * ev E.x v ∧
      ev (smallW E p) u * ev E.y v = σ b p q * ev E.x u * ev z v := by
  rw [Outer.pair D,read_W,read_w,σ]
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    exact ⟨h₀,by linear_combination h₁,by linear_combination h₂ - p*h₁⟩
  rintro ⟨h₀,h₁,h₂⟩
  exact ⟨h₀,by linear_combination h₁,by linear_combination h₂ + p*h₁⟩

lemma sigma : σ b p q ≠ 0 := Outer.sigma D rfl

lemma head : succ h E.a = LinearMap.ker (ev E.y) := D.branch_head E.ax E.az

lemma tail : pred h E.b = LinearMap.ker (ev (X E c)) := by
  ext u
  rw [mem_pred,(Equation.rows D),LinearMap.mem_ker,read_X,read_W,E.yb,E.zb,E.xb]
  simp only [mul_zero,zero_sub,sub_zero,mul_neg,mul_one,true_and,and_true]
  constructor
  · intro he
    linear_combination -he
  intro he
  linear_combination -he

lemma target : Branches (revOp h) E.b := by
  rw [Branches,succ_rev,Equation.tail D]
  exact ker_two _

lemma to_Q : tensorVecQ E.b (Q E b p q) ∈ opKerQ h := by
  rw [(Equation.rows D),read_W,read_w,Q,E.yb,E.zb,E.xb,E.point_x,E.point_y,E.point_z,σ]
  exact ⟨by ring,by ring,by ring⟩

lemma Q_ne : Q E b p q ≠ 0 :=
  E.point_ne (Or.inr (Or.inl (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (Equation.sigma D))))))

lemma not_simple : ¬ SimpleIn (revOp h) z := by
  rw [simpleIn_rev]
  exact fun hs => (by decide : ¬ 2 ≤ 1) (D.branch.trans (hs _ E.na E.za))

lemma terminal_of_live (hf : IsFF1DOpenQ h 14) : ¬ HasSucc h (Q E b p q) := by
  have H := only_reverse D.only
  obtain ⟨z',E',ha,hr,H'⟩ := normalize_branch H E.nb E.zb (Equation.target D)
  have hi : ¬ SimpleIn (revOp h) z' := by
    intro hh
    apply (Equation.not_simple D)
    intro x hx hh'
    obtain ⟨k,rfl⟩ := scalar_of_ray hr
    apply hh x hx
    rw [ev_comm,map_smul,ev_comm x z,hh',smul_zero]
  have hf' := (isFF1DOpenQ_revOp_iff _ 14).mpr hf
  rcases H' with ⟨d,b',c',p',q',r',T,hd⟩ | ⟨c',p',q',r',T⟩
  · by_cases hb : b' = 1
    · subst b'
      exact (T.b_one hd hf').elim
    intro hh
    have h₂ : Starts (revOp (revOp h)) 2 E'.a := by
      have ht := starts_prepend E.nb (Equation.to_Q D) ((starts_one (Equation.Q_ne D)).mpr hh)
      rw [ha,twice_rev]
      exact ht
    exact T.initial hb ((hasSucc_rev _ _).mp (starts_source
      (T.incoming.lift T.reach.nx T.first h₂)))
  exact (Inner.cutoff T (Or.inr hi) hf').elim

end Equation

lemma of_outer (D : Equation h z E b c p q) (hb : b ≠ 1) (hf : IsFF1DOpenQ h 14) :
    Chart h z E b c p q := ⟨D,hb,Equation.terminal_of_live D hf⟩

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma sq : Square h z := D.law.only.sq
lemma sig : σ b p q ≠ 0 := Equation.sigma D.law
lemma nc : c ≠ 0 := D.law.c_ne
lemma np : p ≠ 0 := by
  intro hp
  apply D.terminal
  exact D.sq.factor.source (by rw [Q,E.point_z,hp])

lemma gap : p ≠ 1 := by simpa using D.law.gap

lemma nQ : Q E b p q ≠ 0 := Equation.Q_ne D.law
lemma to_Q : tensorVecQ E.b (Q E b p q) ∈ opKerQ h := Equation.to_Q D.law
lemma edge (u v : V) :
    tensorVecQ u v ∈ opKerQ h ↔ ev z u * ev z v = 0 ∧
    ev E.x u * ev (W E b) v = c * ev z u * ev E.x v ∧
    ev (smallW E p) u * ev E.y v = σ b p q * ev E.x u * ev z v :=
  Equation.rows D.law _ _

lemma target : Branches (revOp h) E.b := Equation.target D.law
lemma head : succ h E.a = LinearMap.ker (ev E.y) := Equation.head D.law
lemma tail : pred h E.b = LinearMap.ker (ev (X E c)) := Equation.tail D.law
lemma incoming : Inbound h E.a (first E) := D.law.reach
lemma initial : ¬ HasPred h (first E) := D.law.initial D.tilt

lemma short : ¬ Starts (revOp h) 2 E.a :=
  fun ht => D.initial ((hasSucc_rev _ _).mp (starts_source
    (D.law.incoming.lift D.incoming.nx D.law.first ht)))

lemma x_source (he : ev (X E c) u = 0) : tensorVecQ u E.b ∈ opKerQ h := by
  apply (mem_pred _ _ _).mp
  rw [D.tail]
  exact LinearMap.mem_ker.mpr he

lemma w_source (he : ev (smallW E p) u = 0) : HasSucc h u := by
  obtain ⟨v,hv,hz,hx⟩ := common_zero z (ev E.x u • W E b - (c * ev z u) • E.x)
  refine ⟨v,hv,(D.edge _ _).mpr ⟨by rw [hz,mul_zero],?_,by rw [he,hz,zero_mul,mul_zero]⟩⟩
  rw [ev_diff,ev_comm (_ • _),map_smul,smul_eq_mul,ev_comm v (W E b),
    ev_comm (_ • _),map_smul,smul_eq_mul,ev_comm v E.x] at hx
  exact sub_eq_zero.mp hx

lemma pc : p*c-q ≠ 0 := by
  intro he
  apply D.terminal
  refine ⟨_,E.nb,D.x_source ?_⟩
  rw [read_X,Q,E.point_x,E.point_z]
  linear_combination he

lemma K_ne : K b p q ≠ 0 := by
  intro he
  apply D.terminal
  apply D.w_source
  rw [read_w,Q,E.point_y,E.point_z,E.point_x]
  unfold K at he
  linear_combination he


lemma unique_branch (hu : u ≠ 0) (hb : Branches h u) : ray u = ray E.a := by
  by_cases hz : ev z u = 0
  · by_cases hx : ev E.x u = 0
    · exact ray_of_mem hu (two_cuts_line E.na E.xa E.za E.forms.ac hx hz)
    have he : succ h u ≤ LinearMap.ker (ev (W E b)) := by
      intro v hv
      have hh := ((D.edge u v).mp hv).2.1
      rw [hz,mul_zero,zero_mul] at hh
      exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp hh).resolve_left hx)
    have hn : W E b ≠ 0 := Pencil.nonzero_ev (by
      simp [read_W,E.ya,E.xa,E.za] : ev (W E b) E.a ≠ 0)
    have hh := Submodule.eq_of_le_of_finrank_eq he (le_antisymm (Submodule.finrank_mono he)
      (by rw [plane_dim hn]; exact hb))
    have h₁ : bin E 1 ∈ succ h u := by
      rw [hh,LinearMap.mem_ker,read_W,bin,E.point_y,E.point_x,E.point_z]; ring
    have h₂ : E.point 0 b 1 ∈ succ h u := by
      rw [hh,LinearMap.mem_ker,read_W,E.point_y,E.point_x,E.point_z]; ring
    have ha := ((D.edge _ _).mp h₁).2.2
    have hc := ((D.edge _ _).mp h₂).2.2
    rw [bin,E.point_y,E.point_z,mul_one,mul_zero] at ha
    rw [ha,E.point_z,zero_mul,mul_one] at hc
    exact (mul_ne_zero D.sig hx hc.symm).elim
  have hh := branch_off D.sq hu hb hz
  have h₁ : E.b ∈ succ h u := by rw [hh]; exact mem_binary.mpr E.zb
  have h₂ : E.a ∈ succ h u := by rw [hh]; exact mem_binary.mpr E.za
  have ha := ((D.edge _ _).mp h₁).2.1
  have hc := ((D.edge _ _).mp h₂).2.1
  simp only [read_W,E.ya,E.xa,E.za,E.yb,E.xb,E.zb,mul_zero,mul_one,sub_zero] at ha hc
  rw [hc,zero_mul] at ha
  exact (mul_ne_zero D.nc hz ha.symm).elim

lemma unique_pred (hv : v ≠ 0) (ht : 2 ≤ finrank ℂ (pred h v)) : ray v = ray E.b := by
  by_cases hz : ev z v = 0
  · by_cases hy : ev E.y v = 0
    · exact ray_of_mem hv (two_cuts_line E.nb E.yb E.zb E.forms.bc hy hz)
    have he : pred h v ≤ LinearMap.ker (ev (smallW E p)) := by
      intro u hu
      have hh := ((D.edge u v).mp hu).2.2
      rw [hz,mul_zero] at hh
      exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp hh).resolve_right hy)
    have hn : smallW E p ≠ 0 := Pencil.nonzero_ev (by
      simp [read_w,E.ya,E.xa,E.za] : ev (smallW E p) E.a ≠ 0)
    have hh := Submodule.eq_of_le_of_finrank_eq he (le_antisymm (Submodule.finrank_mono he)
      (by rw [plane_dim hn]; exact ht))
    have h₁ : first E ∈ pred h v := by
      rw [hh,LinearMap.mem_ker,read_w,first,E.point_y,E.point_z,E.point_x]; ring
    have h₂ : bin E p ∈ pred h v := by
      rw [hh,LinearMap.mem_ker,read_w,bin,E.point_y,E.point_z,E.point_x]; ring
    have ha := ((D.edge _ _).mp h₁).2.1
    have hc := ((D.edge _ _).mp h₂).2.1
    rw [first,E.point_x,E.point_z,zero_mul,mul_one] at ha
    have hx := (mul_eq_zero.mp ha.symm).resolve_left D.nc
    rw [bin,E.point_x,one_mul,hx,mul_zero,read_W,hx,hz,sub_zero,mul_zero,sub_zero] at hc
    exact (hy hc).elim
  have hh : pred h v = binary z := by
    rw [← succ_rev]
    exact branch_off D.sq.reverse hv (by rw [Branches,succ_rev]; exact ht) hz
  have h₁ : E.b ∈ pred h v := by rw [hh]; exact mem_binary.mpr E.zb
  have h₂ : E.a ∈ pred h v := by rw [hh]; exact mem_binary.mpr E.za
  have ha := ((D.edge _ _).mp h₁).2.2
  have hc := ((D.edge _ _).mp h₂).2.2
  simp only [read_w,E.ya,E.xa,E.za,E.yb,E.xb,E.zb,mul_zero,mul_one,sub_zero,one_mul,zero_mul]
    at ha hc
  rw [hc,mul_zero] at ha
  exact (mul_ne_zero D.sig hz ha.symm).elim

lemma to_C (i : ℂ) : tensorVecQ (bin E i) (C E b p q i) ∈ opKerQ h := by
  rw [D.edge,read_W,read_w,bin,C]
  simp only [E.point_x,E.point_y,E.point_z,σ]
  exact ⟨by ring,by ring,by ring⟩

lemma from_P (i t : ℂ) (he : c*t = i-1) : tensorVecQ (P E p t) (bin E i) ∈ opKerQ h := by
  rw [D.edge,read_W,read_w,bin,P]
  simp only [E.point_x,E.point_y,E.point_z]
  exact ⟨by ring,by linear_combination -he,by ring⟩

lemma no_cycle (hq : q = 1) (hc : c = b-1) : False := by
  have hn : C E b p q 1 ≠ 0 :=
    E.point_ne (Or.inr (Or.inr (sub_ne_zero.mpr D.gap)))
  apply no_three_cycle D.sq.base.finite (bin_ne E p) (bin_ne E 1) hn _ (D.to_C 1)
  · rw [D.edge,read_W,read_w,C,bin,hq,hc]
    simp only [E.point_x,E.point_y,E.point_z]
    exact ⟨by ring,by ring,by ring⟩
  rw [D.edge,read_W,read_w,bin,bin]
  simp only [E.point_x,E.point_y,E.point_z]
  exact ⟨by ring,by ring,by ring⟩

lemma off_source (hz : ev z u ≠ 0) (he : HasSucc h u) :
    ev (X E c) u = 0 ∨ ev (smallW E p) u = 0 := by
  obtain ⟨v,hv,he⟩ := he
  obtain ⟨h₀,h₁,h₂⟩ := (D.edge u v).mp he
  have hz' := (mul_eq_zero.mp h₀).resolve_left hz
  rw [hz',mul_zero,mul_eq_zero] at h₂
  rcases h₂ with hh|hy
  · exact Or.inr hh
  have hr := ray_of_mem hv (two_cuts_line E.nb E.yb E.zb E.forms.bc hy hz')
  have hu : u ∈ pred h E.b := ray_edge he rfl hr
  rw [D.tail] at hu
  exact Or.inl (LinearMap.mem_ker.mp hu)

lemma off_target (hz : ev z v ≠ 0) (he : HasPred h v) :
    ev E.y v = 0 ∨ ev (W E b) v = 0 := by
  obtain ⟨u,hu,he⟩ := he
  obtain ⟨h₀,h₁,h₂⟩ := (D.edge u v).mp he
  have hz' := (mul_eq_zero.mp h₀).resolve_right hz
  rw [hz',mul_zero,zero_mul,mul_eq_zero] at h₁
  rcases h₁ with hx|hh
  · have hr := ray_of_mem hu (two_cuts_line E.na E.xa E.za E.forms.ac hx hz')
    have hv : v ∈ succ h E.a := ray_edge he hr rfl
    rw [D.head] at hv
    exact Or.inl (LinearMap.mem_ker.mp hv)
  exact Or.inr hh

end Chart
end Twin


namespace Twin
variable {E : Axes z} {b c p q : ℂ}

lemma wQ (E : Axes z) (b p q : ℂ) : ev (W E b) (Q E b p q) = 0 := by
  rw [read_W,Q,E.point_x,E.point_y,E.point_z]
  ring

lemma lamQ (E : Axes z) (b p q : ℂ) : ev (lam E p q) (Q E b p q) = 0 := by
  rw [read_lam,Q,E.point_x,E.point_z]
  ring

lemma Chart.point_eq (D : Chart h z E b c p q) (hw : ev (W E b) v = 0)
    (hl : ev (lam E p q) v = 0) : v ∈ ray (Q E b p q) := by
  rw [read_W] at hw
  rw [read_lam] at hl
  apply (Submodule.smul_mem_iff _ D.np).mp
  apply Submodule.mem_span_singleton.mpr
  refine ⟨ev z v,?_⟩
  apply physical_eq E <;> rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,Q]
  · rw [E.point_x]
    linear_combination -hl
  · rw [E.point_y]
    linear_combination -hl - p*hw
  rw [E.point_z,mul_comm]

lemma Chart.only_Q (D : Chart h z E b c p q) :
    succ h E.b = ray (Q E b p q) := by
  have ht : finrank ℂ (succ h E.b) ≤ 1 := by
    by_contra! he
    exact ne_ray_of_li E.phys.ab (D.unique_branch E.nb he)
  exact line_rank ht D.nQ D.to_Q

lemma Chart.short_right (D : Chart h z E b c p q) : ¬ Starts h 2 E.b := by
  intro hh
  obtain ⟨u,hu,ht,he⟩ := starts_next hh
  have hm : u ∈ succ h E.b := he
  rw [D.only_Q] at hm
  exact D.terminal (starts_source (starts_ray D.nQ (ray_of_mem hu hm) ht))

end Twin

end
end G10
end QR3
end PU2
