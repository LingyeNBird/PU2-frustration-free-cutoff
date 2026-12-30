module

public import PU2.QutritRank3G10BinaryCutParameters

@[expose] public section


/-!
# The binary predecessor chart, paths and cycle tests

The height is at most two unless the zx coefficient of (55)
is one. In that exceptional case a fourth predecessor has both
outer coordinates nonzero and must be initial. Both proofs work
without assuming global uniqueness on the opposite side.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {E : Axes z} {c p q r : ℂ}

lemma Rules.outside {j k : V} {d b : ℂ} (D : Rules h z E j k d b c p q r)
    (hj : ev E.a j = 0) (hk : ev E.a k = 0) (H : Inbound h E.a v) :
    ev E.y v ≠ 0 := by
  intro he
  apply H.excludes
  rw [← mem_succ,D.branch_head hj hk,LinearMap.mem_ker]
  exact he

namespace Inner
variable (D : Inner h z E 1 0 c p q r)
include D

lemma pair (u v : V) : tensorVecQ u v ∈ opKerQ h ↔
    ev z u * ev z v = 0 ∧
    ev z u * ev E.y v = ev E.x u * ev E.x v + c * (ev z u * ev E.x v) ∧
    (ev E.y u - ev E.x u) * ev E.y v =
      p * (ev E.x u * ev E.x v) + q * (ev E.x u * ev z v) + r * (ev z u * ev E.x v) := by
  simp only [D.edge,readBin,one_mul,zero_mul,add_zero]

lemma first : tensorVecQ (E.point 1 1 0) E.a ∈ opKerQ h := by
  simp [D.pair,E.point_x,E.point_y,E.point_z,E.za,E.xa,E.ya]

lemma second : tensorVecQ (E.point (1-c) ((1+p)*(1-c)+r) 1) (E.point 1 1 0) ∈ opKerQ h := by
  rw [D.pair]
  simp only [E.point_x,E.point_y,E.point_z]
  exact ⟨by ring,by ring,by ring⟩

lemma reaches : Inbound h E.a (E.point (1-c) ((1+p)*(1-c)+r) 1) :=
  (D.incoming.step (E.point_ne (Or.inl one_ne_zero)) D.first).step
    (E.point_ne (Or.inr (Or.inr one_ne_zero))) D.second

lemma skip (ht : Starts (revOp h) (n+2) E.a) :
    Starts (revOp h) n (E.point (1-c) ((1+p)*(1-c)+r) 1) := by
  have hh := E.point_ne (s := 1) (t := 0) (Or.inl (one_ne_zero : (1 : ℂ) ≠ 0))
  exact (D.incoming.step hh D.first).lift (E.point_ne (Or.inr (Or.inr one_ne_zero))) D.second
    (D.incoming.lift hh D.first ht)

lemma initial (H : Inbound h E.a v) (hx : ev E.x v ≠ 0) (hz : ev z v ≠ 0) :
    ¬ HasPred h v := by
  rintro ⟨u,hu,he⟩
  obtain ⟨h₁,h₂,_⟩ := (D.pair _ _).mp he
  have h₀ := (mul_eq_zero.mp h₁).resolve_right hz
  rw [h₀,zero_mul,zero_mul,mul_zero,add_zero,eq_comm] at h₂
  have hxa := two_cuts_line E.na E.xa E.za E.forms.ac ((mul_eq_zero.mp h₂).resolve_right hx) h₀
  exact H.ray_ne he (ray_of_mem hu hxa)

lemma two (hc : 1-c ≠ 0) : ¬ Starts (revOp h) 3 E.a := by
  intro ht
  apply D.initial D.reaches (by rwa [E.point_x]) (by rw [E.point_z]; exact one_ne_zero)
  exact (hasSucc_rev _ _).mp (starts_source (D.skip (n := 1) ht))

lemma eta (hq : q ≠ 0) : (1-c)*r+c*q ≠ 0 := by
  intro h₀
  have h₁ := E.point_ne (r := 0) (t := 1-c) (Or.inr (Or.inl (neg_ne_zero.mpr hq)))
  have h₂ := E.point_ne (s := c) (t := 0) (Or.inl (one_ne_zero : (1 : ℂ) ≠ 0))
  apply no_two_cycle D.only.sq.base.finite h₁ h₂
  · rw [D.pair]
    simp only [E.point_x,E.point_y,E.point_z]
    exact ⟨by ring,by ring,by linear_combination -h₀⟩
  rw [D.pair]
  simp only [E.point_x,E.point_y,E.point_z]
  exact ⟨by ring,by ring,by ring⟩


omit D in
lemma r_ne (J : Inner h z E 1 0 1 p q r) : r ≠ 0 := by
  have hh := J.outside E.az E.ax J.reaches
  rwa [E.point_y,sub_self,mul_zero,zero_add] at hh

omit D in
lemma third (J : Inner h z E 1 0 1 p q r) :
    tensorVecQ (E.point r (r+q) 0) (E.point 0 r 1) ∈ opKerQ h := by
  rw [J.pair]
  simp only [E.point_x,E.point_y,E.point_z]
  exact ⟨by ring,by ring,by ring⟩

omit D in
lemma four (J : Inner h z E 1 0 1 p q r) (hq : q ≠ 0) : ¬ Starts (revOp h) 5 E.a := by
  intro ht
  have ht' := J.skip (n := 3) ht
  have hh := J.reaches
  rw [sub_self,mul_zero,zero_add] at ht' hh
  have hn := E.point_ne (s := r+q) (t := 0) (Or.inl J.r_ne)
  have h₃ := hh.step hn J.third
  obtain ⟨v,hv,hv',he⟩ := starts_next (hh.lift hn J.third ht')
  have h₄ := (edge_rev _ _ _).mp he
  have he' := ((J.pair _ _).mp h₄).2.1
  rw [E.point_x,E.point_y] at he'
  have hz : ev z v ≠ 0 := by
    intro h₀
    rw [h₀,zero_mul,zero_mul,mul_zero,add_zero,eq_comm] at he'
    have hx := (mul_eq_zero.mp he').resolve_right J.r_ne
    exact h₃.ray_ne h₄ (ray_of_mem hv (two_cuts_line E.na E.xa E.za E.forms.ac hx h₀))
  have hx : ev E.x v ≠ 0 := by
    intro h₀
    exact mul_ne_zero hz hq (by rw [h₀] at he'; linear_combination he')
  exact J.initial (h₃.step hv h₄) hx hz ((hasSucc_rev _ _).mp (starts_source hv'))

end Inner

end
end G10
end QR3
end PU2
