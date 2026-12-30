module

public import PU2.QutritRank4SkewFrame

@[expose] public section


/-!
# The terminal case of the skew theorem

Let a be the vector dual to the third letter. If a has no successor,
the first two rows of a pair determine the entire pair. The commutator
leaves exactly five free entries there. Each entry of the remaining row
is a combination of these five. The converse test rules out a nonzero
scalar solution. The two-row obstruction now applies without a separate
case split on the rank of the mixed coefficients.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
open scoped Matrix BigOperators
noncomputable section

variable {h : TwoQuditOp 3} {e : Frame} {x y z u v : V} {M : Pair}

/-- Evaluation of a binary quadratic in a pair. -/
def Quad.read (p : Quad) (M : Pair) (x y : V) :=
  p.a * val₂ M x x + p.b * val₂ M x y + p.c * val₂ M y y

lemma Quad.read_tensor (p : Quad) (x y v : V) :
    p.read (tensorVecQ v v) x y = p.atPair (ev x v) (ev y v) := by
  simp only [read,atPair,val₂_tensor]
  ring

lemma Quad.read_word (p : Quad) (x y : V) (ψ : Series h) (m : ℕ) (s : Fin m → Fin 3) :
    coeffAt ψ m s (p.val (gen h x) (gen h y)) =
      p.read (firstPair (ψ (m+2)).val s) x y := by
  simp only [Quad.val,map_add,map_smul,smul_eq_mul,coeff_pair,read]

lemma Lin.read_left (l : Lin) (M : Pair) (x y z : V) :
    val₂ M (l.val x y) z = l.a * val₂ M x z + l.b * val₂ M y z := by
  rw [Lin.val,val₂_add_left,val₂_smul_left,val₂_smul_left]

lemma Lin.read_right (l : Lin) (M : Pair) (x y z : V) :
    val₂ M z (l.val x y) = l.a * val₂ M z x + l.b * val₂ M z y := by
  rw [Lin.val,val₂_add_right,val₂_smul_right,val₂_smul_right]

lemma Lin.eval (l : Lin) (x y v : V) :
    ev (l.val x y) v = l.atPair (ev x v) (ev y v) := by
  rw [ev_comm,Lin.val,map_add,map_smul,map_smul,ev_comm v x,ev_comm v y]
  rfl

lemma center_eq (e : Frame) (h₀ : val₂ M e.a e.a = 0)
    (h₁ : val₂ M e.a e.b = 0) (h₂ : val₂ M e.b e.b = 0)
    (hc : val₂ M e.a e.b = val₂ M e.b e.a)
    (h₃ : val₂ M e.a e.c = 0) (h₄ : val₂ M e.b e.c = 0) :
    firstEval e.a M = 0 ∧ firstEval e.b M = 0 :=
  ⟨one_row_zero e _ h₀ h₁ h₃,one_row_zero e _ (hc.symm.trans h₁) h₂ h₄⟩

def frontFive (e : Frame) : Fin 5 → V × V :=
  ![(e.a,e.a),(e.a,e.b),(e.b,e.b),(e.a,e.c),(e.b,e.c)]

lemma Bad.front_chart (B : Bad h e) (ht : ¬ HasSucc h (pole e)) : Chart h (frontFive e) := by
  refine ⟨B.dimK,?_⟩
  rw [injective_iff_map_eq_zero]
  intro M he
  have hh := center_eq e (M := M.val) (congrFun he 0) (congrFun he 1) (congrFun he 2)
    (B.comm _ M.property) (congrFun he 3) (congrFun he 4)
  have hm := M.property
  have hp := pole_row e hh.1 hh.2
  have hz : firstEval e.c M.val = 0 := by
    by_contra hn
    exact ht ⟨_,hn,hp ▸ hm⟩
  apply Subtype.ext
  rw [hp,hz]
  ext p
  simp [tensorVecQ]

def Rule (h : TwoQuditOp 3) (e : Frame) (x : V) (l : Lin) (p : Quad) : Prop :=
  ∀ M ∈ opKerQ h, val₂ M e.c x = val₂ M (l.val e.a e.b) e.c + p.read M e.a e.b

lemma front_rule (H : Chart h (frontFive e)) (x : V) : ∃ l p, Rule h e x l p := by
  obtain ⟨a,b,c,d,f,he⟩ := H.five e.c x
  refine ⟨⟨d,f⟩,⟨a,b,c⟩,?_⟩
  intro M hm
  have ht : val₂ M e.c x = a * val₂ M e.a e.a + b * val₂ M e.a e.b +
      c * val₂ M e.b e.b + d * val₂ M e.a e.c + f * val₂ M e.b e.c := he M hm
  rw [ht,Lin.read_left,Quad.read]
  abel

variable {l m L : Lin} {p q r : Quad}

lemma Rule.word (hr : Rule h e x l p) :
    gen h e.c * gen h x = l.val (gen h e.a) (gen h e.b) * gen h e.c +
      p.val (gen h e.a) (gen h e.b) := by
  apply coeff_ext
  intro ψ n s
  rw [Lin.gen_val,map_add,coeff_pair,coeff_pair,Quad.read_word]
  exact hr _ (firstPair_mem (ψ (n+2)).property s)

lemma Rule.match_coordinate (hr : Rule h e x l p) {M N : Pair}
    (hm : M ∈ opKerQ h)
    (hh : ∀ i, val₂ M (frontFive e i).1 (frontFive e i).2 =
      val₂ N (frontFive e i).1 (frontFive e i).2)
    (hn : val₂ N e.c x = val₂ N (l.val e.a e.b) e.c + p.read N e.a e.b) :
    val₂ M e.c x = val₂ N e.c x := by
  have h₀ : val₂ M e.a e.a = val₂ N e.a e.a := hh 0
  have h₁ : val₂ M e.a e.b = val₂ N e.a e.b := hh 1
  have h₂ : val₂ M e.b e.b = val₂ N e.b e.b := hh 2
  have h₃ : val₂ M e.a e.c = val₂ N e.a e.c := hh 3
  have h₄ : val₂ M e.b e.c = val₂ N e.b e.c := hh 4
  rw [hr _ hm,hn,Lin.read_left,Lin.read_left,Quad.read,Quad.read,h₀,h₁,h₂,h₃,h₄]

lemma front_complete (hc : Comm h e.a e.b) (H : Chart h (frontFive e))
    (h₁ : Rule h e e.a l p) (h₂ : Rule h e e.b m q) (h₃ : Rule h e e.c L r)
    (hc' : val₂ M e.a e.b = val₂ M e.b e.a)
    (ha : val₂ M e.c e.a = val₂ M (l.val e.a e.b) e.c + p.read M e.a e.b)
    (hb : val₂ M e.c e.b = val₂ M (m.val e.a e.b) e.c + q.read M e.a e.b)
    (hz : val₂ M e.c e.c = val₂ M (L.val e.a e.b) e.c + r.read M e.a e.b) :
    M ∈ opKerQ h := by
  obtain ⟨N,hN,hh⟩ := H.matching M
  have he : N = M := by
    apply rows_eq e
    · exact row_eq e _ (hh 0) (hh 1) (hh 3)
    · have ht : val₂ N e.b e.a = val₂ M e.b e.a :=
        ((hc _ hN).symm.trans (hh 1)).trans hc'
      exact row_eq e _ ht (hh 2) (hh 4)
    · exact row_eq e _ (h₁.match_coordinate hN hh ha)
        (h₂.match_coordinate hN hh hb) (h₃.match_coordinate hN hh hz)
  exact he ▸ hN

def Lin.withoutX (l : Lin) : Lin := ⟨1-l.a,-l.b⟩
def Lin.withoutY (l : Lin) : Lin := ⟨-l.a,1-l.b⟩

lemma Lin.withoutX_val {A : Type*} [AddCommGroup A] [Module ℂ A] (l : Lin) (x y : A) :
    x - l.withoutX.val x y = l.val x y := by
  unfold withoutX val
  module

lemma Lin.withoutY_val {A : Type*} [AddCommGroup A] [Module ℂ A] (l : Lin) (x y : A) :
    y - l.withoutY.val x y = l.val x y := by
  unfold withoutY val
  module

lemma point_ne {s t : ℂ} (hx : ev x v = s) (hy : ev y v = t) (hn : s ≠ 0 ∨ t ≠ 0) :
    v ≠ 0 := by
  intro he
  rw [he,map_zero] at hx hy
  exact hn.elim (fun hh => hh hx.symm) (fun hh => hh hy.symm)

lemma Bad.excludes (B : Bad h e) (H : Chart h (frontFive e))
    (h₁ : Rule h e e.a l p) (h₂ : Rule h e e.b m q) (h₃ : Rule h e e.c L r) :
    Excludes l.withoutX m.withoutY L p q r := by
  intro s t u hn hs
  obtain ⟨ha,hb,hc⟩ := hs
  obtain ⟨v,hx,hy,hz⟩ := frame_point e s t u
  apply no_loop B.finite (point_ne hx hy hn)
  apply front_complete B.comm H h₁ h₂ h₃
  · rw [val₂_tensor,val₂_tensor,mul_comm]
  · rw [val₂_tensor,val₂_tensor,Quad.read_tensor,Lin.eval,hx,hy,hz]
    simp only [Lin.withoutX,Lin.atPair] at ha ⊢
    linear_combination ha
  · rw [val₂_tensor,val₂_tensor,Quad.read_tensor,Lin.eval,hx,hy,hz]
    simp only [Lin.withoutY,Lin.atPair] at hb ⊢
    linear_combination hb
  · rw [val₂_tensor,val₂_tensor,Quad.read_tensor,Lin.eval,hx,hy,hz]
    exact hc

/-- Under the putative counterexample hypotheses the pole cannot be
terminal. This proves case H1 for arbitrary qutrit interactions. -/
theorem Bad.pole_succ (B : Bad h e) : HasSucc h (pole e) := by
  by_contra ht
  have H := B.front_chart ht
  obtain ⟨l,p,h₁⟩ := front_rule H e.a
  obtain ⟨m,q,h₂⟩ := front_rule H e.b
  obtain ⟨L,r,h₃⟩ := front_rule H e.c
  have he := B.excludes H h₁ h₂ h₃
  apply (B.twoRows ht).obstruction (l := l.withoutX) (m := m.withoutY)
    (gen h e.c) _ _ h₃.word he
  · rw [Lin.withoutX_val]
    exact h₁.word
  · rw [Lin.withoutY_val]
    exact h₂.word

theorem Bad.pole_pred (B : Bad h e) : HasPred h (pole e) := by
  obtain ⟨v,hv,he⟩ := B.reverse.pole_succ
  exact ⟨v,hv,by rwa [← mem_pred,← succ_rev,mem_succ]⟩

theorem terminal_cutoff (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hc : Comm h e.a e.b) (ht : ¬ HasSucc h (pole e) ∨ ¬ HasPred h (pole e))
    (hf : IsFF1DOpenQ h 6) : ∀ n, IsFF1DOpenQ h n := by
  by_contra hn
  have B : Bad h e := ⟨hk,hc,hn,hf⟩
  exact ht.elim (fun hn => hn B.pole_succ) (fun hn => hn B.pole_pred)


/-- The plane of commuting letters consists exactly of the equations
through the pole. -/
lemma plane_iff (e : Frame) (x : V) :
    x ∈ Submodule.span ℂ {e.a,e.b} ↔ ev x (pole e) = 0 := by
  rw [ev_comm]
  constructor
  · intro hm
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hm
    rw [map_add,map_smul,map_smul,ev_comm _ e.a,ev_comm _ e.b,pole_a,pole_b,smul_zero,
      smul_zero,add_zero]
  · intro he
    obtain ⟨a,b,c,rfl⟩ := e.expansion x
    simp only [map_add,map_smul,ev_comm _ e.a,ev_comm _ e.b,ev_comm _ e.c,pole_a,pole_b,
      pole_c,mul_zero,zero_add,smul_eq_mul,mul_one] at he
    rw [he,zero_smul,add_zero]
    exact Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩

lemma frame_with_pole (hi : LinearIndependent ℂ ![x,y]) (hx : ev x (pole e) = 0)
    (hy : ev y (pole e) = 0) : LinearIndependent ℂ ![x,y,e.c] := by
  apply third_outside (S := LinearMap.ker (ev (pole e))) hi
  · rw [LinearMap.mem_ker,ev_comm,hx]
  · rw [LinearMap.mem_ker,ev_comm,hy]
  · rw [LinearMap.mem_ker,ev_comm,pole_c]
    exact one_ne_zero

lemma same_pole (e f : Frame) (ha : ev f.a (pole e) = 0) (hb : ev f.b (pole e) = 0)
    (hc : ev f.c (pole e) = 1) : pole f = pole e :=
  frame_eq f ((pole_a f).trans ha.symm) ((pole_b f).trans hb.symm) ((pole_c f).trans hc.symm)

/-- Align a successor with the second axis and the predecessor with
either the first axis or the second one. -/
structure Aligned (h : TwoQuditOp 3) (e : Frame) where
  bad : Bad h e
  b : V
  c : V
  forward : tensorVecQ (pole e) b ∈ opKerQ h
  backward : tensorVecQ c (pole e) ∈ opKerQ h
  bx : ev e.a b = 0
  by_ne : ev e.b b ≠ 0
  choice : (ev e.a c ≠ 0 ∧ ev e.b c = 0) ∨ (ev e.a c = 0 ∧ ev e.b c ≠ 0)

lemma Bad.pole_li (B : Bad h e) {b : V} (hb : b ≠ 0)
    (he : tensorVecQ (pole e) b ∈ opKerQ h) : LinearIndependent ℂ ![pole e,b] := by
  apply li_of_not_smul (pole_ne e)
  intro t ht
  have hn : t ≠ 0 := by
    intro hz
    exact hb (by rw [← ht,hz,zero_smul])
  rw [← ht,tensor_scale_right] at he
  exact no_loop B.finite (pole_ne e) (((opKerQ h).smul_mem_iff hn).mp he)

lemma independent_if_sep {b : V} (hx : x ≠ 0) (hx' : ev x b = 0) (hy : ev y b ≠ 0) :
    LinearIndependent ℂ ![x,y] := by
  apply li_of_not_smul hx
  intro t ht
  apply hy
  rw [← ht,ev_comm,map_smul,ev_comm,hx',smul_zero]

lemma aligned_letters {b c : V} (hb : LinearIndependent ℂ ![pole e,b])
    (hc : LinearIndependent ℂ ![pole e,c]) :
    ∃ x y : V, LinearIndependent ℂ ![x,y] ∧ ev x (pole e) = 0 ∧ ev y (pole e) = 0 ∧
      ev x b = 0 ∧ ev y b ≠ 0 ∧
        ((ev x c ≠ 0 ∧ ev y c = 0) ∨ (ev x c = 0 ∧ ev y c ≠ 0)) := by
  let x := normal (pole e) b
  have hx : x ≠ 0 := normal_ne hb
  have ha : ev x (pole e) = 0 := normal_left _ _
  have hx' : ev x b = 0 := normal_right _ _
  obtain ⟨v,hv,hv'⟩ := sep_eval (pairLI_flip hb)
  by_cases ht : ev x c = 0
  · have hl := independent_if_sep hx hx' hv
    have he : ev v c ≠ 0 := by
      intro hz
      have hp := two_cuts_line (pole_ne e) ha hv' hl ht hz
      obtain ⟨t,ht'⟩ := Submodule.mem_span_singleton.mp hp
      exact pairLI_smul hc ht'
    exact ⟨x,v,hl,ha,hv',hx',hv,Or.inr ⟨ht,he⟩⟩
  · let y := v - (ev v c / ev x c) • x
    have hy (w : V) : ev y w = ev v w - ev v c / ev x c * ev x w := by
      unfold y
      rw [ev_comm,map_sub,map_smul,ev_comm _ v,ev_comm w x]
      rfl
    have hy' : ev y b ≠ 0 := by rw [hy,hx',mul_zero,sub_zero]; exact hv
    exact ⟨x,y,independent_if_sep hx hx' hy',ha,
      by rw [hy,ha,hv',mul_zero,sub_zero],hx',hy',Or.inl
        ⟨ht,by rw [hy,div_mul_cancel₀ _ ht,sub_self]⟩⟩

theorem Bad.align (B : Bad h e) : ∃ f : Frame, Nonempty (Aligned h f) := by
  obtain ⟨b,hb,hf⟩ := B.pole_succ
  obtain ⟨c,hc,hg⟩ := B.pole_pred
  have hc' := B.reverse.pole_li hc (by rwa [← mem_succ,succ_rev,mem_pred])
  obtain ⟨x,y,hi,ha,hd,hx,hy,hu⟩ := aligned_letters (B.pole_li hb hf) hc'
  let f : Frame := ⟨x,y,e.c,frame_with_pole hi ha hd⟩
  have he : pole f = pole e := same_pole e f ha hd (pole_c e)
  have hb' : Bad h f := B.change ((plane_iff e x).mpr ha) ((plane_iff e y).mpr hd)
  exact ⟨f,⟨⟨hb',b,c,by rw [he]; exact hf,by rw [he]; exact hg,hx,hy,hu⟩⟩⟩

end
end QSkew
end PU2
