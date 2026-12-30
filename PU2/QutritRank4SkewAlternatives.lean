module

public import PU2.QutritRank4SkewTerminal

@[expose] public section


/-!
# Reduction to binary and separated presentations

After the terminal case there are both incoming and outgoing product
edges at the pole. Project the pair space onto the three symmetric
binary coordinates. Rank loss gives a nonzero binary quadratic relation.
At full rank the two product edges independently adjust the remaining
coordinates, giving a complete five-coordinate presentation.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QFront QWord
open scoped Matrix BigOperators
noncomputable section

variable {h : TwoQuditOp 3} {e : Frame} {x y u v : V} {p q r : Quad}
    {A B : ℂ} {M N : Pair}

def binary (e : Frame) : Fin 3 → V × V := ![(e.a,e.a),(e.a,e.b),(e.b,e.b)]

def Full (h : TwoQuditOp 3) (e : Frame) := Function.Surjective (sample h (binary e))

def BinaryRel (h : TwoQuditOp 3) (e : Frame) (p : Quad) : Prop :=
  ∀ M ∈ opKerQ h, p.read M e.a e.b = 0

lemma rel_of_not_full (hn : ¬ Full h e) : ∃ p : Quad, p.nz ∧ BinaryRel h e p := by
  have hl : Module.finrank ℂ (LinearMap.range (sample h (binary e))) < 3 := by
    by_contra! hge
    apply hn
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rwa [Module.finrank_fin_fun]
  obtain ⟨w,hw,he⟩ := EdgeRank.exists_annihilator _ hl
  refine ⟨⟨w 0,w 1,w 2⟩,?_,?_⟩
  · by_contra hbad
    simp only [Quad.nz,ne_eq,not_or,not_not] at hbad
    apply hw
    funext i
    fin_cases i
    · exact hbad.1
    · exact hbad.2.1
    · exact hbad.2.2
  · intro M hm
    have hh := he _ (LinearMap.mem_range_self (sample h (binary e)) ⟨M,hm⟩)
    rw [dotProduct,Fin.sum_univ_three] at hh
    exact hh

lemma BinaryRel.word (hp : BinaryRel h e p) : p.val (gen h e.a) (gen h e.b) = 0 := by
  apply coeff_ext
  intro ψ n t
  rw [Quad.read_word,map_zero]
  exact hp _ (firstPair_mem (ψ (n+2)).property t)

lemma BinaryRel.factors (hp : BinaryRel h e p) (hn : p.nz) (hc : Comm h e.a e.b) :
    ∃ l m : Lin, l.nz ∧ m.nz ∧
      Vanishes h (l.val e.a e.b) (m.val e.a e.b) ∧
      Vanishes h (m.val e.a e.b) (l.val e.a e.b) := by
  obtain ⟨l,m,hl,hm,rfl⟩ := p.factor hn
  have hv : Vanishes h (l.val e.a e.b) (m.val e.a e.b) := by
    intro M hM
    rw [ev_swap_pair]
    change val₂ M (l.val e.a e.b) (m.val e.a e.b) = 0
    rw [Lin.read_left,Lin.read_right,Lin.read_right,← hc _ hM]
    have he := hp _ hM
    simp only [Quad.read,Lin.times] at he
    linear_combination he
  refine ⟨l,m,hl,hm,hv,?_⟩
  intro M hM
  rw [ev_swap_pair]
  exact ((hc.mixed m.a m.b l.a l.b) M hM).trans (hv.first _ hM)

/-- The free fourth coordinate is chosen along the incoming edge. -/
def sideFive (e : Frame) (u : V) : Fin 5 → V × V :=
  ![(e.a,e.a),(e.a,e.b),(e.b,e.b),(u,e.c),(e.c,e.b)]

lemma chart_of_surj {k : ℕ} {w : Fin k → V × V} (hk : Module.finrank ℂ (opKerQ h) = k)
    (hs : Function.Surjective (sample h w)) : Chart h w := by
  refine ⟨hk,LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_)⟩
  have he := LinearMap.finrank_range_add_finrank_ker (sample h w)
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_fin_fun,hk] at he
  omega

lemma val₂_add (M N : Pair) (x y : V) :
    val₂ (M+N) x y = val₂ M x y + val₂ N x y := by
  simp [val₂]

lemma val₂_smul (c : ℂ) (M : Pair) (x y : V) :
    val₂ (c • M) x y = c * val₂ M x y := by
  simp [val₂]

lemma Aligned.chart (D : Aligned h e) (hf : Full h e) (hu : ev u D.c ≠ 0)
    (hz : ev u (pole e) = 0) : Chart h (sideFive e u) := by
  apply chart_of_surj D.bad.dimK
  intro t
  obtain ⟨W,hW⟩ := hf ![t 0,t 1,t 2]
  have h₀ : val₂ W.val e.a e.a = t 0 := congrFun hW 0
  have h₁ : val₂ W.val e.a e.b = t 1 := congrFun hW 1
  have h₂ : val₂ W.val e.b e.b = t 2 := congrFun hW 2
  let a := (t 3 - val₂ W.val u e.c) / ev u D.c
  let b := (t 4 - val₂ W.val e.c e.b) / ev e.b D.b
  let N := W.val + a • tensorVecQ D.c (pole e) + b • tensorVecQ (pole e) D.b
  have hN : N ∈ opKerQ h := (opKerQ h).add_mem
    ((opKerQ h).add_mem W.property ((opKerQ h).smul_mem _ D.backward))
    ((opKerQ h).smul_mem _ D.forward)
  refine ⟨⟨N,hN⟩,?_⟩
  funext i
  rw [sample_apply]
  fin_cases i <;>
    simp [sideFive,N,val₂_add,val₂_smul,val₂_tensor,h₀,h₁,h₂,pole_a,pole_b,pole_c,hz,
      a,b,div_mul_cancel₀ _ hu,div_mul_cancel₀ _ D.by_ne]

def RuleSide (e : Frame) (u : V) (p : Quad) (A B : ℂ) (M : Pair) :=
  p.read M e.a e.b + A * val₂ M u e.c + B * val₂ M e.c e.b

lemma Chart.side (H : Chart h (sideFive e u)) (x y : V) :
    ∃ p : Quad, ∃ A B : ℂ, ∀ M ∈ opKerQ h, val₂ M x y = RuleSide e u p A B M := by
  obtain ⟨a,b,c,d,f,he⟩ := H.five x y
  exact ⟨⟨a,b,c⟩,d,f,he⟩

lemma Aligned.pure (D : Aligned h e) (H : Chart h (sideFive e u)) (hu : ev u D.c ≠ 0)
    (hz : ev u (pole e) = 0) (hx : val₂ (tensorVecQ (pole e) D.b) x y = 0)
    (hy : val₂ (tensorVecQ D.c (pole e)) x y = 0) :
    ∃ p : Quad, ∀ M ∈ opKerQ h, val₂ M x y = p.read M e.a e.b := by
  obtain ⟨p,A,B,he⟩ := H.side x y
  have ha := he _ D.backward
  have hb := he _ D.forward
  rw [hy] at ha
  rw [hx] at hb
  simp [RuleSide,Quad.read,val₂_tensor,pole_a,pole_b,pole_c,hz,hu,D.by_ne] at ha hb
  refine ⟨p,?_⟩
  intro M hm
  simpa [RuleSide,ha,hb] using he M hm

/-- Data for the separated mixed equations, with v the letter before z
in the second equation and u the complementary letter. -/
def Conditions (e : Frame) (u v : V) (p q r : Quad) (A B : ℂ) (M : Pair) : Prop :=
  val₂ M e.a e.b = val₂ M e.b e.a ∧
  val₂ M e.c e.a = p.read M e.a e.b ∧
  val₂ M v e.c = q.read M e.a e.b ∧
  val₂ M e.c e.c = RuleSide e u r A B M

structure Sides (h : TwoQuditOp 3) (e : Frame) (u v : V) where
  bad : Bad h e
  p : Quad
  q : Quad
  r : Quad
  A : ℂ
  B : ℂ
  tests : ∀ M, M ∈ opKerQ h ↔ Conditions e u v p q r A B M

lemma side_unique (ho : (u = e.a ∧ v = e.b) ∨ (u = e.b ∧ v = e.a))
    (hm : Conditions e u v p q r A B M) (hn : Conditions e u v p q r A B N)
    (he : ∀ i, val₂ M (sideFive e u i).1 (sideFive e u i).2 =
      val₂ N (sideFive e u i).1 (sideFive e u i).2) : M = N := by
  have h₀ : val₂ M e.a e.a = val₂ N e.a e.a := he 0
  have h₁ : val₂ M e.a e.b = val₂ N e.a e.b := he 1
  have h₂ : val₂ M e.b e.b = val₂ N e.b e.b := he 2
  have h₃ : val₂ M u e.c = val₂ N u e.c := he 3
  have h₄ : val₂ M e.c e.b = val₂ N e.c e.b := he 4
  have hs (w : Quad) : w.read M e.a e.b = w.read N e.a e.b := by
    rw [Quad.read,Quad.read,h₀,h₁,h₂]
  obtain ⟨hM,hMp,hMq,hMr⟩ := hm
  obtain ⟨hN,hNp,hNq,hNr⟩ := hn
  have h₅ := (hMq.trans (hs q)).trans hNq.symm
  have h₆ : val₂ M e.c e.c = val₂ N e.c e.c := by
    rw [hMr,hNr,RuleSide,RuleSide,hs,h₃,h₄]
  apply rows_eq e
  · apply row_eq e _ h₀ h₁
    rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h₃
    · exact h₅
  · apply row_eq e _ ((hM.symm.trans h₁).trans hN) h₂
    rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h₅
    · exact h₃
  · exact row_eq e _ ((hMp.trans (hs p)).trans hNp.symm) h₄ h₆

lemma Aligned.sides (D : Aligned h e) (hf : Full h e)
    (ho : (u = e.a ∧ v = e.b) ∨ (u = e.b ∧ v = e.a))
    (hu : ev u D.c ≠ 0) (hv : ev v D.c = 0) : Nonempty (Sides h e u v) := by
  have hz : ev u (pole e) = 0 := ho.elim (fun t => t.1 ▸ pole_a e) (fun t => t.1 ▸ pole_b e)
  have hw : ev v (pole e) = 0 := ho.elim (fun t => t.2 ▸ pole_b e) (fun t => t.2 ▸ pole_a e)
  have H := D.chart hf hu hz
  obtain ⟨p,hp⟩ := D.pure (x := e.c) (y := e.a) H hu hz
    (by rw [val₂_tensor,D.bx,mul_zero]) (by rw [val₂_tensor,pole_a,mul_zero])
  obtain ⟨q,hq⟩ := D.pure (x := v) (y := e.c) H hu hz
    (by rw [val₂_tensor,hw,zero_mul]) (by rw [val₂_tensor,hv,zero_mul])
  obtain ⟨r,A,B,hr⟩ := H.side e.c e.c
  have ht (M : Pair) (hm : M ∈ opKerQ h) : Conditions e u v p q r A B M :=
    ⟨D.bad.comm _ hm,hp _ hm,hq _ hm,hr _ hm⟩
  refine ⟨⟨D.bad,p,q,r,A,B,?_⟩⟩
  intro M
  refine ⟨ht M,?_⟩
  intro hM
  obtain ⟨N,hN,he⟩ := H.matching M
  exact side_unique ho (ht N hN) hM he ▸ hN

theorem alternatives (B : Bad h e) :
    ∃ f : Frame, Nonempty (Sides h f f.a f.b) ∨ Nonempty (Sides h f f.b f.a) ∨
      (Bad h f ∧ ∃ p : Quad, p.nz ∧ BinaryRel h f p) := by
  obtain ⟨f,⟨D⟩⟩ := B.align
  refine ⟨f,?_⟩
  by_cases hf : Full h f
  · rcases D.choice with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl (D.sides hf (Or.inl ⟨rfl,rfl⟩) ha hb)
    · exact Or.inr (Or.inl (D.sides hf (Or.inr ⟨rfl,rfl⟩) hb ha))
  · exact Or.inr (Or.inr ⟨D.bad,rel_of_not_full hf⟩)


/-- The same relations in an arbitrary complex associative algebra. -/
structure Laws {E : Type*} [Ring E] [Algebra ℂ E]
    (x y z u v : E) (p q r : Quad) (A B : ℂ) : Prop where
  comm : x*y = y*x
  zx : z*x = p.val x y
  vz : v*z = q.val x y
  zz : z*z = r.val x y + A • (u*z) + B • (z*y)

def SeparateNoPoint (p q r : Quad) (A B : ℂ) : Prop :=
  ∀ s t w : ℂ, (s ≠ 0 ∨ t ≠ 0) → w*s = p.atPair s t → t*w = q.atPair s t →
    w*w ≠ r.atPair s t + A*(s*w) + B*(w*t)

def SharedNoPoint (p q r : Quad) (A B : ℂ) : Prop :=
  ∀ s t w : ℂ, (s ≠ 0 ∨ t ≠ 0) → w*s = p.atPair s t → s*w = q.atPair s t →
    w*w ≠ r.atPair s t + A*(t*w) + B*(w*t)

lemma Sides.laws (D : Sides h e u v) :
    Laws (gen h e.a) (gen h e.b) (gen h e.c) (gen h u) (gen h v) D.p D.q D.r D.A D.B := by
  refine ⟨D.bad.comm.mul,?_,?_,?_⟩
  · apply coeff_ext
    intro ψ n t
    rw [coeff_pair,Quad.read_word]
    exact ((D.tests _).mp (firstPair_mem (ψ (n+2)).property t)).2.1
  · apply coeff_ext
    intro ψ n t
    rw [coeff_pair,Quad.read_word]
    exact ((D.tests _).mp (firstPair_mem (ψ (n+2)).property t)).2.2.1
  · apply coeff_ext
    intro ψ n t
    simp only [coeff_pair,map_add,map_smul,smul_eq_mul,Quad.read_word]
    exact ((D.tests _).mp (firstPair_mem (ψ (n+2)).property t)).2.2.2

lemma Sides.separate (D : Sides h e e.a e.b) :
    SeparateNoPoint D.p D.q D.r D.A D.B := by
  intro s t w hn hp hq hr
  obtain ⟨v,hx,hy,hz⟩ := frame_point e s t w
  apply no_loop D.bad.finite (point_ne hx hy hn)
  rw [D.tests]
  simp only [Conditions,RuleSide,val₂_tensor,Quad.read_tensor,hx,hy,hz]
  exact ⟨mul_comm _ _,hp,hq,hr⟩

lemma Sides.shared (D : Sides h e e.b e.a) :
    SharedNoPoint D.p D.q D.r D.A D.B := by
  intro s t w hn hp hq hr
  obtain ⟨v,hx,hy,hz⟩ := frame_point e s t w
  apply no_loop D.bad.finite (point_ne hx hy hn)
  rw [D.tests]
  simp only [Conditions,RuleSide,val₂_tensor,Quad.read_tensor,hx,hy,hz]
  exact ⟨mul_comm _ _,hp,hq,hr⟩

def Quad.flip (p : Quad) : Quad := ⟨p.c,p.b,p.a⟩

lemma Quad.flip_pair (p : Quad) (s t : ℂ) : p.flip.atPair t s = p.atPair s t := by
  unfold flip atPair
  ring

def exchange (e : Frame) : Frame :=
  ⟨e.b,e.a,e.c,by
    apply triple_of_cancel
    intro a b c he
    rw [add_comm (a • e.b)] at he
    obtain ⟨hb,ha,hc⟩ := triple_cancel e.li he
    exact ⟨ha,hb,hc⟩⟩

lemma Quad.read_reverse (p : Quad) (M : Pair) (x y : V) :
    p.read (flipPair M) x y = p.flip.read M y x := by
  simp only [Quad.read,val₂_flip,flip]
  ring

def Sides.swap (D : Sides h e e.a e.b) :
    Sides (revOp h) (exchange e) (exchange e).a (exchange e).b where
  bad := ⟨D.bad.reverse.dimK,D.bad.comm.reverse.symm,D.bad.reverse.finite,D.bad.reverse.live⟩
  p := D.q.flip
  q := D.p.flip
  r := D.r.flip
  A := D.B
  B := D.A
  tests M := by
    rw [flip_mem,D.tests]
    simp only [Conditions,RuleSide,exchange,val₂_flip,Quad.read_reverse]
    rw [add_right_comm (D.r.flip.read _ _ _)]
    tauto

end
end QSkew
end PU2
