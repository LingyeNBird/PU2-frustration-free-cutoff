module

public import PU2.OneDUndecidableRegisters

@[expose] public section


/-!
# A single finite register program for the halting problem

The input e starts in counter 0. Counter 1 counts completed tests.
The primitive recursive evaluator is compiled using the verified
register combinators. This also relates successful running time to
the evaluator's witness, avoiding a complexity assumption on the compiler.
-/
namespace PU2.Register

open Function Nat.Partrec Nat.Partrec.Code Denumerable Encodable

abbrev PC := List Stmt
abbrev Config := PC × Store

/-- One dispatch. The empty continuation is absorbing. -/
def tick : Config → Config
  | ([],s) => ([],s)
  | (.skip::l,s) => (l,s)
  | (.set i a::l,s) => (l,put s i (a.read s))
  | (.seq p q::l,s) => (p::q::l,s)
  | (.loop i p::l,s) =>
      if s i = 0 then (l,s) else (p :: .loop i p :: l,s)

def Done (k : ℕ) (l : PC) (s : Store) : Prop := (tick^[k] (l,s)).1 = []

lemma tick_zero (s : Store) (k : ℕ) : tick^[k] ([],s) = ([],s) :=
  iterate_fixed rfl k

lemma Done.more {k k' : ℕ} {l : PC} {s : Store}
    (h : Done k l s) (he : k ≤ k') : Done k' l s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he
  unfold Done at *
  rw [add_comm,iterate_add_apply]
  generalize tick^[k] (l,s) = x at *
  obtain ⟨x,y⟩ := x
  change x = [] at h
  subst x
  rw [tick_zero]

lemma Run.exec {p s t} (h : Run p s t) (l : PC) :
    ∃ k, tick^[k] (p::l,s) = (l,t) := by
  induction h generalizing l with
  | skip => exact ⟨1,rfl⟩
  | set => exact ⟨1,rfl⟩
  | @seq p q _ _ _ _ _ ih ig =>
    obtain ⟨j,hj⟩ := ih (q::l)
    obtain ⟨k,hk⟩ := ig l
    refine ⟨k+j+1,?_⟩
    rw [iterate_succ_apply,tick,iterate_add_apply,hj,hk]
  | stop hz =>
    refine ⟨1,?_⟩
    rw [iterate_one,tick,ite_eq_left hz]
  | @more i p _ _ _ hn _ _ ih ig =>
    obtain ⟨j,hj⟩ := ih (.loop i p::l)
    obtain ⟨k,hk⟩ := ig l
    refine ⟨k+j+1,?_⟩
    rw [iterate_succ_apply,tick,ite_eq_right hn,iterate_add_apply,hj,hk]

lemma Run.unique {p s t u} (h : Run p s t) (g : Run p s u) : t = u := by
  obtain ⟨j,hj⟩ := h.exec []
  obtain ⟨k,hk⟩ := g.exec []
  have he : ([],t) = (([],u) : Config) := calc
    _ = tick^[k+j] ([p],s) := by rw [iterate_add_apply,hj,tick_zero]
    _ = _ := by rw [add_comm,iterate_add_apply,hk,tick_zero]
  exact congrArg Prod.snd he

/-- Split a successful small-step execution at the end of its first statement. -/
lemma Done.pop (k : ℕ) (p : Stmt) (l : PC) (s : Store) (h : Done k (p::l) s) :
    ∃ j < k, ∃ t, Run p s t ∧ Done j l t := by
  induction k using Nat.strong_induction_on generalizing p l s with
  | ind k ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      unfold Done at h
      rw [iterate_succ_apply] at h
      cases p with
      | skip => exact ⟨k,by omega,s,.skip s,h⟩
      | set i a => exact ⟨k,by omega,_,.set s _ _,h⟩
      | seq p q =>
        obtain ⟨j,hj,t,ht,hj'⟩ := ih k (by omega) p (q::l) s h
        obtain ⟨r,hr,u,hu,hr'⟩ := ih j (by omega) q l t hj'
        exact ⟨r,by omega,u,.seq ht hu,hr'⟩
      | loop i p =>
        rw [tick] at h
        by_cases hi : s i = 0
        · rw [ite_eq_left hi] at h
          exact ⟨k,by omega,_,.stop hi,h⟩
        rw [ite_eq_right hi] at h
        obtain ⟨j,hj,t,ht,hj'⟩ := ih k (by omega) p (.loop i p::l) s h
        obtain ⟨r,hr,u,hu,hr'⟩ := ih j (by omega) (.loop i p) l t hj'
        exact ⟨r,by omega,u,.more hi ht hu,hr'⟩

/-- The result is zero exactly on success. The increasing time bound
is counter 1, independently of the initial size of counter 0. -/
def test (e k : ℕ) : ℕ :=
  bif (evaln k (ofNat Code e) 0).isSome then 0 else 1

lemma prim_test : Primrec₂ test := by
  have h : Primrec fun x : ℕ × ℕ => evaln x.2 (ofNat Code x.1) 0 :=
    primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Code).comp .fst)).pair (.const 0))
  exact (Primrec.cond (Primrec.option_isSome.comp h) (.const 0) (.const 1)).to₂

lemma test_zero (e k : ℕ) :
    test e k = 0 ↔ ∃ y, y ∈ evaln k (ofNat Code e) 0 := by
  unfold test
  cases evaln k (ofNat Code e) 0 <;> simp

def Scans (p : Stmt) :=
  ∀ s, ∃ t, Run p s t ∧ Same 2 s t ∧ t 2 = test (s 0) (s 1)

theorem scanner : ∃ p, Scans p := by
  have hp : Primrec (fun v : List.Vector ℕ 2 => test (v.get 0) (v.get 1)) :=
    prim_test.comp (Primrec.vector_get.comp .id (.const 0)) (Primrec.vector_get.comp .id (.const 1))
  obtain ⟨p,hp'⟩ := builds hp Fin.val 2 (fun i => i.isLt)
  refine ⟨p,fun s => ?_⟩
  obtain ⟨t,ht,hs,he⟩ := hp' s
  exact ⟨t,ht,hs,by simpa [args] using he⟩

def round (p : Stmt) : Stmt := .seq p (.set 1 (.inc 1))

def search (p : Stmt) : Stmt := .loop 2 (round p)

def boot (p : Stmt) : Stmt := .seq (.set 2 (.inc 2)) (search p)

def start (e : ℕ) : Store := fun i => if i = 0 then e else 0

def Stops (p : Stmt) (e k : ℕ) := Done k [boot p] (start e)

def Halts (p : Stmt) (e : ℕ) := ∃ k, Stops p e k

namespace Scans

variable {p : Stmt} (hp : Scans p)

include hp

lemma round_exec (s : Store) :
    ∃ t, Run (round p) s t ∧ t 0 = s 0 ∧ t 1 = s 1+1 ∧ t 2 = test (s 0) (s 1) := by
  obtain ⟨t,h,he,hv⟩ := hp s
  refine ⟨_,.seq h (.set _ _ _),?_,?_,?_⟩
  all_goals simp [put,Source.read,hv,he 0 (by decide),he 1 (by decide)]

lemma finishes (s : Store) (k : ℕ) (h : test (s 0) (s 1+k) = 0) :
    ∃ t, Run (search p) s t := by
  induction k generalizing s with
  | zero =>
    by_cases he : s 2 = 0
    · exact ⟨s,.stop he⟩
    obtain ⟨t,ht,_,_,h2⟩ := hp.round_exec s
    exact ⟨t,.more he ht (.stop (h2.trans h))⟩
  | succ k ih =>
    by_cases he : s 2 = 0
    · exact ⟨s,.stop he⟩
    obtain ⟨t,ht,h0,h1,_⟩ := hp.round_exec s
    obtain ⟨u,hu⟩ := ih t (by rw [h0,h1,show s 1+1+k=s 1+(k+1) by omega];exact h)
    exact ⟨u,.more he ht hu⟩

lemma detects (s : Store) (k : ℕ) (hn : s 2 ≠ 0) (h : Done k [search p] s) :
    ∃ j < k, test (s 0) (s 1+j) = 0 := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      unfold Done search at h
      rw [iterate_succ_apply,tick,ite_eq_right hn] at h
      obtain ⟨j,hj,t,ht,hj'⟩ := Done.pop k (round p) [search p] s h
      obtain ⟨u,hu,h0,h1,h2⟩ := hp.round_exec s
      have := ht.unique hu
      subst t
      by_cases he : u 2 = 0
      · exact ⟨0,by omega,h2.symm.trans he⟩
      obtain ⟨i,hi,he'⟩ := ih j (by omega) u he hj'
      rw [h0,h1] at he'
      exact ⟨i+1,by omega,by rw [show s 1+(i+1)=s 1+1+i by omega]; exact he'⟩

lemma sound (e k : ℕ) (h : Stops p e k) : test e k = 0 := by
  unfold Stops boot at h
  cases k with
  | zero => contradiction
  | succ k =>
    unfold Done at h
    rw [iterate_succ_apply,tick] at h
    obtain ⟨j,hj,s,hs,ht⟩ := Done.pop k (.set 2 (.inc 2)) [search p] (start e) h
    cases hs
    obtain ⟨i,hi,he⟩ := hp.detects _ _ (by simp [Source.read,put,start]) ht
    simp [put,start,Source.read] at he
    obtain ⟨y,hy⟩ := (test_zero _ _).mp he
    exact (test_zero _ _).mpr ⟨y,evaln_mono (by omega) hy⟩

lemma complete (e k : ℕ) (h : test e k = 0) : Halts p e := by
  let s := put (start e) 2 1
  obtain ⟨t,ht⟩ := hp.finishes s k (by simpa [s,put,start] using h)
  have hb : Run (boot p) (start e) t := .seq (.set _ _ _) ht
  obtain ⟨j,hj⟩ := hb.exec []
  exact ⟨j,by rw [Stops,Done,hj]⟩

theorem halts_iff (e : ℕ) : Halts p e ↔ (eval (ofNat Code e) 0).Dom := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨y,hy⟩ := (test_zero _ _).mp (hp.sound e k hk)
    exact (evaln_sound hy).1
  · intro hh
    obtain ⟨k,hk⟩ := evaln_complete.mp (Part.get_mem hh)
    exact hp.complete e k ((test_zero _ _).mpr ⟨_,hk⟩)

/-- An always-negative test on this input is equivalent to nontermination. -/
lemma forever_iff (e : ℕ) : (∀ k, ¬Stops p e k) ↔ ¬(eval (ofNat Code e) 0).Dom := by
  rw [← hp.halts_iff]
  simp [Halts]

theorem undecidable : ¬ComputablePred (Halts p) := by
  intro he
  apply ComputablePred.halting_problem 0
  obtain ⟨f,hf,heq⟩ := ComputablePred.computable_iff.mp he
  refine ComputablePred.computable_iff.mpr ⟨_,hf.comp Computable.encode,?_⟩
  funext c
  apply propext
  have hh := hp.halts_iff (encode c)
  rw [ofNat_encode,heq] at hh
  exact hh.symm

/-- No computable function of the input bounds the successful running
times of this fixed register program. -/
theorem unbounded {F : ℕ → ℕ} (hF : Computable F) :
    ∃ e, Halts p e ∧ ¬ Stops p e (F e) := by
  by_contra! hle
  apply hp.undecidable
  have htest : Computable fun e => test e (F e) := prim_test.to_comp.comp .id hF
  have he : ComputablePred fun e => test e (F e) = 0 :=
    (Primrec.eq.decide.to_comp.comp htest (.const 0)).computablePred
  exact he.of_eq (fun e => ⟨hp.complete _ _,fun h => hp.sound _ _ (hle e h)⟩)

theorem late {F : ℕ → ℕ} (hF : Computable F) :
    ∃ e T, F e < T ∧ Stops p e T ∧ ∀ t < T, ¬Stops p e t := by
  classical
  obtain ⟨e,h,hn⟩ := hp.unbounded hF
  change ∃ k, Done k [boot p] (start e) at h
  refine ⟨e,Nat.find h,?_,Nat.find_spec h,fun t ht => Nat.find_min h ht⟩
  exact lt_of_not_ge (fun he => hn ((Nat.find_spec h).more he))

end Scans

theorem register_busy_beaver {F : ℕ → ℕ} (hF : Computable F) :
    ∃ p e T, Scans p ∧ F e < T ∧ Stops p e T ∧ ∀ t < T, ¬ Stops p e t := by
  obtain ⟨p,hp⟩ := scanner
  obtain ⟨e,T,h,ht,hs⟩ := hp.late hF
  exact ⟨p,e,T,hp,h,ht,hs⟩

end PU2.Register
