module

public import PU2.OneDUndecidableLower

@[expose] public section


/-!
# Exact survival and the undecidable pair system

The assembler supplies a single finite instruction image for a fixed
finite CPU. Only the initial radix and one input register vary. Every
level simulates its immediate successor by actual two-site constraints.
The system handed to the matrix construction is always level zero.
-/
namespace PU2.Sim
open Register
noncomputable section

/-- Last surviving length for a first halt at time t. -/
def last : ℕ → ℕ
  | 0 => 1
  | t+1 => 64 * last t + 254

lemma last_large (t : ℕ) : t+1 ≤ last t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [last];omega

lemma last_strict : StrictMono last := by
  apply strictMono_nat_of_lt_succ
  intro t
  change last t < 64 * last t + 254
  omega

lemma last_formula (t : ℕ) : last t = 64^t + 254*((64^t-1)/63) := by
  suffices ∃ k : ℕ, 64^t = 63*k+1 ∧ last t = 64^t+254*k by
    obtain ⟨k,h,e⟩ := this
    rw [e,h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 63)]
  induction t with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨k,h,e⟩ := ih
    exact ⟨64*k+1,by rw [pow_succ];omega,by rw [pow_succ,last];omega⟩

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R}

lemma Cut.unique {m n : ℕ} (a : Cut M E B (m+1)) (b : Cut M E B (n+1)) : m=n := by
  rcases lt_trichotomy m n with e|e|e
  · exact False.elim (a.2 (b.1.mono (by omega)))
  · exact e
  exact False.elim (b.2 (a.1.mono (by omega)))

structure Family (Q R : Type) [Fintype Q] [Fintype R] [DecidableEq Q] where
  cpu : CPU Q R
  rom : ROM Q R
  correct : Verifier cpu rom

variable [DecidableEq R]

def compile (M : CPU Q R) : Family Q R :=
  ⟨M,(fixed_checker M).choose,(fixed_checker M).choose_spec⟩

@[simp] lemma compile_cpu (M : CPU Q R) : (compile M).cpu=M := rfl

namespace Family
variable (A : Family Q R)

/-- A uniform finite allowance for all header codes and branch addresses. -/
def reserve : ℕ := limit Q R + A.rom.root + 2

def radix (e : ℕ) := A.reserve + e

def level (e t : ℕ) : Env Q R := ⟨A.radix e+t,A.cpu.run e t⟩

def start (e : ℕ) : Env Q R := ⟨A.radix e,A.cpu.init e⟩

@[simp] lemma level_zero (e : ℕ) : A.level e 0 = A.start e := by
  simp only [level,start,Nat.add_zero,CPU.run,Function.iterate_zero_apply]

lemma level_succ (e t : ℕ) : A.level e (t+1) = (A.level e t).up A.cpu := by
  simp only [level,Env.up,CPU.run_succ,Nat.add_assoc]

lemma valid (e t : ℕ) : Valid (A.level e t) A.rom := by
  apply A.correct.loaded.valid
  · simp only [level,radix,reserve];omega
  · simp only [level,radix,reserve];omega
  intro j
  have := A.cpu.run_bound e t j
  simp only [level,radix,reserve]
  omega

lemma valid_start (e : ℕ) : Valid (A.start e) A.rom := by rw [← level_zero];exact A.valid _ _

omit [DecidableEq R] in
lemma radix_pos (e : ℕ) : 0 < A.radix e := by unfold radix reserve;omega

def First (e T : ℕ) : Prop :=
  A.cpu.stopped e T ∧ ∀ s < T, ¬ A.cpu.stopped e s

def Whole (e : ℕ) : Prop := ∀ n, Live A.cpu (A.start e) A.rom n

def FiniteCut (e : ℕ) : Prop := ∃ n, Cut A.cpu (A.start e) A.rom (n+1)

lemma running {e t : ℕ} (h : ¬A.cpu.stopped e t) :
    A.cpu.halt (A.level e t).regs.q = false := Bool.eq_false_iff.mpr h

/-- The lower induction requires no future halt. -/
lemma survives (e t k : ℕ) (h : ∀ s < k, ¬ A.cpu.stopped e (t+s)) :
    Live A.cpu (A.level e t) A.rom (last k) := by
  induction k generalizing t with
  | zero => exact Live.one _ _ _
  | succ k ih =>
    have he := ih (t+1) (fun s hs => by
      rw [show t+1+s=t+(s+1) by omega]
      exact h _ (by omega))
    rw [level_succ] at he
    exact he.descend A.correct (A.valid _ _) (A.running (h 0 (by omega)))

lemma first_cut (e t k : ℕ) (h : A.cpu.stopped e (t+k))
    (hr : ∀ s < k, ¬ A.cpu.stopped e (t+s)) :
    Cut A.cpu (A.level e t) A.rom (last k+1) := by
  induction k generalizing t with
  | zero => exact halt_cut (E := A.level e t) (M := A.cpu) h _
  | succ k ih =>
    have he := ih (t+1) (by rw [show t+1+k=t+(k+1) by omega];exact h)
      (fun s hs => by rw [show t+1+s=t+(s+1) by omega];exact hr _ (by omega))
    rw [level_succ] at he
    exact he.step A.correct (A.valid _ _) (A.running (hr 0 (by omega)))

theorem exact_cut {e T : ℕ} (h : A.First e T) :
    Cut A.cpu (A.start e) A.rom (last T+1) := by
  rw [← level_zero]
  exact A.first_cut e 0 T (by simpa using h.1) (fun s hs => by simpa using h.2 s hs)

theorem forever_iff (e : ℕ) : A.Whole e ↔ ¬ ∃ t, A.cpu.stopped e t := by
  classical
  constructor
  · intro hw he
    have hf : A.First e (Nat.find he) :=
      ⟨Nat.find_spec he,fun t ht => Nat.find_min he ht⟩
    exact (A.exact_cut hf).2 (hw _)
  intro hn n
  have he := A.survives e 0 n (fun _ _ h => hn ⟨_,h⟩)
  rw [level_zero] at he
  exact he.mono (by have := last_large n;omega)

theorem finite_iff (e : ℕ) : A.FiniteCut e ↔ ∃ t, A.cpu.stopped e t := by
  classical
  constructor
  · rintro ⟨n,h⟩
    by_contra hn
    exact h.2 ((A.forever_iff e).mpr hn _)
  intro he
  exact ⟨_,A.exact_cut (T := Nat.find he)
    ⟨Nat.find_spec he,fun t ht => Nat.find_min he ht⟩⟩

theorem exact_iff (e T : ℕ) :
    Cut A.cpu (A.start e) A.rom (last T+1) ↔ A.First e T := by
  classical
  refine ⟨?_,A.exact_cut⟩
  intro h
  have he := (A.finite_iff e).mp ⟨_,h⟩
  have hf : A.First e (Nat.find he) :=
    ⟨Nat.find_spec he,fun t ht => Nat.find_min he ht⟩
  exact (last_strict.injective (h.unique (A.exact_cut hf))) ▸ hf

end Family

def machine (p : Stmt) := compile (cpu p)

lemma machine_first (p : Stmt) (e t : ℕ) : (machine p).First e t ↔
    Stops p e t ∧ ∀ i < t, ¬Stops p e i := by
  simp only [Family.First,machine,compile_cpu,cpu_stopped_iff]

lemma machine_whole (p : Stmt) (e : ℕ) : (machine p).Whole e ↔ ¬Halts p e := by
  simp only [Family.forever_iff,machine,compile_cpu,cpu_stopped_iff,Halts]

/-- One fixed instruction image suffices for all natural inputs to a
universal scanner. No bound on a successful run is supplied to the map. -/
theorem universal_system :
    ∃ p : Stmt, Scans p ∧ ¬ ComputablePred (machine p).Whole ∧
      ∀ e t, ((machine p).First e t ↔ Stops p e t ∧ ∀ i < t, ¬Stops p e i) ∧
      (Cut (cpu p) ((machine p).start e) (machine p).rom (last t+1) ↔ (machine p).First e t) := by
  obtain ⟨p,hp⟩ := scanner
  refine ⟨p,hp,?_,fun e t => ⟨machine_first p e t,(machine p).exact_iff e t⟩⟩
  intro hc
  apply hp.undecidable
  exact hc.not.of_eq (fun e => by simp [machine_whole])

end
end PU2.Sim
