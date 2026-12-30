module

public import PU2.QutritRank3G10HeightOneTail
public import PU2.QutritRank4SeparateWords

@[expose] public section


/-!
# Binary subalgebra cutoff (50)

The two letters killing a detect every word longer than the
maximum path ending at a. Indeed a common zero of both last cuts
would end on that ray and have a forced backward path. Iterating
this observation strips a binary suffix of any required length.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open QSkew
variable {a : V} {s k : ℕ}

lemma path_of_fiber (hs : NoSucc h) {Φ : GS h (n+1)} (hn : Φ ≠ 0)
    (ha : a ≠ 0) (hf : Φ ∈ fiber h (n+1) a) : Starts h n a := by
  induction n generalizing a with
  | zero => exact starts_zero ha
  | succ n ih =>
    obtain ⟨b,hb,he,Ψ,hΨ,hf'⟩ := forced_step hn ha hf
      (fun h => (by decide : ¬ 2 ≤ 1) (le_trans h (hs _ ha)))
    exact starts_prepend ha he (ih hΨ hb hf')

def DetectEnd (h : TwoQuditOp 3) (x z : V) (m : ℕ) : Prop :=
  ∀ n, m ≤ n → ∀ Φ : GS h (n+1), rightCut h n x Φ = 0 → rightCut h n z Φ = 0 → Φ = 0

lemma binary_detect (hp : NoPred h) (ha : a ≠ 0)
    (hi : LinearIndependent ℂ ![x,z]) (hx : ev x a = 0) (hz : ev z a = 0)
    (hh : ¬ Starts (revOp h) m a) : DetectEnd h x z m := by
  intro n hl Φ h₁ h₂
  by_contra hn
  let Ψ := mirror h (n+1) Φ
  have hf : Ψ ∈ fiber (revOp h) (n+1) a := by
    apply mem_first.mpr
    intro t
    apply two_cuts_line ha hx hz hi
    · exact (mem_D_iff _ _ _ _).mp
        (show Ψ ∈ D (revOp h) (n+1) x by rw [D_succ,LinearMap.mem_ker,← mirror_tail,h₁,map_zero]) t
    exact (mem_D_iff _ _ _ _).mp
      (show Ψ ∈ D (revOp h) (n+1) z by rw [D_succ,LinearMap.mem_ker,← mirror_tail,h₂,map_zero]) t
  exact hh (starts_mono hl (path_of_fiber ((noSucc_rev _).mpr hp)
    ((mirror _ _).map_ne_zero_iff.mpr hn) ha hf))

namespace Binary
variable {A B : WAlg h}

def shift (ψ : Series h) (r : V) : Series h := fun n => rightCut h n r (ψ (n+1))

def Compatible (A : WAlg h) : Prop :=
  ∀ ψ : Series h, ∀ r, A.unop (shift ψ r) = shift (A.unop ψ) r

lemma compat_one (h : TwoQuditOp 3) : Compatible (1 : WAlg h) := fun _ _ => rfl

lemma Compatible.mul (ha : Compatible A) (hb : Compatible B) : Compatible (A * B) := by
  intro ψ r
  change B.unop (A.unop (shift ψ r)) = _
  rw [ha,hb]
  rfl

lemma compat_gen (h : TwoQuditOp 3) (x : V) : Compatible (gen h x) :=
  fun ψ r => funext fun n => cuts_commute (ψ (n+2)) x r

lemma compat_word (hw : Word (gen h x) (gen h y) (gen h z) n A) : Compatible A := by
  induction hw with
  | start => exact compat_one _
  | xstep _ ih => exact ih.mul (compat_gen _ _)
  | ystep _ ih => exact ih.mul (compat_gen _ _)
  | zstep _ ih => exact ih.mul (compat_gen _ _)

lemma single_right (Φ : GS h 1) (x : V) : cut h 0 x Φ = rightCut h 0 x Φ := by
  apply Subtype.ext
  funext t
  rw [cut_apply,rightCut_eval]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun c : ℂ => x i * c)
  apply congrArg Φ.val
  funext j
  fin_cases j
  rfl

lemma Compatible.end_eq (ha : Compatible A) (ψ : Series h) (r : V) :
    readAt (shift ψ r) 0 A = readAt ψ 0 (A * gen h r) := by
  rw [read_append,single_right]
  exact congrFun (ha ψ r) 0

def Bin (h : TwoQuditOp 3) (x z : V) := Word (gen h x) (gen h z) (gen h z)

lemma of_dead {E : Type*} [Ring E] {X Z W U : E}
    (hd : Dead X Z n W) (hw : Word X Z Z n U) : U * W = 0 := by
  induction hw generalizing W with
  | start => rw [one_mul]; exact hd
  | xstep _ ih => rw [mul_assoc]; rw [Dead] at hd; exact ih hd.1
  | ystep _ ih => rw [mul_assoc]; rw [Dead] at hd; exact ih hd.2
  | zstep _ ih => rw [mul_assoc]; rw [Dead] at hd; exact ih hd.2

end Binary


theorem erase_binary (D : DetectEnd h x z m) (e : Frame) (ψ : Series h)
    (he : ∀ A, FrameWord h e m A → ∀ B, Binary.Bin h x z s B → readAt ψ 0 (A*B) = 0) :
    ψ (m+s) = 0 := by
  induction s generalizing ψ with
  | zero =>
    have hh := words_zero (e := e) (n := m) (m := 0) ψ
      (fun A ha => by simpa only [mul_one] using he A ha 1 .start)
    rwa [zero_add] at hh
  | succ s ih =>
    apply D (m+s) (by omega)
    · change Binary.shift ψ x (m+s) = 0
      apply ih
      intro A ha B hb
      have hc := (Binary.compat_word (x := e.a) (y := e.b) (z := e.c) ha).mul
        (Binary.compat_word (x := x) (y := z) (z := z) hb)
      rw [hc.end_eq,mul_assoc]
      exact he _ ha _ (QSkew.Word.xstep hb)
    change Binary.shift ψ z (m+s) = 0
    apply ih
    intro A ha B hb
    have hc := (Binary.compat_word (x := e.a) (y := e.b) (z := e.c) ha).mul
      (Binary.compat_word (x := x) (y := z) (z := z) hb)
    rw [hc.end_eq,mul_assoc]
    exact he _ ha _ (QSkew.Word.zstep hb)

theorem binary_cut (D : DetectEnd h x z m) (e : Frame)
    (hd : Dead (gen h x) (gen h z) s 1) : ¬ IsFF1DOpenQ h (m+s) := by
  rintro ⟨φ,hn,hφ⟩
  let Φ : GS h (m+s) := ⟨φ,hφ⟩
  have hh : singleton h (m+s) Φ (m+s) = 0 := by
    apply erase_binary D e
    intro A _ B hb
    have hx : B = 0 := by simpa only [mul_one] using Binary.of_dead hd hb
    rw [hx,mul_zero,map_zero]
  rw [singleton_at] at hh
  exact hn (congrArg Subtype.val hh)

theorem binary_fourteen (E : Axes z) (hp : NoPred h) (hm : ¬ Starts (revOp h) m E.a)
    (hd : Dead (gen h E.x) (gen h z) s 1) (hl : m+s ≤ 14) : ¬ IsFF1DOpenQ h 14 :=
  fun hf => binary_cut (binary_detect hp E.na E.forms.ac E.xa E.za hm) E.forms hd
    (isFF1DOpenQ_mono hl hf)

end
end G10
end QR3
end PU2
