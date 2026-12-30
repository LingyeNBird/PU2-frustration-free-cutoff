module

public import PU2.QutritRank3G9BinaryCut

@[expose] public section


/-!
# A normal form along a maximal path

Take z to be an equation of the successor plane. It is nonzero on
each predecessor. A letter times z to the i-th power reduces to a
binary word plus a scalar multiple of the next power. The scalar can
be taken zero past the height. This also proves separation of the
ground tensors starting in the successor plane by binary words.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {k : ℕ}

/-- The data needed from one fixed maximal incoming path. -/
structure Chain (h : TwoQuditOp 3) (a z : V) (k : ℕ) where
  fan : Fan h a
  plane : succ h a = LinearMap.ker (ev z)
  path : QBranch.Path (revOp h) (k+1)
  start : path.v 0 = a
  stop : ¬ Starts (revOp h) (k+1) a

lemma Fan.chain_data (A : Fan h a) (hs : Stops (revOp h) k a) :
    ∃ z, Nonempty (Chain h a z k) := by
  obtain ⟨z,_,hz⟩ := A.eqn
  obtain ⟨⟨p,hp⟩,ht⟩ := hs
  exact ⟨z,⟨A,hz,p,hp,ht⟩⟩

lemma full_mul {A B : Word h} (ha : A ∈ full h n) (hb : B ∈ full h m) :
    A * B ∈ full h (n+m) := by
  rw [full,pow_add]
  exact Submodule.mul_mem_mul ha hb

lemma full_pow (h : TwoQuditOp 3) (x : V) (n : ℕ) : symb h x ^ n ∈ full h n := by
  induction n with
  | zero => rw [pow_zero]; exact S_le h 0 0 (S_unit _ _)
  | succ n ih =>
    rw [pow_succ,full_next]
    exact Submodule.mul_mem_mul ih (LinearMap.mem_range_self _ _)

lemma S_mul {A B : Word h} (ha : A ∈ S h a n) (hb : B ∈ S h a m) :
    A * B ∈ S h a (n+m) := by
  rw [S_add]
  exact Submodule.mul_mem_mul ha hb

namespace Chain

variable (C : Chain h a z k)

include C in
lemma stops : Stops (revOp h) k a := ⟨⟨C.path,C.start⟩,C.stop⟩

lemma outside (i : Fin (k+1)) : ev z (C.path.v i) ≠ 0 := by
  intro he
  exact C.fan.no_back C.path C.start i (by rwa [← mem_succ,C.plane,LinearMap.mem_ker])

lemma transport (i : Fin (k+1))
    (ih : ∀ y, ev y (C.path.v i) = 0 →
      symb h y * symb h z ^ i.val ∈ S h a (i.val+1))
    (hx : ∀ w ∈ pred h (C.path.v i), ev x w = 0) :
    symb h x * symb h z ^ (i.val+1) ∈ S h a (i.val+2) := by
  rw [pow_succ',← mul_assoc]
  refine Submodule.mul_induction_on (C := fun B =>
    B * symb h z ^ i.val ∈ S h a (i.val+2))
    (C.fan.pair_reduce C.plane (C.outside i) hx) ?_ ?_
  · intro X hX Y hY
    obtain ⟨u,hu,rfl⟩ := from_letters hX
    obtain ⟨v,hv,rfl⟩ := from_letters hY
    rw [mul_assoc]
    exact S_left hu (ih _ hv)
  intro X Y hX hY
  rw [add_mul]
  exact Submodule.add_mem _ hX hY

lemma eliminate (i : Fin (k+1)) (x : V) (hx : ev x (C.path.v i) = 0) :
    symb h x * symb h z ^ i.val ∈ S h a (i.val+1) := by
  induction i using Fin.induction generalizing x with
  | zero =>
    rw [C.start] at hx
    rw [Fin.val_zero,pow_zero,mul_one,S_one]
    exact mem_letters _ hx
  | succ i ih =>
    refine C.transport i.castSucc ih ?_
    rw [C.fan.chain C.path C.start i.castSucc (by simp)]
    intro w hw
    exact LinearMap.mem_ker.mp ((ray_le_iff _ (LinearMap.ker (ev x))).mpr
      (LinearMap.mem_ker.mpr hx) hw)

include C in
lemma past (hn : k < n) (x : V) : symb h x * symb h z ^ n ∈ S h a (n+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine C.transport (Fin.last k) (C.eliminate _) ?_
    rw [(pred_terminal_iff _ _).mp (C.fan.stop C.path C.start C.stop)]
    intro w hw
    rw [Submodule.mem_bot] at hw
    rw [hw,map_zero]
  | succ n hn ih =>
    rw [pow_succ,← mul_assoc,← C.fan.right_closed C.stops (by omega : k+1 ≤ n+1)]
    exact Submodule.mul_mem_mul ih (LinearMap.mem_range_self _ _)

include C in
lemma reduce (n : ℕ) (x : V) :
    ∃ c : ℂ, symb h x * symb h z ^ n - c • symb h z ^ (n+1) ∈ S h a (n+1) := by
  by_cases hn : k < n
  · exact ⟨0,by rw [zero_smul,sub_zero]; exact C.past hn x⟩
  let i : Fin (k+1) := ⟨n,by omega⟩
  let c := ev x (C.path.v i) / ev z (C.path.v i)
  have he : ev (x - c • z) (C.path.v i) = 0 := by
    rw [ev_comm,map_sub,map_smul,ev_comm _ x,ev_comm _ z,smul_eq_mul,
      div_mul_cancel₀ _ (C.outside i),sub_self]
  refine ⟨c,?_⟩
  rw [pow_succ',← smul_mul_assoc,← sub_mul,← map_smul,← map_sub]
  exact C.eliminate i _ he

include C in
theorem normal (U : Submodule ℂ (Word h))
    (H : ∀ i j, i+j = n → ∀ B ∈ S h a j, symb h z ^ i * B ∈ U) : full h n ≤ U := by
  induction n generalizing U with
  | zero =>
    intro B hb
    have hs : B ∈ S h a 0 := by simpa only [S,full,pow_zero] using hb
    simpa only [pow_zero,one_mul] using H 0 0 rfl B hs
  | succ n ih =>
    rw [full_head,Submodule.mul_le]
    rintro _ ⟨x,rfl⟩ B hB
    change B ∈ U.comap (LinearMap.mulLeft ℂ (symb h x))
    refine ih (U.comap (LinearMap.mulLeft ℂ (symb h x))) ?_ hB
    intro i j he Y hy
    obtain ⟨c,hc⟩ := C.reduce i x
    have h₁ := H 0 (i+1+j) (by omega) _ (S_mul hc hy)
    rw [pow_zero,one_mul,sub_mul,smul_mul_assoc] at h₁
    have h₂ := U.smul_mem c (H (i+1) j (by omega) Y hy)
    have hh := U.add_mem h₁ h₂
    rw [sub_add_cancel,mul_assoc] at hh
    exact hh

end Chain

def hidden (h : TwoQuditOp 3) (a : V) (n : ℕ) : Submodule ℂ (GS h n) where
  carrier := {Φ | ∀ B ∈ S h a n, observe h n B Φ = 0}
  zero_mem' _ _ := map_zero _
  add_mem' h₁ h₂ B hb := by rw [map_add,h₁ B hb,h₂ B hb,add_zero]
  smul_mem' c Φ hΦ B hb := by rw [map_smul,hΦ B hb,smul_zero]

lemma observed_zero {Φ : GS h n} (hh : ∀ B ∈ full h n, observe h n B Φ = 0) : Φ = 0 := by
  induction n with
  | zero =>
    have h₁ := hh 1 (S_le h 0 0 (S_unit _ _))
    change (singleton h 0 Φ 0).val ![] = 0 at h₁
    rw [singleton_at] at h₁
    exact Subtype.ext (funext fun s => by rw [Subsingleton.elim s ![]]; exact h₁)
  | succ n ih =>
    apply read_gen_zero
    intro x
    apply ih
    intro A ha
    rw [← observe_left ha]
    apply hh
    rw [full_head]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ha

def pairing (Φ : GS h n) : Word h →ₗ[ℂ] ℂ where
  toFun B := observe h n B Φ
  map_add' B D := by rw [map_add,LinearMap.add_apply]
  map_smul' c B := by rw [map_smul,LinearMap.smul_apply]; rfl

lemma hidden_zero (h : TwoQuditOp 3) (a : V) : hidden h a 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro Φ hΦ
  apply observed_zero
  intro B hb
  exact hΦ B (by simpa only [S,full,pow_zero] using hb)

/-- Binary coefficients detect the restriction to the successor plane. -/
theorem Chain.separate (C : Chain h a z k) (n : ℕ) : hidden h a n ⊓ D h n z = ⊥ := by
  cases n with
  | zero => rw [hidden_zero,bot_inf_eq]
  | succ n =>
    apply eq_bot_iff.mpr
    rintro Φ ⟨hΦ,hz⟩
    apply observed_zero
    suffices full h (n+1) ≤ LinearMap.ker (pairing Φ) from
      fun B hb => show pairing Φ B = 0 from LinearMap.mem_ker.mp (this hb)
    apply C.normal
    intro i j he B hb
    rw [LinearMap.mem_ker]
    change observe h (n+1) (symb h z ^ i * B) Φ = 0
    cases i with
    | zero =>
      rw [pow_zero,one_mul]
      exact hΦ B ((show j = n+1 by omega) ▸ hb)
    | succ i =>
      rw [pow_succ',mul_assoc]
      have hh : symb h z ^ i * B ∈ full h n := by
        rw [← show i+j = n by omega]
        exact full_mul (full_pow _ _ _) (S_le _ _ _ hb)
      rw [observe_left hh,LinearMap.mem_ker.mp hz,map_zero]

end
end PU2.QR3.G9
