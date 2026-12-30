module

public import PU2.QutritRank3G9Words

@[expose] public section


/-!
# Transport of a right restriction along the predecessor path

Write L(v) for the letters killing v. A pair with first letter in
L(pred v) and second letter z, the equation of the successor plane at
a, belongs to L(a)L(v). Applying this elimination from the initial
vertex back to a works for both a full and a binary left alphabet.
The two choices give the cutoff transfer and right closure.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {k : ℕ}

lemma in_ray_of_tests (ha : a ≠ 0) (H : ∀ x, ev x a = 0 → ev x u = 0) : u ∈ ray a := by
  by_cases hu : u = 0
  · rw [hu]
    exact Submodule.zero_mem _
  by_cases he : ray u = ray a
  · rw [← he]
    exact ray_mem _
  obtain ⟨x,hx,hxa⟩ := sep_eval (li_of_ne_ray hu ha he)
  exact (hx (H x hxa)).elim

lemma direction_of_cuts (ha : a ≠ 0) {M : Pair}
    (he : ∀ x, ev x a = 0 → firstEval x M = 0) :
    ∃ v, M = tensorVecQ a v := by
  have hm (i : Fin 3) : colAt i M ∈ ray a :=
    in_ray_of_tests ha (fun x hx => congrFun (he x hx) i)
  choose v hv using fun i => Submodule.mem_span_singleton.mp (hm i)
  refine ⟨v,funext fun p => ?_⟩
  exact (congrFun (hv p.2) p.1).symm.trans (mul_comm _ _)

/-- The only component visible through the second z is a predecessor. -/
lemma Fan.detect (A : Fan h a) (hz : succ h a = LinearMap.ker (ev z))
    (hv : ev z v ≠ 0) {M : Pair} (hm : M ∈ opKerQ h)
    (hh : ∀ x y, ev x a = 0 → ev y v = 0 → val₂ M x y = 0) :
    lastEval z M ∈ pred h v := by
  let d := (ev z v)⁻¹ • lastEval z M
  have hd : lastEval z (tensorVecQ d v) = lastEval z M := by
    rw [lastEval_tensor]
    exact smul_inv_smul₀ hv _
  have he (x : V) (hx : ev x a = 0) : firstEval x (M - tensorVecQ d v) = 0 := by
    have hv' : v ≠ 0 := fun he => hv (by rw [he,map_zero])
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (in_ray_of_tests hv' (fun y => hh x y hx))
    have hf : ev x d = c := by
      dsimp only [d]
      rw [map_smul,ev_swap_pair,← hc,map_smul,smul_eq_mul,smul_eq_mul]
      rw [mul_comm c,← mul_assoc,inv_mul_cancel₀ hv,one_mul]
    rw [map_sub,firstEval_tensor,hf,hc,sub_self]
  obtain ⟨w,hw⟩ := direction_of_cuts A.nz he
  have hw' := congrArg (lastEval z) hw
  rw [map_sub,hd,sub_self,lastEval_tensor] at hw'
  have ha : tensorVecQ a w ∈ opKerQ h := by
    rw [← mem_succ,hz,LinearMap.mem_ker]
    exact (smul_eq_zero.mp hw'.symm).resolve_right A.nz
  have hk : d ∈ pred h v := by
    rw [mem_pred,← sub_sub_cancel M (tensorVecQ d v),hw]
    exact Submodule.sub_mem _ hm ha
  simpa only [d,smul_inv_smul₀ hv] using (pred h v).smul_mem (ev z v) hk

lemma Fan.pair_reduce (A : Fan h a) (hz : succ h a = LinearMap.ker (ev z))
    (hv : ev z v ≠ 0) (hu : ∀ w ∈ pred h v, ev u w = 0) :
    symb h u * symb h z ∈ letters h a * letters h v := by
  by_contra hn
  obtain ⟨φ,hn,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have he := A.detect hz hv (gen_pair h φ) (by
    intro x y hx hy
    rw [factors_eval]
    exact LinearMap.mem_ker.mp (hk (Submodule.mul_mem_mul (mem_letters h hx) (mem_letters h hy))))
  apply hn
  rw [← factors_eval,val₂,← ev_swap_pair]
  exact hu _ he

variable {U : Submodule ℂ (Word h)}

def Closes (U : Submodule ℂ (Word h)) (v : V) (n : ℕ) :=
  U ^ n * LinearMap.range (symb h) ≤ U ^ n * letters h v

lemma Closes.later (C : Closes U v n) (hn : n ≤ m) : Closes U v m := by
  induction m, hn using Nat.le_induction with
  | base => exact C
  | succ m _ ih =>
    unfold Closes
    rw [pow_succ',mul_assoc,mul_assoc,Submodule.mul_le]
    exact fun _ hx _ hy => Submodule.mul_mem_mul hx (ih hy)

def orth (T : Submodule ℂ V) : Submodule ℂ V where
  carrier := {x | ∀ y ∈ T, ev x y = 0}
  zero_mem' w _ := by rw [ev_comm,map_zero]
  add_mem' {x y} hx hy w hw := by rw [ev_comm,map_add,ev_comm w,ev_comm w,hx _ hw,hy _ hw,add_zero]
  smul_mem' c x hx w hw := by rw [ev_comm,map_smul,ev_comm w,hx _ hw,smul_zero]

lemma Fan.close_step (A : Fan h a) (hz : succ h a = LinearMap.ker (ev z))
    (hv : ev z v ≠ 0) (hU : letters h a ≤ U)
    (hV : U ^ (n+1) ≤ U ^ n * ((orth (pred h v)).map (symb h))) :
    Closes U v (n+1) := by
  have step (B : Word h) (hb : B ∈ U ^ (n+1)) : B * symb h z ∈ U ^ (n+1) * letters h v := by
    rw [pow_succ,mul_assoc]
    refine Submodule.mul_induction_on (C := fun B => B * symb h z ∈ U ^ n * (U * letters h v))
      (hV hb) ?_ ?_
    · rintro P hp _ ⟨u,hu,rfl⟩
      rw [mul_assoc]
      apply Submodule.mul_mem_mul hp
      have hh : letters h a * letters h v ≤ U * letters h v :=
        Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (hU hx) hy
      exact hh (A.pair_reduce hz hv hu)
    intro P Q hp hq
    rw [add_mul]
    exact Submodule.add_mem _ hp hq
  unfold Closes
  rw [Submodule.mul_le]
  rintro B hb _ ⟨u,rfl⟩
  let c := ev u v / ev z v
  have hl : ev (u - c • z) v = 0 := by
    dsimp only [c]
    rw [ev_comm,map_sub,map_smul,ev_comm v,ev_comm v,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self]
  have hm := Submodule.mul_mem_mul hb (mem_letters h hl)
  rw [map_sub,map_smul,mul_sub,mul_smul_comm] at hm
  have hh := Submodule.add_mem _ hm (Submodule.smul_mem _ c (step B hb))
  rwa [sub_add_cancel] at hh

lemma orth_bot : orth ⊥ = ⊤ := by
  apply top_unique
  intro x _ v hv
  rw [Submodule.mem_bot] at hv
  rw [hv,map_zero]

lemma orth_ray (v : V) : orth (ray v) = LinearMap.ker (ev v) := by
  ext x
  rw [LinearMap.mem_ker,ev_comm]
  constructor
  · exact fun hx => hx v (ray_mem _)
  intro hx w hw
  exact LinearMap.mem_ker.mp ((ray_le_iff _ (LinearMap.ker (ev x))).mpr
    (LinearMap.mem_ker.mpr hx) hw)

/-- Propagate a rightmost restriction down a maximal path. -/
theorem Fan.closes (A : Fan h a) (hs : Stops (revOp h) k a)
    (hU : letters h a ≤ U) (hu : U ≤ LinearMap.range (symb h)) :
    Closes U a (k+1) := by
  obtain ⟨⟨p,ha⟩,ht⟩ := hs
  obtain ⟨z,_,hz⟩ := A.eqn
  have hn (i : Fin (k+1)) : ev z (p.v i) ≠ 0 := by
    intro he
    exact A.no_back p ha i (by rwa [← mem_succ,hz,LinearMap.mem_ker])
  have aux (i : Fin (k+1)) : Closes U (p.v i) (k-i.val+1) := by
    induction i using Fin.reverseInduction with
    | last =>
      apply A.close_step hz (hn _) hU
      rw [(pred_terminal_iff _ _).mp (A.stop p ha ht),orth_bot,← LinearMap.range_eq_map,
        pow_succ,Submodule.mul_le]
      exact fun _ hx _ hy => Submodule.mul_mem_mul hx (hu hy)
    | cast i ih =>
      apply A.close_step hz (hn _) hU
      have hi : i.castSucc.val + 1 < k+1 := by simp
      rw [A.chain p ha i.castSucc hi,orth_ray]
      change U ^ (k-i.val+1) ≤ U ^ (k-i.val) * letters h (p.v i.succ)
      rw [show k-i.val = k-i.succ.val+1 by simp; omega]
      apply le_trans _ ih
      rw [pow_succ,Submodule.mul_le]
      exact fun _ hx _ hy => Submodule.mul_mem_mul hx (hu hy)
  simpa only [Fin.val_zero,Nat.sub_zero,ha] using aux 0

lemma letters_le (h : TwoQuditOp 3) (a : V) : letters h a ≤ LinearMap.range (symb h) :=
  fun _ hx => by obtain ⟨x,_,rfl⟩ := from_letters hx; exact LinearMap.mem_range_self _ _

/-- Equation (101). -/
theorem Fan.right_closed (A : Fan h a) (hs : Stops (revOp h) k a) (hn : k+1 ≤ n) :
    S h a n * LinearMap.range (symb h) = S h a (n+1) := by
  rw [S_next]
  exact le_antisymm ((A.closes hs le_rfl (letters_le _ _)).later hn)
    (Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx (letters_le _ _ hy))

theorem Fan.binary_suffix (A : Fan h a) (hs : Stops (revOp h) k a) (n : ℕ) :
    full h (k+1+n) ≤ full h (k+1) * S h a n := by
  induction n with
  | zero => simp only [Nat.add_zero,S,pow_zero,mul_one,le_refl]
  | succ n ih =>
    rw [← Nat.add_assoc,full_next,S_next,← mul_assoc]
    apply le_trans ((A.closes hs (letters_le _ _) le_rfl).later (Nat.le_add_right _ n))
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (ih hx) hy

/-- A zero binary degree forces death within one more than the height. -/
theorem Fan.binary_cutoff (A : Fan h a) (hs : Stops (revOp h) k a)
    (he : S h a n = ⊥) (hm : n+k+1 ≤ m) : ¬ IsFF1DOpenQ h m := by
  have hh := A.binary_suffix hs n
  rw [he] at hh
  have hz : full h (k+1+n) = ⊥ := by
    apply eq_bot_iff.mpr
    intro Y hy
    exact Submodule.mul_induction_on (C := fun B => B ∈ (⊥ : Submodule ℂ (Word h))) (hh hy)
      (fun _ _ _ hb => by rw [Submodule.mem_bot] at hb; rw [hb,mul_zero]; exact Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _)
  exact fun hf => full_dead h _ hz (isFF1DOpenQ_mono (by omega) hf)

lemma S_eq_bot {n : ℕ} (hh : size h a n = 0) : S h a n = ⊥ := by
  by_contra ht
  exact (by decide : ¬ 1 ≤ 0) ((Submodule.one_le_finrank_iff.mpr ht).trans_eq hh)

end
end PU2.QR3.G9
