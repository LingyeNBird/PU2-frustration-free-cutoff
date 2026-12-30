module

public import PU2.QutritRank3G9TerminalCount

@[expose] public section


/-!
# Trimming a word with split ends

A word which splits at its right end and can still take a fixed
extra letter gives a path if all branching targets are terminal.
This applies to the prefix of the long word after deleting a single
right letter. Thus the last slices of this prefix must span at least
two dimensions. We also retain the common middle and the constraints
on both of its ends.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

open QEnd

abbrev Config (n : ℕ) := Fin n → Fin 3
abbrev State (n : ℕ) := QState 3 (Fin n)

lemma pick_entry (ha : a ≠ 0) : ∃ i, a i ≠ 0 := by
  by_contra! he
  exact ha (funext he)

lemma left_factor {ψ : State (n+1)} (hp : ψ ∈ GroundSpace1DOpenQ h (n+1)) (hn : ψ ≠ 0)
    (hd : Module.finrank ℂ (QEnd.F ψ) ≤ 1) :
    ∃ Φ ∈ GroundSpace1DOpenQ h n, Φ ≠ 0 ∧ ∃ a : V, a ≠ 0 ∧
    ∀ (i : Fin 3) (s : Config n), ψ (Fin.cons i s) = a i * Φ s := by
  obtain ⟨s,hs⟩ := exists_nonzero_config hn
  let Φ := front ψ (s 0)
  have hΦ : Φ ≠ 0 := by
    intro he
    have ht := congrFun he (Fin.tail s)
    change ψ (Fin.cons (s 0) (Fin.tail s)) = 0 at ht
    exact hs (by rwa [Fin.cons_self_tail] at ht)
  have hl := line_rank hd hΦ (Submodule.subset_span ⟨s 0,rfl⟩)
  have hm (i : Fin 3) : front ψ i ∈ Submodule.span ℂ {Φ} := by
    rw [← hl]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose a ha using fun i => Submodule.mem_span_singleton.mp (hm i)
  refine ⟨_,cons_mem_groundSpace1DOpenQ hp (s 0),hΦ,a,?_,fun i t => (congrFun (ha i) t).symm⟩
  intro he
  have hh := ha (s 0)
  rw [he,Pi.zero_apply,zero_smul] at hh
  exact hΦ hh.symm

def finalSite (ψ : State (n+1)) (s : Config n) : V := fun i => ψ (Fin.snoc s i)

lemma finalSite_mem {ψ : State (n+2)} {Φ : State (n+1)}
    (hp : ψ ∈ GroundSpace1DOpenQ h (n+2))
    (hf : ∀ (s : Config (n+1)) (i : Fin 3), ψ (Fin.snoc s i) = Φ s * b i)
    (s : Config n) : finalSite Φ s ∈ pred h b := by
  have he : lastPair ψ s = tensorVecQ (finalSite Φ s) b :=
    funext fun p => hf (Fin.snoc s p.1) p.2
  rw [mem_pred,← he]
  exact lastPair_mem hp s

lemma site_last (ψ : State (n+1)) (s : Config (n+1)) :
    site ψ (Fin.last n) s = finalSite ψ (Fin.init s) := by
  funext i
  apply congrArg ψ
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro k
    rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne,Fin.snoc_castSucc]
    rfl

/-- A final split with an extension propagates to every earlier site. -/
theorem path_of_extendible (K : Initial (revOp h)) {ψ : State (n+1)}
    (hp : ψ ∈ GroundSpace1DOpenQ h (n+1)) (hn : ψ ≠ 0)
    (hd : Module.finrank ℂ (B ψ) ≤ 1) (hb : b ≠ 0)
    (he : ∀ s, finalSite ψ s ∈ pred h b) : Nonempty (QBranch.Path h (n+1)) := by
  obtain ⟨s,hs⟩ := exists_nonzero_config hn
  have hd' (i : Fin (n+1)) : Directed ψ s i ∧ HasSucc h (site ψ i s) := by
    induction i using Fin.reverseInduction with
    | last =>
      refine ⟨directed_last hp hs hd,b,hb,?_⟩
      rw [site_last]
      exact he _
    | cast i ih =>
      have hlt : i.castSucc.val+1 < n+1 := by simp
      have hh (t : Config (n+1)) :
          tensorVecQ (site ψ i.castSucc t) (site ψ i.succ s) ∈ opKerQ h :=
        edge_from_directed hp hs i.castSucc hlt ih.1 t
      refine ⟨?_,_,site_ne hs i.succ,hh s⟩
      intro t
      have hm : site ψ i.castSucc t ∈ pred h (site ψ i.succ s) := hh t
      rw [K.incoming (site_ne hs _) ih.2 (site_ne hs _) (hh s)] at hm
      exact Submodule.mem_span_singleton.mp hm
  exact ⟨⟨fun i => site ψ i s,site_ne hs,fun i hi =>
    edge_from_directed hp hs i hi (hd' _).1 s⟩⟩

/-- The prefix and suffix keep one outer site each. -/
structure Trim (h : TwoQuditOp 3) (n : ℕ) where
  a : V
  b : V
  ha : a ≠ 0
  hb : b ≠ 0
  left : State (n+3)
  right : State (n+3)
  mid : State (n+2)
  gl : left ∈ GroundSpace1DOpenQ h (n+3)
  gr : right ∈ GroundSpace1DOpenQ h (n+3)
  gm : mid ∈ GroundSpace1DOpenQ h (n+2)
  nl : left ≠ 0
  nm : mid ≠ 0
  first : ∀ (i : Fin 3) (s : Config (n+2)), left (Fin.cons i s) = a i * mid s
  last : ∀ (s : Config (n+2)) (i : Fin 3), right (Fin.snoc s i) = mid s * b i
  follows : ∀ s, finalSite left s ∈ pred h b

lemma trim_of_small_tail (F : FinCase h) (hn : 2 ≤ n) (hf : IsFF1DOpenQ h (n+4))
    (h₂ : hilb h (n+3) ≤ 2) (h₃ : hilb h (n+2) ≤ 3) : Nonempty (Trim h n) := by
  obtain ⟨ψ,hne,hψ⟩ := hf
  obtain ⟨l,r⟩ := split_ends (by omega) hψ hne (h₃.trans (by decide)) h₂ F.finite
  obtain ⟨R,hr,_,a,ha,hl⟩ := left_factor hψ hne l
  obtain ⟨L,hh,hnl,b,hb,hf⟩ := final_factor hψ hne r
  obtain ⟨i,hi⟩ := pick_entry ha
  let M := (a i)⁻¹ • front L i
  have hm : M ∈ GroundSpace1DOpenQ h (n+2) :=
    Submodule.smul_mem _ _ (cons_mem_groundSpace1DOpenQ hh i)
  have last (s : Config (n+2)) (j : Fin 3) : R (Fin.snoc s j) = M s * b j := by
    have ht := hf (Fin.cons i s) j
    rw [snoc_cons,hl] at ht
    change _ = (a i)⁻¹ * L (Fin.cons i s) * b j
    rw [mul_assoc,← ht,inv_mul_cancel_left₀ hi]
  have first (k : Fin 3) (s : Config (n+2)) : L (Fin.cons k s) = a k * M s := by
    obtain ⟨j,hj⟩ := pick_entry hb
    apply mul_right_cancel₀ hj
    rw [← hf,snoc_cons,hl,last,mul_assoc]
  have nm : M ≠ 0 := by
    intro he
    apply hnl
    funext s
    have hs := first (s 0) (Fin.tail s)
    rwa [Fin.cons_self_tail,he,Pi.zero_apply,mul_zero] at hs
  exact ⟨⟨a,b,ha,hb,L,R,M,hh,hr,hm,hnl,nm,first,last,finalSite_mem hψ hf⟩⟩

namespace Trim
variable (T : Trim h n)

lemma two (K : Initial (revOp h)) (hp : NoPath h (n+3)) :
    2 ≤ Module.finrank ℂ (B T.left) := by
  by_contra! hh
  obtain ⟨p⟩ := path_of_extendible K T.gl T.nl (Nat.le_of_lt_succ hh) T.hb T.follows
  exact hp p

lemma first_ok (s : Config (n+1)) : letter T.mid s ∈ succ h T.a := by
  have he : firstPair T.left s = tensorVecQ T.a (letter T.mid s) :=
    funext fun p => T.first p.1 (Fin.cons p.2 s)
  rw [mem_succ,← he]
  exact firstPair_mem T.gl s

lemma last_ok (s : Config (n+1)) : finalSite T.mid s ∈ pred h T.b :=
  finalSite_mem T.gr T.last s

lemma left_ray (i : Fin 3) (s : Config (n+1)) : letter (back T.left i) s ∈ ray T.a := by
  rw [first_back]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨T.mid (Fin.snoc s i),?_⟩
  funext k
  exact (mul_comm _ _).trans (T.first k _).symm

end Trim

end
end PU2.QR3.G9
