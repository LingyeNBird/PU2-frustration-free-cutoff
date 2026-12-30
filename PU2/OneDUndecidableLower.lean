module

public import PU2.OneDUndecidableCollars

@[expose] public section


/-!
# Exact expansion of the last surviving length

The projected chain is padded at both ends by rigid collars. This gives
the converse of the parser bound and fixes the additive term exactly.
-/
namespace PU2.Sim
open Register
noncomputable section

def FitsWord (N : ℕ) (w : Word) := ∀ x ∈ w, Letter.Bounded N x

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language}
  {n : ℕ} {w : Word}

lemma Stable.fit (h : Stable M E B S) (hw : S w) (hl : 2 ≤ w.length) :
    FitsWord E.N w := by
  intro x hx
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
  cases b with
  | cons y r => exact (h.permit (l := a) hw).2.1
  | nil =>
    cases hrev : a.reverse with
    | nil =>
      have ha : a = [] := by simpa using congrArg List.reverse hrev
      simp [ha] at hl
    | cons y l =>
      have ha : a=l.reverse++[y] := by simpa using congrArg List.reverse hrev
      have he : S (l.reverse++y::x::[]) := by simpa [ha] using hw
      exact (h.permit he).2.2.1

lemma Live.bounded (h : Live M E B n) (hp : 0 < E.N) :
    ∃ S : Language, Stable M E B S ∧ ∃ w : Word, w.length=n ∧ S w ∧ FitsWord E.N w := by
  by_cases hl : 2 ≤ n
  · obtain ⟨S,hs,w,rfl,hw⟩ := h
    exact ⟨_,hs,w,rfl,hw,hs.fit hw hl⟩
  interval_cases n
  · exact ⟨fun w => w=[],by rintro _ rfl;exact LocalAt.nil,[],rfl,rfl,by simp [FitsWord]⟩
  let x := dummy .p 0
  refine ⟨fun w => w=[x],by rintro _ rfl;exact LocalAt.one _,[x],rfl,rfl,?_⟩
  intro y hy
  simp at hy
  subst y
  exact ⟨⟨hp,hp⟩,rest_fit hp⟩

lemma FitsWord.tile (h : FitsWord (E.N+1) w) (hp : 129 ≤ E.N) (B : ROM Q R) :
    ∃ v, Tiling E B v w := by
  induction w with
  | nil => exact ⟨_,.nil⟩
  | cons x l ih =>
    have hx := h x (by simp)
    obtain ⟨t,ht⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have he : Piece E B (canon (pack E.N x)) [x] :=
      .ready 0 (zeroBoard_fit (pack_lt hp x)) (pack_rep hx)
    exact ⟨_,.cons he ht⟩

theorem Live.descend (h : Live M (E.up M) B n) (V : Verifier M B) (hv : Valid E B)
    (hl : M.halt E.regs.q=false) : Live M E B (64*n+254) := by
  have hp : 0 < E.N := Nat.lt_of_lt_of_le (by decide : 0 < 129) hv.size
  obtain ⟨S,hs,w,rfl,hw,hf⟩ := h.bounded (Nat.zero_lt_succ _)
  obtain ⟨v,ht⟩ := FitsWord.tile (E := E) hf hv.size B
  obtain ⟨a,ha,la⟩ := left_collar hp hl B
  obtain ⟨b,hb,lb⟩ := right_collar hp hl B
  have hg := expand.stable V hv hl hs
  have hpad : Stable M E B (pad a b (expand E B S)) := by
    apply collar_stable hp hl ha hb hg
    · rintro y r ⟨l,t,_⟩
      exact t.front rfl
    rintro l x ⟨q,t,_⟩
    exact t.rear rfl
  exact ⟨_,hpad,a++(v++b),by simp [ht.length,la,lb];omega,v,⟨w,ht,hw⟩,rfl⟩

theorem Cut.step (h : Cut M (E.up M) B (n+1)) (V : Verifier M B) (hv : Valid E B)
    (hl : M.halt E.regs.q=false) : Cut M E B (64*n+254+1) :=
  ⟨h.1.descend V hv hl,upper_step V hv h.2⟩

/-- Survival at a complete expansion length is exactly survival one
level above. This holds for every n, even away from a finite cut. -/
theorem live_iff (V : Verifier M B) (hv : Valid E B) (hl : M.halt E.regs.q=false) :
    Live M E B (64*n+254) ↔ Live M (E.up M) B n := by
  refine ⟨?_,fun h => h.descend V hv hl⟩
  intro h
  cases n with
  | zero => exact (Live.one _ _ _).mono (by omega)
  | succ n => exact h.ascend V hv (by omega)

end
end PU2.Sim
