module

public import PU2.OneDUndecidableEnumeration
public import PU2.SignedMatchingLiftFunctors

@[expose] public section


/-!
# Finite complex amplitudes and the support semantics

All equalities are positive (phase +1). A closed support gives a zero-one
amplitude. Conversely a nonvanishing complex coefficient propagates through
every equation and cannot encounter a forbidden coordinate.
-/
namespace PU2.Sim
open Register MatchLift
noncomputable section
open scoped Classical

abbrev Index := ℕ × ℕ
abbrev IndexD (d : ℕ) := Fin d × Fin d

variable {d n : ℕ} {L : ℕ → Letter}

def number (p : IndexD d) : Index := (p.1.val,p.2.val)

lemma number_injective : Function.Injective (number (d := d)) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def spellOut (L : ℕ → Letter) (w : List (Fin d)) : Word := w.map (fun i => L i.val)

@[simp] lemma spellOut_length (L : ℕ → Letter) (w : List (Fin d)) :
    (spellOut L w).length=w.length := List.length_map _

@[simp] lemma spellOut_cons (L : ℕ → Letter) (i : Fin d) (w : List (Fin d)) :
    spellOut L (i::w) = L i.val::spellOut L w := rfl

@[simp] lemma spellOut_append (L : ℕ → Letter) (a b : List (Fin d)) :
    spellOut L (a++b) = spellOut L a ++ spellOut L b := List.map_append

lemma Covers.word {N : ℕ} (h : Covers N d L) {w : Word} (hw : FitsWord N w) :
    ∃ a : List (Fin d), spellOut L a=w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons x w ih =>
    obtain ⟨i,hi⟩ := h x (hw x (by simp))
    obtain ⟨a,rfl⟩ := ih (fun y hy => hw _ (List.mem_cons_of_mem _ hy))
    exact ⟨i::a,by simp [hi]⟩

lemma spellOut_split {w : List (Fin d)} {l r : Word} {x y : Letter}
    (h : spellOut L w=l++x::y::r) :
    ∃ (a b : List (Fin d)) (i j : Fin d), w=a++i::j::b ∧
      spellOut L a=l ∧ L i.val=x ∧ L j.val=y ∧ spellOut L b=r := by
  induction l generalizing w with
  | nil =>
    match w with
    | [] | [_] => simp [spellOut] at h
    | i::j::w =>
      simp only [spellOut_cons,List.nil_append,List.cons.injEq] at h
      exact ⟨[],w,i,j,rfl,rfl,h⟩
  | cons z l ih =>
    cases w with
    | nil => simp [spellOut] at h
    | cons k w =>
      rw [spellOut_cons,List.cons_append,List.cons.injEq] at h
      obtain ⟨a,b,i,j,rfl,ha,hi,hj,hb⟩ := ih h.2
      exact ⟨k::a,b,i,j,rfl,by rw [spellOut_cons,ha,h.1],hi,hj,hb⟩

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R}

def forbidden (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (L : ℕ → Letter) (p : Index) :=
  ¬Permit M E B (L p.1) (L p.2)

def generator (E : Env Q R) (B : ROM Q R) (L : ℕ → Letter) (p q : Index) :=
  Edge E B (L p.1) (L p.2) (L q.1) (L q.2)

def finiteLaw (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (L : ℕ → Letter) (d : ℕ) :
    Law (Fin d) where
  ok v :=
    (∀ p, forbidden M E B L (number p) → v p=0) ∧
    (∀ p q, generator E B L (number p) (number q) → v p=v q)
  zero := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

def imageSupport (L : ℕ → Letter) (f : Amp (Fin d)) : Language :=
  fun w => ∃ a, spellOut L a=w ∧ f a≠0

lemma image_stable (h : Covers E.N d L) {f : Amp (Fin d)}
    (hf : (finiteLaw M E B L d).State f) : Stable M E B (imageSupport L f) := by
  rintro _ ⟨w,rfl,hw⟩ l x y r e
  obtain ⟨a,b,i,j,rfl,rfl,rfl,rfl,rfl⟩ := spellOut_split e
  obtain ⟨hz,he⟩ := hf a b
  refine ⟨by by_contra hn; exact hw (hz (i,j) hn),?_⟩
  intro u z hs
  obtain ⟨i',rfl⟩ := h _ hs.bound.1
  obtain ⟨j',rfl⟩ := h _ hs.bound.2
  refine ⟨a++i'::j'::b,by simp,?_⟩
  have eq : f (a++i::j::b)=f (a++i'::j'::b) := by
    rcases hs with e|e
    · exact he (i,j) (i',j') e
    exact (he (i',j') (i,j) e).symm
  exact eq ▸ hw

def indicator (L : ℕ → Letter) (S : Language) : Amp (Fin d) :=
  fun w => if S (spellOut L w) then 1 else 0

lemma indicator_state (L : ℕ → Letter) (d : ℕ) {S : Language} (h : Stable M E B S) :
    (finiteLaw M E B L d).State (indicator L S) := by
  intro a b
  constructor
  · rintro ⟨i,j⟩ hban
    have hn : ¬S (spellOut L a ++ L i.val::L j.val::spellOut L b) :=
      fun hw => hban (h.permit hw)
    simp [indicator,hn]
  rintro ⟨i,j⟩ ⟨k,t⟩ he
  have hh : Edge E B (L i.val) (L j.val) (L k.val) (L t.val) := he
  simp only [indicator,spellOut_append,spellOut_cons,h.edge hh]

theorem finite_iff (h : Covers E.N d L) (hp : 0 < E.N) (n : ℕ) :
    (finiteLaw M E B L d).Live n ↔ Live M E B n := by
  constructor
  · rintro ⟨f,hf,w,rfl,hw⟩
    exact ⟨_,image_stable h hf,_,spellOut_length L w,w,rfl,hw⟩
  intro he
  obtain ⟨S,hs,w,rfl,hw,hb⟩ := he.bounded hp
  obtain ⟨a,rfl⟩ := h.word hb
  exact ⟨_,indicator_state L d hs,a,(spellOut_length _ _).symm,by simp [indicator,hw]⟩

/-- Interface to canonical operators. -/
def Implements (H : TwoQuditOp d) (M : CPU Q R) (E : Env Q R)
    (B : ROM Q R) (L : ℕ → Letter) :=
  ∀ v, v ∈ opKerQ H ↔ (finiteLaw M E B L d).ok v

theorem implements_positive {H : TwoQuditOp d} (h : Implements H M E B L) :
    (ofOp H).Positive := by
  intro v hz he
  apply (h v).mpr
  exact ⟨fun p hp => hz p (fun w hw => ((h w).mp hw).1 p hp),
    fun p q hp => he p q (fun w hw => ((h w).mp hw).2 p q hp)⟩

theorem implements_open {H : TwoQuditOp d} (h : Implements H M E B L)
    (hL : Covers E.N d L) (hp : 0 < E.N) (hd : 0 < d) (n : ℕ) :
    IsFF1DOpenQ H n ↔ Live M E B n := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have he : Realizes (Equiv.refl (Fin d)) (finiteLaw M E B L d) H := fun v => h v
  exact (he.open_iff n).trans (finite_iff hL hp _)

end
end PU2.Sim
