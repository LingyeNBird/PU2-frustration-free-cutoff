module

public import PU2.SignedMatchingLiftLayout

@[expose] public section


/-!
# Exact open and periodic tests for selector blocks

Extract complete blocks by dropping at most one initial half. On rings
choose the starting point using a rotation-invariant support witness.
No compatibility of the unobserved ends is assumed in the open proof.
-/
namespace PU2.MatchLift

noncomputable section
open Cell

variable {X : Type}

def Starts : List (Cell X) → Prop
  | [] => True
  | a::_ => enter a = 0

def raw (u : List (X × Bool)) := u.flatMap (fun p => word p.1 p.2)

@[simp] lemma raw_cons (x : X) (b : Bool) (u : List (X × Bool)) :
    raw ((x,b)::u) = L x b :: Q :: raw u := rfl

@[simp] lemma raw_nil : raw ([] : List (X × Bool)) = [] := rfl

namespace Selectors

variable {K : Law X} {S : Selectors K} {f : Amp (Cell X)}

lemma is_pair (a b : Cell X) (ha : enter a = 0) (he : exit a = enter b) :
    ∃ x t, (a,b) = (L x t,Q) ∨ (a,b) = (P,R x t) := by
  cases a <;> cases b <;> simp [enter,exit] at ha he ⊢

lemma other_end (a : Cell X) : enter a ≠ 0 ↔ exit a = 0 := by
  cases a <;> simp [enter,exit]

variable (hf : S.blocks.law.State f)
include hf

lemma fits {a b : Cell X} {u v} (h : f (u++a::b::v) ≠ 0) : exit a = enter b := by
  by_contra hne
  apply h
  apply Matching.State_zero hf
  change bad (K := K) (a,b)
  cases a <;> cases b <;> first | exact hne | exact (hne rfl).elim

lemma take_blocks (m : ℕ) (w : List (Cell X)) (hw : 2*m ≤ w.length)
    (he : Starts w) (hn : f w ≠ 0) :
    ∃ (u : List (X × Bool)) (r : List (Cell X)), u.length = m ∧ 2*m+r.length = w.length ∧ Starts r ∧ f (raw u ++ r) ≠ 0 := by
  induction m generalizing w f with
  | zero => exact ⟨[],w,rfl,by simp,he,hn⟩
  | succ m ih =>
    rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hw <;> try omega
    have hab := fits hf (a := a) (b := b) (u := []) (v := w) hn
    obtain ⟨x,t,ht⟩ := is_pair a b he hab
    have hh : f (L x t::Q::w) ≠ 0 := by
      rcases ht with h|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact hn
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact fun he => hn ((slide hf [] w x t).symm.trans he)
    have hw' : Starts w := by
      cases w with
      | nil => trivial
      | cons c w =>
        exact (fits hf (u := [L x t]) (a := Q) (b := c) (v := w) hh).symm
    obtain ⟨u,r,hu,hr,hs,hf'⟩ := ih (hf.inside [L x t,Q] []) w (by omega) hw'
      (by simpa using hh)
    refine ⟨(x,t)::u,r,by simp [hu],?_,hs,?_⟩
    · simp only [List.length_cons];omega
    · simpa using hf'

lemma normalize (u : List (X × Bool)) (hu : 2 ≤ u.length) (l r : List (Cell X)) :
    f (l ++ raw u ++ r) = f (l ++ encode (u.map Prod.fst) ++ r) := by
  induction u generalizing l with
  | nil => contradiction
  | cons p u ih =>
    obtain ⟨x,a⟩ := p
    rcases u with _|⟨⟨y,b⟩,u⟩
    · contradiction
    have h0 := free_pair hf l (raw u ++ r) x y a b
    simp only [List.append_assoc,List.map_cons,raw_cons,encode_cons,List.cons_append]
    rw [h0]
    cases u with
    | nil => rfl
    | cons z u =>
      have ht := ih (by simp) (l++[L x false,Q])
      obtain ⟨w,d⟩ := z
      have h1 := free_pair hf (l++[L x false,Q]) (raw u++r) y w b d
      have h2 := free_pair hf (l++[L x false,Q]) (raw u++r) y w false d
      simpa only [List.append_assoc,List.map_cons,raw_cons,encode_cons,List.cons_append,
        List.nil_append] using ((h2.trans h1.symm).trans (by
          simpa only [List.append_assoc,List.map_cons,raw_cons,encode_cons,List.cons_append,List.nil_append]
            using ht))

lemma take_live {m : ℕ} (hm : 2 ≤ m) (w : List (Cell X)) (hw : 2*m ≤ w.length)
    (he : Starts w) (hn : f w ≠ 0) : K.Live m := by
  obtain ⟨u,r,hu,_,_,hu'⟩ := take_blocks hf _ _ hw he hn
  have hnorm := normalize hf u (by omega) [] r
  rw [List.nil_append,List.nil_append] at hnorm
  rw [hnorm] at hu'
  exact ⟨_,projected (hf.inside [] r),u.map Prod.fst,by simp [hu],hu'⟩

lemma align_first {a b : Cell X} {w : List (Cell X)} (he : f (a::b::w) ≠ 0)
    (ha : enter a ≠ 0) : enter b = 0 :=
  (fits hf (a := a) (b := b) (u := []) (v := w) he).symm.trans ((other_end a).mp ha)

omit hf in
lemma upper {m : ℕ} (hm : 2 ≤ m) (h : S.blocks.law.Live (2*m+1)) : K.Live m := by
  obtain ⟨f,hf,w,hw,hn⟩ := h
  rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp only [List.length_nil,List.length_cons] at hw <;> try omega
  by_cases ha : enter a = 0
  · exact take_live hf hm _ (by simp only [List.length_cons];omega : 2*m ≤ (a::b::w).length) ha hn
  · have hb := align_first hf hn ha
    exact take_live (hf.inside [a] []) hm (b::w) (by simp only [List.length_cons];omega)
      hb (by simpa using hn)

omit hf in
theorem blocks_cut [Nonempty X] (S : Selectors K) {m : ℕ} (h : K.Cut m) :
    S.blocks.law.Cut (2*m+1) := by
  have hm := h.at_least_two
  have hl := S.lift_live h.1
  rw [show 2*(m-1)+2=2*m+1-1 by omega] at hl
  exact ⟨hl,fun he => h.2 (upper hm he)⟩

omit hf in
lemma aligned_ring (hp : K.Positive) {n : ℕ} (hn : 2 ≤ n) (h : S.blocks.law.Cyclic n) :
    ∃ f, S.blocks.law.State f ∧ Sym f ∧ ∃ w, w.length = n ∧ Starts w ∧ f w ≠ 0 := by
  obtain ⟨f,hf,hs,w,hw,he⟩ := h.symmetric (S.blocks_pos hp).law_pos
  refine ⟨f,hf,hs,?_⟩
  rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp only [List.length_nil,List.length_cons] at hw <;> try omega
  by_cases ha : enter a = 0
  · exact ⟨a::b::w,hw,ha,he⟩
  · have hb := align_first hf he ha
    rw [hs] at he
    exact ⟨(b::w)++[a],by simpa using hw,hb,he⟩

omit hf in
lemma ring_even (hp : K.Positive) {n : ℕ} (hn : 2 ≤ n) (h : S.blocks.law.Cyclic n) :
    n = 2*(n/2) := by
  obtain ⟨g,hg,hs,w,rfl,he,hw⟩ := aligned_ring hp hn h
  obtain ⟨u,v,hu,hv,hst,hnz⟩ := take_blocks hg (w.length/2) w (by omega) he hw
  by_contra hh
  have hvl : v.length = 1 := by omega
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hvl
  rcases u with _|⟨⟨x,t⟩,u⟩
  · simp at hu;omega
  rw [hs.swap] at hnz
  have h0 : exit z = 0 := fits hg (a := z) (b := L x t) (u := []) (v := Q::raw u) hnz
  exact (other_end z).mpr h0 hst

omit hf in
lemma ring_upper (hp : K.Positive) {m : ℕ} (hm : 2 ≤ m) (h : S.blocks.law.Cyclic (2*m)) :
    K.Cyclic m := by
  obtain ⟨g,hg,hs,w,hw,he,hn⟩ := aligned_ring hp (by omega) h
  obtain ⟨u,v,hu,hv,_,hnz⟩ := take_blocks hg m w hw.ge he hn
  have hv0 : v = [] := List.length_eq_zero_iff.mp (by omega)
  subst v
  have hnorm := normalize hg u (by omega) [] []
  simp only [List.nil_append,List.append_nil] at hnorm hnz
  rw [hnorm] at hnz
  have sym : Sym (fun t => g (encode t)) := by
    intro x r
    dsimp only
    rw [encode_append,hs.swap]
    rfl
  exact ⟨_,(projected hg).ring_of_sym sym,u.map Prod.fst,by simp [hu],hnz⟩

end Selectors

end

end PU2.MatchLift
