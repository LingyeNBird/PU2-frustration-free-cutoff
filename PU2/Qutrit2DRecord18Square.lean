module

public import PU2.Qutrit2DRecord18Base

@[expose] public section


/-!
# Conditioning an open square to the width-18 strip

We prove this reduction for an arbitrary complex many-body tensor. All indices
outside the first two rows are fixed throughout the reduction.
-/
namespace PU2.Record18

abbrev Cell := Fin 18 × Fin 18
abbrev Config := Cell → Letter
abbrev Pair := Letter × Letter
abbrev State := QState 3 Cell

def number (p : Pair) : ℕ := 3*p.1.val + p.2.val
def decode (x : Col) : Pair := (⟨x.val/3,by omega⟩,⟨x.val%3,by omega⟩)

lemma decode_number (p : Pair) (hp : number p < 8) :
    decode ⟨number p,hp⟩ = p := by
  rcases p with ⟨i,j⟩
  apply Prod.ext <;> apply Fin.ext <;> simp only [number,decode] <;> omega

lemma number_bad (p : Pair) (hp : ¬ number p < 8) : p = (2,2) := by
  rcases p with ⟨i,j⟩
  simp only [number] at hp
  apply Prod.ext
  · apply Fin.ext; change i.val = 2; omega
  · apply Fin.ext; change j.val = 2; omega

def place (s : Config) (w : List Pair) : Config :=
  fun p => if p.1 = 0 then (w.getD p.2.val (0,0)).1
           else if p.1 = 1 then (w.getD p.2.val (0,0)).2 else s p

def restricted (ψ : State) (s : Config) (w : Word) : ℂ :=
  if w.length = 18 then ψ (place s (w.map decode)) else 0

def VRel (ψ : State) : Prop :=
  ∀ (c : Fin 18) (t : Config), t (0,c) = 2 → t (1,c) = 2 → ψ t = 0

def HRel (ψ : State) : Prop :=
  ∀ (r c d : Fin 18), d.val = c.val+1 →
    ∀ t, sliceQ ψ (r,c) (r,d) t ∈ opKerQ hH

lemma readAt (u v : List Pair) (x y x' y' : Pair) (i : ℕ) :
    (u ++ x :: y :: v).getD i (0,0) =
    if i = u.length then x else if i = u.length+1 then y
      else (u ++ x' :: y' :: v).getD i (0,0) := by
  induction u generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  | cons z u ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [List.cons_append, List.length_cons, List.getD_cons_succ,
        Nat.succ.injEq] using ih i

lemma readFirst (u v : List Pair) (x y : Pair) :
    (u ++ x :: y :: v).getD u.length (0,0) = x := by
  rw [readAt u v x y x y, ite_eq_left rfl]

lemma readSecond (u v : List Pair) (x y : Pair) :
    (u ++ x :: y :: v).getD (u.length+1) (0,0) = y := by
  rw [readAt u v x y x y, ite_eq_right (by omega), ite_eq_left rfl]

def packPair (b : Bool) (s i : Letter) : Pair := if b then (s,i) else (i,s)

def rowId (b : Bool) : Fin 18 := if b then 1 else 0

lemma place_pair (s : Config) (u v : List Pair) (b : Bool) (x y a d : Letter)
    (c e : Fin 18) (hc : c.val = u.length) (he : e.val = u.length+1) :
    place s (u ++ packPair b x a :: packPair b y d :: v) =
    setTwoQ (place s (u ++ packPair b x 0 :: packPair b y 0 :: v))
      (rowId b,c) (rowId b,e) a d := by
  funext ⟨i,j⟩
  have hne : c ≠ e := by omega
  have r : (u ++ packPair b x a :: packPair b y d :: v).getD j.val (0,0) =
      if j = c then packPair b x a else if j = e then packPair b y d
      else (u ++ packPair b x 0 :: packPair b y 0 :: v).getD j.val (0,0) := by
    rw [readAt u v _ _ (packPair b x 0) (packPair b y 0)]
    simp only [Fin.ext_iff, hc, he]
  by_cases jc : j = c
  · subst j
    simp only [place, setTwoQ, hc, readFirst]
    cases b <;> by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
      simp_all [rowId, packPair]
  by_cases je : j = e
  · subst j
    simp only [place, setTwoQ, he, readSecond]
    cases b <;> by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
      simp_all [rowId, packPair]
  · simp only [place, r, setTwoQ, Prod.mk.injEq, jc, je, and_false, ↓reduceIte]

lemma probe_eq {ψ : State} (hv : VRel ψ) (s : Config) (u v : Word)
    (hl : u.length+v.length+2 = 18) (x y : Pair) :
    probe (pairVec (restricted ψ s) u v) (number x) (number y) =
      ψ (place s (u.reverse.map decode ++ x :: y :: v.map decode)) := by
  let a := u.reverse.map decode
  have ha : a.length = u.length := by simp [a]
  unfold probe
  split
  next h =>
    rw [pairAt _ _ _ h.1 h.2]
    simp [restricted, List.map_append, decode_number, show u.length+(v.length+1+1) = 18 by omega]
  next h =>
    apply Eq.symm
    by_cases hx : number x < 8
    · have hy : y = (2,2) := number_bad _ (fun h' => h ⟨hx,h'⟩)
      subst y
      apply hv ⟨a.length+1,by omega⟩ <;> simp [place, a]
    · have he := number_bad x hx
      subst x
      apply hv ⟨a.length,by omega⟩ <;> simp [place, a]

lemma restrict_strip {ψ : State} (hh : HRel ψ) (hv : VRel ψ) (s : Config) :
    Strip (restricted ψ s) := by
  intro u v b x y
  by_cases hl : u.length+v.length+2 = 18
  · let U := u.reverse.map decode
    let V := v.map decode
    have hlen : U.length = u.length := by simp [U]
    let c : Fin 18 := ⟨U.length, by omega⟩
    let d : Fin 18 := ⟨U.length+1, by omega⟩
    let t := place s (U ++ packPair b x 0 :: packPair b y 0 :: V)
    have he : readPair (pairVec (restricted ψ s) u v) b x.val y.val =
        sliceQ ψ (rowId b,c) (rowId b,d) t := by
      funext ⟨i,j⟩
      have ec (f g : Letter) : colIndex b f.val g.val = number (packPair b f g) := by
        cases b <;> rfl
      simp only [readPair,ec,probe_eq hv s u v hl,sliceQ]
      exact congrArg ψ (place_pair s U V b x y i j c d rfl rfl)
    rw [he]
    exact hh _ _ _ rfl _
  · have he : pairVec (restricted ψ s) u v = 0 := by
      funext j
      have hl' : u.length+(v.length+1+1) ≠ 18 := by omega
      simp [pairVec,restricted,hl']
    rw [he]
    convert (opKerQ hH).zero_mem using 1
    ext p
    simp [readPair,probe]

def topPair (s : Config) (i : Fin 18) : Pair := (s (0,i),s (1,i))

lemma lift_square (hz : ∀ φ : Word → ℂ, Strip φ → ∀ w, w.length = 18 → φ w = 0) :
    ¬ IsFF2DOpenQ hH hV 18 := by
  rintro ⟨ψ,hne,hh,hv⟩
  have hv' : VRel ψ := by
    intro c t h0 h1
    have h := (applyTwoSiteQ_eq_zero_iff hV (show ((0 : Fin 18),c) ≠ (1,c) by simp) ψ).mp
      (hv 0 c (by decide)) t
    rw [memV] at h
    change ψ (setTwoQ t (0,c) (1,c) 2 2) = 0 at h
    have he := setTwoQ_self t (0,c) (1,c)
    rw [h0,h1] at he
    rwa [he] at h
  have hh' : HRel ψ := by
    intro r c d he
    have hcd : c ≠ d := by omega
    have hlt : c.val+1 < 18 := by omega
    have heq : (⟨c.val+1,hlt⟩ : Fin 18) = d := Fin.ext he.symm
    have h := hh r c hlt
    rw [heq] at h
    exact (applyTwoSiteQ_eq_zero_iff hH (by simp [hcd]) ψ).mp h
  apply hne
  funext s
  change ψ s = 0
  by_cases h : ∀ i, number (topPair s i) < 8
  · let cols : Fin 18 → Col := fun i => ⟨number (topPair s i),h i⟩
    have ha := hz _ (restrict_strip hh' hv' s) (List.ofFn cols) (by simp)
    have he : place s ((List.ofFn cols).map decode) = s := by
      funext ⟨r,c⟩
      have hr : ((List.ofFn cols).map decode).getD c.val (0,0) = topPair s c := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
        simp only [List.getElem_map, List.getElem_ofFn, Option.getD_some]
        exact decode_number _ _
      simp only [place, hr, topPair]
      split_ifs with h0 h1
      · rw [h0]
      · rw [h1]
      · rfl
    unfold restricted at ha
    rwa [ite_eq_left (show (List.ofFn cols).length = 18 from List.length_ofFn), he] at ha
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have he := number_bad _ (Nat.not_lt.mpr hi)
    exact hv' i s (congrArg Prod.fst he) (congrArg Prod.snd he)

end PU2.Record18
