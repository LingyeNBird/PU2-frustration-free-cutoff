module

public import PU2.OneDUndecidableFlight

@[expose] public section


/-!
# Reading a tiling by the final contents of its transactions

A piece reads one or two parent letters. Its interpretation is existential.
No unique factorization assumption is required. Adjacent ready pieces
can merge, while a pair at the central gate can split back into singles.
-/
namespace PU2.Sim
open Function Register
noncomputable section

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]

inductive Piece (E : Env Q R) (B : ROM Q R) : Word → Word → Prop where
  | ready {b : Board} {x : Letter} (i : Site) (hb : b.Fits E.N) (hr : Rep E.N b.track x) :
      Piece E B (single i b) [x]
  | pair {c : Control} {t t' : Tape} {x y : Letter} (p : Pos)
      (ht : t.Bounded E.N) (hc : c.Bounded E.N)
      (e : Exec E B c t (some t')) (r : Input ⟨E,B,t'⟩ x y) :
      Piece E B (inFlight c t p) [x,y]

inductive Tiling (E : Env Q R) (B : ROM Q R) : Word → Word → Prop where
  | nil : Tiling E B [] []
  | cons {a b x y} (p : Piece E B a x) (r : Tiling E B b y) :
      Tiling E B (a++b) (x++y)

def expand (E : Env Q R) (B : ROM Q R) (S : Language) : Language :=
  fun w => ∃ l, Tiling E B w l ∧ S l

variable {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language}
  {a b : Board} {w v l r : Word} {x y : Letter} {t t' : Tape} {c : Control}

lemma Piece.length (h : Piece E B w l) : w.length = 64*l.length ∧ 0 < w.length := by
  cases h <;> simp

lemma Tiling.length (h : Tiling E B w l) : w.length = 64*l.length := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [p.length.1,ih,Nat.mul_add]

lemma Piece.tiling (h : Piece E B w l) : Tiling E B w l := by
  simpa using Tiling.cons h Tiling.nil

lemma Tiling.append (h : Tiling E B w l) (k : Tiling E B v r) :
    Tiling E B (w++v) (l++r) := by
  induction h with
  | nil => exact k
  | cons p _ ih => rw [List.append_assoc,List.append_assoc];exact .cons p ih

lemma Tiling.dock (ht : t.Bounded E.N) (i : Input ⟨E,B,t⟩ x y) :
    Tiling E B (Sim.dock t) [x,y] :=
  .cons (.ready 63 (ht.half false) i.1) (Piece.ready 0 (ht.half true) i.2).tiling

lemma expand.left (a : Tiling E B w l)
    (b : expand E B (fun q => S (l++q)) v) : expand E B S (w++v) := by
  obtain ⟨r,hr,hs⟩ := b
  exact ⟨_,a.append hr,hs⟩

lemma expand.right (b : Tiling E B v r)
    (a : expand E B (fun q => S (q++r)) w) : expand E B S (w++v) := by
  obtain ⟨l,hl,hs⟩ := a
  exact ⟨_,hl.append b,hs⟩

lemma expand.pair (ht : t.Bounded E.N) (hc : c.Bounded E.N)
    (e : Exec E B c t (some t')) (i : Input ⟨E,B,t'⟩ x y) (hs : S [x,y]) (p : Pos) :
    expand E B S (inFlight c t p) :=
  ⟨_,(Piece.pair p ht hc e i).tiling,hs⟩

variable (V : Verifier M B) (hv : Valid E B) (hp : Stable M (E.up M) B S)
include V hv hp

/-- Release from either end of the transaction. A reverse launch uses
the actual directed parent edge, even if the source might be banned. -/
lemma expand.divide (ht : t.Bounded E.N) (e : Exec E B c t (some t'))
    (i : Input ⟨E,B,t'⟩ x y) (hs : S [x,y]) (hg : Gate B c) :
    expand E B S (dock t) := by
  rcases hg with rfl|hf
  · rcases V.backward hv ht e i with h|⟨u,z,hu,he⟩
    · exact ⟨_,.dock ht h,hs⟩
    exact ⟨_,.dock ht hu,(hp.edge he [] []).mpr hs⟩
  have he := e.finished hf
  subst t'
  exact ⟨_,.dock ht i,hs⟩

lemma expand.merge (ht : t.Bounded E.N) (i : Input ⟨E,B,t⟩ x y)
    (hs : S [x,y]) (hc : c.Bounded E.N) (hg : Gate B c) :
    expand E B S (landing c t) := by
  rcases hg with rfl|hf
  · rcases V.forward hv ht i (hp.pair hs) with h|⟨u,z,he,hu,h⟩
    · exact expand.pair ht hc h i hs center
    exact expand.pair ht hc h hu ((hp.edge he [] []).mp hs) center
  exact expand.pair ht hc (.split ((ROM.split_iff _ _).mpr hf)) i hs center

lemma expand.flight (ht : t.Bounded E.N) (hc : c.Bounded E.N)
    (e : Exec E B c t (some t')) (i : Input ⟨E,B,t'⟩ x y) (hs : S [x,y]) :
    FlightClosed E B (expand E B S) c t t' where
  fit := ht
  ctrl := hc
  success := e
  move := expand.pair ht hc e i hs
  change p _ _ hc' hz he := expand.pair (ht.update p hz) hc' he i hs p
  gate := expand.divide V hv hp ht e i hs

lemma Piece.localAt (hl : M.halt E.regs.q = false) (h : Piece E B w l) (hs : S l) :
    LocalAt M E B (expand E B S) w := by
  cases h with
  | ready i hb hr =>
    apply LocalAt.ready hb hl i
    intro b' hb' he j
    rw [he] at hr
    exact ⟨_,(Piece.ready j hb' hr).tiling,hs⟩
  | pair p ht hc e i => exact (expand.flight V hv hp ht hc e i hs).localAt hl p

/-- Exactly two ready heads can open a transaction across an ordinary
join. This is the equation on the actual last/first symbols. -/
lemma expand.join (ha : a.Fits E.N) (hb : b.Fits E.N)
    (hx : Rep E.N a.track x) (hy : Rep E.N b.track y)
    (hs : S [x,y]) (ea : single 63 a = l ++ [plain 63 .h (a 63)])
    (eb : single 0 b = plain 0 .h (b 0)::r)
    {u z : Letter} (he : Swap E B (plain 63 .h (a 63)) (plain 0 .h (b 0)) u z) :
    expand E B S (l ++ u::z::r) := by
  obtain ⟨_,_,hg,hu,hz⟩ := (he.seam rfl).ordinary rfl
  have ht := combine_fits ha hb
  have i : Input ⟨E,B,combine a b⟩ x y := ⟨hx,hy⟩
  have hh := expand.merge V hv hp ht i hs he.bound.1.2 hg
  have hA := (update_end (F := mark .ready 63 rest a) ea).2 u
  have hB := (update_start (F := mark .ready 0 rest b) eb).2 z
  have fa := convert_last .ready (.work false) rest u.c a rfl
  have fb := unmark_first .ready rest b
  change update (mark .ready 63 rest a) 63 ⟨63,.a,a 63,u.c⟩ = _ at fa
  change update (mark .ready 0 rest b) 0 (plain 0 .q (b 0)) = flat .q b at fb
  have hu' : u = ⟨63,.a,a 63,u.c⟩ := hu
  have hz' : z = plain 0 .q (b 0) := hz
  rw [← hu'] at fa
  rw [← hz'] at fb
  have eq : landing u.c (combine a b) = l ++ u::z::r := by
    change block (mark (.work false) 63 u.c a) ++ block (flat .q b) = _
    rw [← fa,← fb,hA,hB];simp
  rwa [eq] at hh

end
end PU2.Sim
