module

public import PU2.QutritRank3G10PlateauDiagonal

@[expose] public section


/-!
# Choosing the last diagonal in four triangular transitions

The two diagonals are actual paths on physical letters. At least
one last letter occurs on neither path at the three preceding
positions. A cut through this letter and away from the other listed
rays makes all three preceding square transitions invertible, even
if the final transition has coincident diagonal rays.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

variable {a b c d p q r : V} {k N : ℕ}

def Earlier (h : TwoQuditOp 3) (u v : V) : Prop :=
  ∀ n, Starts (revOp h) n u → Starts (revOp h) (n+1) v

lemma earlier_edge (hv : v ≠ 0) (he : tensorVecQ u v ∈ opKerQ h) : Earlier h u v :=
  fun _ hu => starts_prepend hv ((edge_rev _ _ _).mpr he) hu

lemma Earlier.trans (H : Earlier h u v) (K : Earlier h v w) : Earlier h u w :=
  fun n hn => K n (starts_mono (Nat.le_succ n) (H n hn))

lemma Earlier.irrefl (A : FinCase h) (hu : u ≠ 0) : ¬ Earlier h u u := by
  intro H
  apply A.reverse.finite
  intro n
  have h₁ (m : ℕ) : Starts (revOp h) m u := by
    induction m with
    | zero => exact starts_zero hu
    | succ m ih => exact H _ ih
  obtain ⟨p,_⟩ := h₁ n
  exact isFF1DOpenQ_mono (Nat.le_succ n) (QRecord.path_ff p)

lemma Earlier.different (H : Earlier h u v) (A : FinCase h) (hu : u ≠ 0) :
    ray u ≠ ray v := by
  intro he
  exact Earlier.irrefl A hu fun n hn => starts_ray hu he.symm (H n hn)

structure Rail (h : TwoQuditOp 3) (a b c d : V) : Prop where
  na : a ≠ 0
  nb : b ≠ 0
  nc : c ≠ 0
  nd : d ≠ 0
  ab : tensorVecQ a b ∈ opKerQ h
  bc : tensorVecQ b c ∈ opKerQ h
  cd : tensorVecQ c d ∈ opKerQ h

namespace Rail
variable (H : Rail h a b c d)
include H

lemma long : Long h d := earlier_edge H.nd H.cd 2
  (earlier_edge H.nc H.bc 1 (earlier_edge H.nb H.ab 0 (starts_zero H.na)))

lemma near : Zone h c := Or.inr (Or.inl ⟨d,H.nd,H.long,H.cd⟩)
lemma middle : Zone h b := Or.inr (Or.inr (Or.inl ⟨c,H.nc,⟨d,H.nd,H.long,H.cd⟩,H.bc⟩))
lemma far : Zone h a := Or.inr (Or.inr (Or.inr
  ⟨b,H.nb,⟨c,H.nc,⟨d,H.nd,H.long,H.cd⟩,H.bc⟩,H.ab⟩))

lemma through (hn : ¬ Earlier h p d) (T : Test h m p r) :
    ev r a ≠ 0 ∧ ev r b ≠ 0 ∧ ev r c ≠ 0 := by
  have diff {x : V} (hx : x ≠ 0) (he : Earlier h x d) : ray x ≠ ray p :=
    fun hh => hn fun n hs => he n (starts_ray hx hh.symm hs)
  have hc := earlier_edge H.nd H.cd
  have hb := (earlier_edge H.nc H.bc).trans hc
  exact ⟨T.guard _ H.na H.far (diff H.na ((earlier_edge H.nb H.ab).trans hb)),
    T.guard _ H.nb H.middle (diff H.nb hb),T.guard _ H.nc H.near (diff H.nc hc)⟩

end Rail

structure Stair (h : TwoQuditOp 3) (z : V) (N n : ℕ) where
  A : Duo (state h z N n)
  B : Duo (state h z N (n+1))
  C : Duo (state h z N (n+2))
  D : Duo (state h z N (n+3))
  E : Duo (state h z N (n+4))
  a : V
  b : V
  c : V
  x : V
  d : V
  f : V
  g : V
  y : V
  first : (red h z N n).Tri A B a d
  second : (red h z N (n+1)).Tri B C b f
  third : (red h z N (n+2)).Tri C D c g
  fourth : (red h z N (n+3)).Tri D E x y

namespace Stair

theorem make (R : Ready h m k N z) (hn : k < n) (hl : n+4 ≤ N)
    (ha : size h z N (n+3) = 2) (hb : size h z N (n+4) = 2)
    (ht : (red h z N (n+3)).Thin) : Nonempty (Stair h z N n) := by
  have ho := R.order
  obtain ⟨D,E,x,y,H⟩ := Band.tri_of_thin (red_active (by omega)) ha hb ht
  obtain ⟨C,c,g,K,_⟩ := H.backward (red_join _ _ _ (n+2)) R.hp
    (R.det (by omega)) (red_active (by omega)) (R.lower (by omega) (by omega))
  obtain ⟨B,b,f,J,_⟩ := K.backward (red_join _ _ _ (n+1)) R.hp
    (R.det (by omega)) (red_active (by omega)) (R.lower (by omega) (by omega))
  obtain ⟨A,a,d,I,_⟩ := J.backward (red_join _ _ _ n) R.hp
    (R.det (by omega)) (red_active (by omega)) (R.lower (by omega) (by omega))
  exact ⟨⟨A,B,C,D,E,a,b,c,x,d,f,g,y,I,J,K,H⟩⟩

variable (S : Stair h z N n)

lemma left : Rail h S.a S.b S.c S.x :=
  ⟨S.first.nx,S.second.nx,S.third.nx,S.fourth.nx,
    (S.first.edges S.second (red_join _ _ _ _)).1,(S.second.edges S.third (red_join _ _ _ _)).1,
    (S.third.edges S.fourth (red_join _ _ _ _)).1⟩

lemma right : Rail h S.d S.f S.g S.y :=
  ⟨S.first.ny,S.second.ny,S.third.ny,S.fourth.ny,
    (S.first.edges S.second (red_join _ _ _ _)).2,(S.second.edges S.third (red_join _ _ _ _)).2,
    (S.third.edges S.fourth (red_join _ _ _ _)).2⟩

lemma choice (A : FinCase h) : ∃ p, (p = S.x ∨ p = S.y) ∧ Long h p ∧
    ¬ Earlier h p S.x ∧ ¬ Earlier h p S.y := by
  have hx := Earlier.irrefl A S.fourth.nx
  have hy := Earlier.irrefl A S.fourth.ny
  by_cases hxy : Earlier h S.x S.y
  · exact ⟨S.y,Or.inr rfl,S.right.long,fun h => hx (hxy.trans h),hy⟩
  exact ⟨S.x,Or.inl rfl,S.left.long,hx,hxy⟩

lemma prev (hx : ¬ Earlier h p S.x) (hy : ¬ Earlier h p S.y) (T : Test h m p r) :
    Function.Injective ((red h z N n).eval r) ∧
    Function.Injective ((red h z N (n+1)).eval r) ∧
    Function.Injective ((red h z N (n+2)).eval r) := by
  obtain ⟨ha,hb,hc⟩ := S.left.through hx T
  obtain ⟨hd,hf,hg⟩ := S.right.through hy T
  exact ⟨S.first.invertible ha hd,S.second.invertible hb hf,S.third.invertible hc hg⟩

end Stair

lemma raw_inj (he : state h z N (n+1) = ⊤)
    (hi : Function.Injective ((red h z N n).eval r)) :
    Function.Injective ((rho h z n).eval r) := by
  intro a b hab
  have h₁ : a ∈ state h z N (n+1) := by rw [he]; trivial
  have h₂ : b ∈ state h z N (n+1) := by rw [he]; trivial
  exact congrArg Subtype.val (@hi ⟨a,h₁⟩ ⟨b,h₂⟩
    (Subtype.ext (by rw [red,Band.trim_eval,Band.trim_eval]; exact hab)))

lemma red_inj (hi : Function.Injective ((rho h z n).eval r)) :
    Function.Injective ((red h z N n).eval r) := by
  intro a b hab
  apply Subtype.ext
  apply hi
  have hh := congrArg Subtype.val hab
  rwa [red,Band.trim_eval,Band.trim_eval] at hh

lemma red_zero (he : (rho h z n).eval r = 0) : (red h z N n).eval r = 0 := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rw [red,Band.trim_eval,he]
  rfl

namespace Stair
variable (S : Stair h z N n)

lemma last_inj (hc : ray S.c ≠ ray p) (hg : ray S.g ≠ ray p)
    (T : Test h m p r) (he : state h z N (n+3) = ⊤) :
    Function.Injective ((rho h z (n+2)).eval r) :=
  raw_inj he (S.third.invertible (T.guard _ S.third.nx S.left.near hc)
    (T.guard _ S.third.ny S.right.near hg))

lemma singular (hp : p = S.x ∨ p = S.y) (T : Test h m p r) :
    ¬ Function.Injective ((rho h z (n+3)).eval r) := by
  intro hi
  apply S.fourth.singular _ (red_inj hi)
  rcases hp with rfl | rfl
  · exact Or.inl T.zero
  exact Or.inr T.zero

end Stair


end
end G10
end QR3
end PU2
