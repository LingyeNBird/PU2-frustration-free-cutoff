module

public import PU2.QutritRank3G9HeightOne
public import PU2.QutritRank3G9PathShift

@[expose] public section


/-!
# Height, binary shifts and the first cutoff tests

The shifted spaces give cutoffs eleven, ten and twelve for incoming
heights one, two and three. Height four needs just one dimension at
binary degree five for the twelve-site test. The weaker bound of three
already gives fourteen. At height five the binary sixth degree is zero.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {k : ℕ}

lemma Fan.maximal (A : Fan h a) (hp : HasPred h a) :
    ∃ k, 1 ≤ k ∧ Stops (revOp h) k a := by
  classical
  have hs : Starts (revOp h) 1 a := (starts_one A.nz).mpr ((hasSucc_rev _ _).mpr hp)
  have hn : ∃ k, ¬ Starts (revOp h) k a := by
    obtain ⟨n,hd⟩ := not_forall.mp A.base.reverse.finite
    exact ⟨n,fun ⟨p,_⟩ => hd (isFF1DOpenQ_mono (Nat.le_succ _) (QRecord.path_ff p))⟩
  have he := Nat.find_spec hn
  have ht : 1 < Nat.find hn := lt_of_not_ge (fun hl => he (starts_mono hl hs))
  refine ⟨Nat.find hn-1,by omega,?_,?_⟩
  · exact not_not.mp (Nat.find_min hn (by omega))
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hn)]

namespace Chain

variable (C : Chain h a z k)
include C

lemma pred (hk : 1 ≤ k) : HasPred h a :=
  (hasSucc_rev _ _).mp (starts_source (starts_mono hk C.stops.1))

lemma shift_three (F : Nine h) (hk : 2 ≤ k) : ∃ w, Shift h a w 3 := by
  rcases C.fan.binary_cases F (C.pred (by omega)) with ⟨x,y,D,P⟩ | hT
  · exact ⟨y,(C.rank_one_shift (by omega) D P F).1⟩
  obtain ⟨T⟩ := hT
  exact T.shift (n := 2) (C.three F hk).le

theorem from_three (F : Nine h) (hk : 2 ≤ k) (hm : 2*k+6 ≤ m) :
    ¬ IsFF1DOpenQ h m := by
  obtain ⟨w,H⟩ := C.shift_three F hk
  have hu := (H.nonincrease (by omega : 3 ≤ k+1)).trans_eq (C.three F hk)
  exact C.fan.shift_cutoff C.stops le_rfl (H.later (by omega)) (by omega)

theorem five_one (F : Nine h) (hk : k = 4) (ht : size h a 5 ≤ 1) :
    ¬ IsFF1DOpenQ h 12 := by
  subst k
  obtain ⟨w,H⟩ := C.shift_three F (by decide)
  exact C.fan.shift_cutoff C.stops (by decide : 4+1 ≤ 5) (H.later (by decide)) (by omega)

theorem high_bounds (F : Nine h) (hk : k = 4) (M : MBounds h) : ¬ IsFF1DOpenQ h 12 := by
  subst k
  have hh := hilb_growth h 4
  have he := C.early le_rfl
  have ht := M.d5
  change size h a 5 + hilb h 4 = hilb h 5 at he
  change hilb h 5 ≤ hilb h 4 + dim h 5 at hh
  exact C.five_one F rfl (by omega)

lemma binary_product (F : Nine h) (P : Factor h x y) (hx : ev x a = 0)
    (hy : ev y a = 0) : k ≤ 4 := by
  have D : Duo a x y := ⟨C.fan.nz,hx,hy,li_of_ne_ray P.left P.right (P.distinct F.cubic)⟩
  exact le_of_not_gt fun he => C.fan.rank_one_height D P F (starts_mono he C.stops.1)

lemma avoid_product (P : Factor h x y) (hk : 4 ≤ k) : ev x a = 0 := by
  by_contra he
  exact height_off P C.fan he (starts_mono hk C.stops.1)

theorem long_product (F : Nine h) (hk : 5 ≤ k) (P : Factor h x y) :
    ¬ IsFF1DOpenQ h 12 := by
  have hx := C.avoid_product P (by omega)
  have hy : ev y a ≠ 0 := fun he => (by omega : ¬ k ≤ 4) (C.binary_product F P hx he)
  rcases C.fan.binary_cases F (C.pred (by omega)) with ⟨u,v,D,Q⟩ | hT
  · exact ((by omega : ¬ k ≤ 4) (C.binary_product F Q D.first D.second)).elim
  obtain ⟨T⟩ := hT
  let O : Orbit h a x y z k := ⟨C,T,P,hx,hy,by omega⟩
  have hh := O.height
  exact C.fan.binary_cutoff C.stops (O.sixth_zero F hk) (by omega)

theorem long (F : Nine h) (hk : 5 ≤ k) : ¬ IsFF1DOpenQ h 12 := by
  by_cases hp : NoPred h
  · have hl : k ≤ 5 := le_of_not_gt fun he =>
      F.height hp a C.fan.nz C.fan.rank.ge (starts_mono he C.stops.1)
    exact C.fan.binary_cutoff C.stops (C.one_sided_five F hp hk) (by omega)
  by_cases he : ∃ x y, Factor h x y
  · obtain ⟨_,_,P⟩ := he
    exact C.long_product F hk P
  have P := F.toFinCase.no_products he
  obtain ⟨b,hb,hh⟩ := branch_exists (mt (noSucc_rev h).mp hp)
  obtain ⟨_,B⟩ := (fan_of F.reverse.toFinCase hb hh).arc (P.reverse.empty b)
  obtain ⟨_,A⟩ := C.fan.arc (P.empty a)
  exact (A.height_four B (starts_mono hk C.stops.1)).elim

end Chain

lemma short_one (F : Nine h) (C : Chain h a z 1) : ¬ IsFF1DOpenQ h 11 := by
  rcases C.fan.binary_cases F (C.pred le_rfl) with ⟨x,y,D,P⟩ | hT
  · obtain ⟨H,ht⟩ := C.rank_one_shift le_rfl D P F
    exact C.fan.shift_cutoff C.stops (by decide) H (by omega)
  obtain ⟨T⟩ := hT
  exact T.one C

theorem Fan.short (A : Fan h a) (F : Nine h) (hs : Stops (revOp h) k a)
    (hk : 1 ≤ k) (hu : k ≤ 3) : ¬ IsFF1DOpenQ h 12 := by
  obtain ⟨_,⟨C⟩⟩ := A.chain_data hs
  by_cases he : k = 1
  · subst k
    exact fun hf => short_one F C (isFF1DOpenQ_mono (by decide) hf)
  exact C.from_three F (by omega) (by omega)

theorem Fan.fourteen (A : Fan h a) (F : Nine h) (hp : HasPred h a) :
    ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨k,hk,hs⟩ := A.maximal hp
  obtain ⟨_,⟨C⟩⟩ := A.chain_data hs
  by_cases he : k ≤ 3
  · exact fun hf => A.short F hs hk he (isFF1DOpenQ_mono (by decide) hf)
  by_cases he' : k = 4
  · exact C.from_three F (by omega) (by omega)
  exact fun hf => C.long F (by omega) (isFF1DOpenQ_mono (by decide) hf)

end
end PU2.QR3.G9
