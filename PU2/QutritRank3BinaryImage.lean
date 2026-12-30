module

public import PU2.QutritRank3BinaryReturns

@[expose] public section


/-!
# The restricted image of the two first-bond equations

One-step and two-step binary returns give two tests. With the second
site restricted, the length-three equations have full image because
they hit each successor separately in either component. With the first
site restricted in length four, the image contains both copies of the
entire binary pair space. These statements are proved by testing
product words, then extending by the spanning theorems.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open Head

variable {R S : Pair}

section Coordinates
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Both coordinate axes over this subspace lie in the given image. -/
def axes (U : Submodule ℂ (E × E)) : Submodule ℂ E where
  carrier := {v | (v,0) ∈ U ∧ (0,v) ∈ U}
  zero_mem' := ⟨U.zero_mem,U.zero_mem⟩
  add_mem' {x y} hx hy := by
    have h₁ := U.add_mem hx.1 hy.1
    have h₂ := U.add_mem hx.2 hy.2
    simp only [Prod.mk_add_mk,add_zero] at h₁ h₂
    exact ⟨h₁,h₂⟩
  smul_mem' c x hx := by
    have h₁ := U.smul_mem c hx.1
    have h₂ := U.smul_mem c hx.2
    simp only [Prod.smul_mk,smul_zero] at h₁ h₂
    exact ⟨h₁,h₂⟩

lemma axes_mem {U : Submodule ℂ (E × E)} {x : E} (h : ∀ a b : ℂ, (a • x,b • x) ∈ U) :
    x ∈ axes U := by
  have h₁ := h 1 0
  have h₂ := h 0 1
  rw [one_smul,zero_smul] at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma axes_both {U : Submodule ℂ (E × E)} {x y : E} (hx : x ∈ axes U) (hy : y ∈ axes U) :
    (x,y) ∈ U := by
  have he := U.add_mem hx.1 hy.2
  simpa only [Prod.mk_add_mk,add_zero,zero_add] using he

def twice (f : E →ₗ[ℂ] F) : (E × E) →ₗ[ℂ] (F × F) := f.prodMap f

lemma twice_apply (f : E →ₗ[ℂ] F) (p : E × E) : twice f p = (f p.1,f p.2) := rfl

lemma twice_mem {U : Submodule ℂ (E × E)} {f : E →ₗ[ℂ] F} (hf : Function.Injective f)
    {x y : E} (hx : f x ∈ axes (U.map (twice f))) (hy : f y ∈ axes (U.map (twice f))) :
    (x,y) ∈ U := by
  obtain ⟨p,hp,he⟩ := axes_both hx hy
  have hh : p = (x,y) := Prod.ext (hf (congrArg Prod.fst he)) (hf (congrArg Prod.snd he))
  exact hh ▸ hp

end Coordinates

lemma pair_cut {Φ : GS h 2} (he : asPair h Φ = tensorVecQ x y) (u : V) (R : Pair) :
    asLetter h (cut h 1 (firstEval u R) Φ) = (R ⬝ᵥ tensorVecQ u x) • y := by
  rw [← right_eval_first,he,firstEval_tensor,Table.dot_first,ev_comm]

lemma triple_cut (h : TwoQuditOp 3) (x y z u : V) (R : Pair)
    (he : tensorVecQ x y ∈ opKerQ h) (hf : tensorVecQ y z ∈ opKerQ h) :
    asPair h (cut h 2 (firstEval u R) ⟨QRecord.triple x y z,QRecord.triple_mem he hf⟩) =
      (R ⬝ᵥ tensorVecQ u x) • tensorVecQ y z := by
  rw [Table.dot_first,ev_comm]
  funext p
  change (∑ i, firstEval u R i * QRecord.triple x y z (Fin.cons i ![p.1,p.2])) =
    (∑ i, firstEval u R i * x i) * (y p.1 * z p.2)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    change firstEval u R i * (x i * y p.1 * z p.2) = _
    ring

namespace Table

lemma mid_hit (T : Table h z R S) (hx : ev z x = 0)
    (hm : FreeIn h z x) (he : tensorVecQ x y ∈ opKerQ h) :
    y ∈ axes ((midOutput h 1 z R S).map (twice (asLetter h))) := by
  obtain ⟨Φ,hΦ⟩ := (show tensorVecQ x y ∈ LinearMap.range (asPair h) from
    (asPair_range h).symm ▸ he)
  have hd : Φ ∈ D h 2 z := by
    rw [first_iff,hΦ,firstEval_tensor,hx,zero_smul]
  apply axes_mem
  intro a b
  obtain ⟨u,_,hr,hs⟩ := T.binary_lift hm a b
  refine ⟨_,mid_pair (n := 1) u hd R S,?_⟩
  exact Prod.ext ((pair_cut hΦ u R).trans (congrArg (· • y) hr))
    ((pair_cut hΦ u S).trans (congrArg (· • y) hs))

theorem mid_top (T : Table h z R S) (hs : SimpleOut h z) : midOutput h 1 z R S = ⊤ := by
  have hh := T.sq.successors_span hs (T.sq.many_free hs)
    (fun _ _ _ hx hm _ he => T.mid_hit hx hm he)
  apply top_unique
  rintro ⟨X,Y⟩ _
  exact twice_mem (asLetter_inj h) (hh.symm ▸ Submodule.mem_top) (hh.symm ▸ Submodule.mem_top)

theorem middle_rank (T : Table h z R S) (hs : SimpleOut h z) :
    Module.finrank ℂ (middle h 2 z) = 6 := mid_two T (T.mid_top hs)

lemma pair_hit (T : Table h z R S) (hm : Clear h z x) (he : tensorVecQ x y ∈ opKerQ h) :
    tensorVecQ x y ∈ axes ((output h 2 z R S).map (twice (asPair h))) := by
  obtain ⟨p,_,hp,hc⟩ := hm
  apply axes_mem
  intro a b
  obtain ⟨u,hu,hr,hs⟩ := T.binary_lift hc a b
  let Φ : GS h 3 := ⟨QRecord.triple p x y,QRecord.triple_mem hp he⟩
  refine ⟨_,output_pair (n := 2) hu Φ R S,?_⟩
  exact Prod.ext ((triple_cut _ _ _ _ u R hp he).trans (congrArg (· • tensorVecQ x y) hr))
    ((triple_cut _ _ _ _ u S hp he).trans (congrArg (· • tensorVecQ x y) hs))

lemma both_axes (T : Table h z R S) (hs : SimpleOut h z) :
    pencil h z ≤ axes ((output h 2 z R S).map (twice (asPair h))) :=
  T.sq.pairs_span hs (T.sq.many_second hs) (fun _ _ _ _ hm _ he => T.pair_hit hm he)

theorem binary_rectangle (T : Table h z R S) (hs : SimpleOut h z)
    {X Y : GS h 2} (hx : X ∈ D h 2 z) (hy : Y ∈ D h 2 z) :
    (X,Y) ∈ output h 2 z R S := by
  apply twice_mem (asPair_injective h)
  · apply T.both_axes hs
    rw [← pencil_asPair]
    exact ⟨X,hx,rfl⟩
  · apply T.both_axes hs
    rw [← pencil_asPair]
    exact ⟨Y,hy,rfl⟩


/-- Test the middle letter with z, after two complementary first cuts. -/
def center (h : TwoQuditOp 3) (z a b : V) :
    GS h 3 →ₗ[ℂ] (GS h 1 × GS h 1) :=
  (twice (cut h 1 z)).comp ((cut h 2 a).prod (cut h 2 b))

lemma forms (T : Table h z R S) (hu : FreeOut h z u) :
    LinearIndependent ℂ ![firstEval u R,firstEval u S,z] := by
  apply triple_of_cancel
  intro a b c he
  have aux (x : V) (hx : ev z x = 0) :
      a * (R ⬝ᵥ tensorVecQ u x) + b * (S ⬝ᵥ tensorVecQ u x) = 0 := by
    have hh := congrArg (ev x) he
    rw [map_add,map_add,map_smul,map_smul,map_smul,ev_comm x z,hx,smul_zero,add_zero,map_zero] at hh
    rw [dot_first,dot_first]
    exact hh
  obtain ⟨x,hx,rx,sx⟩ := T.binary_lift' hu 1 0
  obtain ⟨y,hy,ry,sy⟩ := T.binary_lift' hu 0 1
  have ha := aux x hx
  have hb := aux y hy
  rw [rx,sx,mul_one,mul_zero,add_zero] at ha
  rw [ry,sy,mul_one,mul_zero,zero_add] at hb
  rw [ha,hb,zero_smul,zero_smul,zero_add,zero_add] at he
  exact ⟨ha,hb,(smul_eq_zero.mp he).resolve_right T.sq.nz⟩

lemma center_ker (A : Square h z) {a b : V} (hi : LinearIndependent ℂ ![a,b,z]) :
    LinearMap.ker (center h z a b) = middle h 2 z := by
  apply le_antisymm
  · intro Φ hΦ
    have e := LinearMap.mem_ker.mp hΦ
    have ha : cut h 2 a Φ ∈ D h 2 z := LinearMap.mem_ker.mpr (congrArg Prod.fst e)
    have hb : cut h 2 b Φ ∈ D h 2 z := LinearMap.mem_ker.mpr (congrArg Prod.snd e)
    have hz := A.vanish.cut_D (n := 1) Φ
    let E : Frame := ⟨a,b,z,hi⟩
    apply (middle_iff Φ).mpr
    intro i
    obtain ⟨r,s,t,he⟩ := E.expansion (unitV i)
    rw [pieces_cut,he,cut_add,cut_add,QSkew.cut_smul,QSkew.cut_smul,QSkew.cut_smul]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ hb)) (Submodule.smul_mem _ _ hz)
  · intro Φ hΦ
    exact LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp (middle_cut hΦ a))
      (LinearMap.mem_ker.mp (middle_cut hΦ b)))

lemma center_rank (T : Table h z R S) (hs : SimpleOut h z) (hu : FreeOut h z u) :
    Module.finrank ℂ (LinearMap.range (center h z (firstEval u R) (firstEval u S))) = 4 := by
  have e := LinearMap.finrank_range_add_finrank_ker (center h z (firstEval u R) (firstEval u S))
  rw [center_ker T.sq (T.forms hu),T.middle_rank hs,T.sq.ten] at e
  exact Nat.add_right_cancel (show _ + 6 = 4+6 from e)

lemma paired_rank (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    Module.finrank ℂ (E × E) = 2 * Module.finrank ℂ E := by rw [Module.finrank_prod,two_mul]

lemma two_ker_dim (A : Square h z) :
    8 ≤ Module.finrank ℂ (LinearMap.ker (twice (cut h 1 z))) := by
  let f := twice (E := ↥(D h 2 z)) (F := GS h 2) (D h 2 z).subtype
  have hi : Function.Injective f :=
    fun _ _ he => Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have hl : LinearMap.range f ≤ LinearMap.ker (twice (cut h 1 z)) := by
    rintro _ ⟨⟨X,Y⟩,rfl⟩
    exact LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp X.property)
      (LinearMap.mem_ker.mp Y.property))
  have hh := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hi,paired_rank ↥(D h 2 z),A.D2] at hh
  exact hh

theorem full_simple (T : Table h z R S) (hs : SimpleOut h z) : Full h z R S := by
  obtain ⟨u,L⟩ := T.sq.base.last_source
  have hu := T.sq.last_binary L
  let a := firstEval u R
  let b := firstEval u S
  let f := twice (cut h 1 z)
  have hr : LinearMap.range (center h z a b) ≤ LinearMap.range f := by
    rintro _ ⟨Φ,rfl⟩
    exact ⟨(cut h 2 a Φ,cut h 2 b Φ),rfl⟩
  have he : LinearMap.range (center h z a b) = LinearMap.range f := by
    apply Submodule.eq_of_le_of_finrank_eq hr
    apply le_antisymm (Submodule.finrank_mono hr)
    have hd := LinearMap.finrank_range_add_finrank_ker f
    rw [double_rank,T.sq.g2] at hd
    have hk : 8 ≤ Module.finrank ℂ (LinearMap.ker f) := two_ker_dim T.sq
    have hh : Module.finrank ℂ (LinearMap.range (center h z a b)) = 4 :=
      T.center_rank hs (T.sq.last_free L)
    rw [hh]
    exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hk _).trans_eq hd :
      Module.finrank ℂ (LinearMap.range f) + 8 ≤ 4 + 8)
  apply top_unique
  rintro ⟨X,Y⟩ _
  obtain ⟨Φ,hΦ⟩ := (show f (X,Y) ∈ LinearMap.range (center h z a b) by
    rw [he]; exact LinearMap.mem_range_self _ _)
  have hh : f ((X,Y) - (cut h 2 a Φ,cut h 2 b Φ)) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hΦ.symm
  have hl := T.binary_rectangle hs
    (X := X - cut h 2 a Φ) (Y := Y - cut h 2 b Φ)
    (LinearMap.mem_ker.mpr (congrArg Prod.fst hh)) (LinearMap.mem_ker.mpr (congrArg Prod.snd hh))
  have hm : (cut h 2 a Φ,cut h 2 b Φ) ∈ output h 2 z R S := output_pair hu Φ R S
  exact (Submodule.sub_mem_iff_left _ hm).mp hl

end Table

theorem Square.simple_out (A : Square h z) (hs : SimpleOut h z) :
    Module.finrank ℂ (D h 4 z) = 8 ∧ SquareBounds h := by
  obtain ⟨R,S,T⟩ := A.table
  have he := T.full_simple hs
  exact ⟨T.full_iff.mp he,T.estimate he⟩

theorem Square.simple_in (A : Square h z) (hp : SimpleIn h z) : SquareBounds h :=
  (A.reverse.simple_out (simpleOut_rev.mpr hp)).2.reverse

end
end QR3
end PU2
