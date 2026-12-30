module

public import PU2.QutritRank3Intersection

@[expose] public section


/-!
# The source and target equations

Each is a nonzero homogeneous cubic over the complex numbers.
Intersection with a line gives at most three distinct rays unless
the whole line is contained. A line already known to consist of
targets can be removed before counting the remaining targets.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open MvPolynomial Forms

variable {p : Pol}

def FinCase.basis (F : FinCase h) : Module.Basis (Fin 3) ℂ (rowSpaceQ h) :=
  Module.finBasisOfFinrankEq ℂ _ F.rank

def FinCase.matrix (F : FinCase h) : Matrix (Fin 3) (Fin 3) Pol :=
  Matrix.of fun i j => lin (colAt j (F.basis i).val)

def FinCase.sourceForm (F : FinCase h) : Pol := F.matrix.det

def FinCase.targetForm (F : FinCase h) : Pol := F.reverse.sourceForm

lemma FinCase.source_degree (F : FinCase h) : F.sourceForm.IsHomogeneous 3 := by
  have hm (i j : Fin 3) : (F.matrix i j).IsHomogeneous 1 := lin_degree _
  have ht (i j k a b c : Fin 3) :
      (F.matrix i a * F.matrix j b * F.matrix k c).IsHomogeneous 3 :=
    ((hm i a).mul (hm j b)).mul (hm k c)
  rw [sourceForm,Matrix.det_fin_three]
  exact (((((ht _ _ _ _ _ _).sub (ht _ _ _ _ _ _)).sub (ht _ _ _ _ _ _)).add
    (ht _ _ _ _ _ _)).add (ht _ _ _ _ _ _)).sub (ht _ _ _ _ _ _)

lemma FinCase.target_degree (F : FinCase h) : F.targetForm.IsHomogeneous 3 := F.reverse.source_degree

lemma FinCase.entry (F : FinCase h) (u : V) (i j : Fin 3) :
    (F.matrix.map (eval u)) i j = outgoing h u (F.basis i) j := by
  change eval u (lin (colAt j (F.basis i).val)) = _
  rw [eval_lin,ev_comm,col_eval]
  rfl

lemma FinCase.eval_out (F : FinCase h) (u v : V) (i : Fin 3) :
    ((F.matrix.map (eval u)) *ᵥ v) i = ev v (outgoing h u (F.basis i)) := by
  rw [ev_comm,Matrix.mulVec,dotProduct,ev_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [F.entry]

lemma FinCase.edge_matrix (F : FinCase h) (u v : V) :
    tensorVecQ u v ∈ opKerQ h ↔ (F.matrix.map (eval u)) *ᵥ v = 0 := by
  rw [edge_out]
  constructor
  · exact fun he => funext fun i => (F.eval_out u v i).trans (he _)
  · intro he M
    have hh (i) : ev v (outgoing h u (F.basis i)) = 0 :=
      (F.eval_out u v i).symm.trans (congrFun he i)
    rw [← F.basis.sum_repr M,map_sum,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,map_smul,hh,smul_zero]

theorem FinCase.source_iff (F : FinCase h) (u : V) :
    eval u F.sourceForm = 0 ↔ HasSucc h u := by
  rw [sourceForm,RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun v => and_congr_right fun _ => (F.edge_matrix u v).symm

theorem FinCase.target_iff (F : FinCase h) (u : V) :
    eval u F.targetForm = 0 ↔ HasPred h u := (F.reverse.source_iff u).trans (hasSucc_rev _ _)

lemma FinCase.source_ne (F : FinCase h) : F.sourceForm ≠ 0 := by
  obtain ⟨x,L⟩ := F.last_source
  obtain ⟨v,hv,he⟩ := L.source
  exact fun h₀ => L.terminal _ hv he ((F.source_iff v).mp (by rw [h₀,map_zero]))

lemma FinCase.target_ne (F : FinCase h) : F.targetForm ≠ 0 := F.reverse.source_ne

def SourcesOn (h : TwoQuditOp 3) (z : V) : Prop := ∀ v, ev z v = 0 → HasSucc h v
def TargetsOn (h : TwoQuditOp 3) (z : V) : Prop := ∀ v, ev z v = 0 → HasPred h v
def Mid (h : TwoQuditOp 3) (v : V) : Prop := HasSucc h v ∧ HasPred h v

lemma reversed_sources : SourcesOn (revOp h) z ↔ TargetsOn h z := by
  simp only [SourcesOn,TargetsOn,hasSucc_rev]

lemma reversed_targets : TargetsOn (revOp h) z ↔ SourcesOn h z := by
  simp only [SourcesOn,TargetsOn,hasPred_rev]

lemma FinCase.source_line (F : FinCase h) (hz : z ≠ 0) (hp : ¬ SourcesOn h z) :
    Bound (fun v => ev z v = 0 ∧ HasSucc h v) 3 := by
  rcases line_alternative F.source_degree F.source_ne (by decide) hz with he | he
  · exact he.mono fun v _ hv => ⟨(F.source_iff v).mpr hv.2,hv.1⟩
  exact (hp fun v hv => (F.source_iff v).mp (he v hv)).elim

lemma FinCase.target_line (F : FinCase h) (hz : z ≠ 0) (hp : ¬ TargetsOn h z) :
    Bound (fun v => ev z v = 0 ∧ HasPred h v) 3 :=
  (F.reverse.source_line hz (mt reversed_sources.mp hp)).mono
    fun _ _ hv => ⟨hv.1,(hasSucc_rev _ _).mpr hv.2⟩

lemma FinCase.source_few (F : FinCase h) (hz : z ≠ 0)
    (hf : Few fun v => ev z v = 0 ∧ HasSucc h v) :
    Bound (fun v => ev z v = 0 ∧ HasSucc h v) 3 := by
  apply F.source_line hz
  intro hs
  obtain ⟨u,hu,_,he⟩ := hf.avoid (plane_dim hz).ge
  have hh := LinearMap.mem_ker.mp hu
  exact he ⟨hh,hs _ hh⟩

lemma FinCase.target_not_all (_F : FinCase h) (hz : z ≠ 0)
    (hf : Few fun v => ev z v = 0 ∧ HasPred h v) : ¬ TargetsOn h z := by
  intro hs
  obtain ⟨u,hu,_,he⟩ := hf.avoid (plane_dim hz).ge
  have hh := LinearMap.mem_ker.mp hu
  exact he ⟨hh,hs _ hh⟩

theorem FinCase.source_factor (F : FinCase h) (hz : z ≠ 0) (he : SourcesOn h z) :
    ∃ q : Pol, q.IsHomogeneous 2 ∧ q ≠ 0 ∧ F.sourceForm = lin z * q := by
  obtain ⟨q,_,hq,hn,hf⟩ := linear_divides F.source_degree F.source_ne (by decide) hz
    (fun v hv => (F.source_iff _).mpr (he _ hv))
  exact ⟨q,hq,hn,hf⟩

theorem FinCase.target_factor (F : FinCase h) (hz : z ≠ 0) (he : TargetsOn h z) :
    ∃ q : Pol, q.IsHomogeneous 2 ∧ q ≠ 0 ∧ F.targetForm = lin z * q :=
  F.reverse.source_factor hz (reversed_sources.mpr he)


/-- If the target cubic contains a line, only two intersections
remain with any other line that is not itself entirely made of targets. -/
theorem FinCase.target_off (F : FinCase h) (hz : z ≠ 0) (hw : w ≠ 0)
    (ht : TargetsOn h z) (hn : ¬ TargetsOn h w) :
    Bound (fun v => ev w v = 0 ∧ HasPred h v ∧ ev z v ≠ 0) 2 := by
  obtain ⟨q,hq,hqn,he⟩ := F.target_factor hz ht
  rcases line_alternative hq hqn (by decide) hw with hh | hh
  · apply hh.mono
    rintro v _ ⟨hv,hv',h₀⟩
    have hf := (F.target_iff _).mpr hv'
    rw [he,map_mul,eval_lin] at hf
    exact ⟨(mul_eq_zero.mp hf).resolve_left h₀,hv⟩
  apply False.elim
  apply hn
  intro v hv
  rw [← F.target_iff,he,map_mul,hh v hv,mul_zero]

theorem FinCase.coprime (F : FinCase h) (hc : IsRelPrime F.sourceForm F.targetForm) :
    Bound (Mid h) 9 :=
  (intersection F.source_degree F.target_degree F.source_ne F.target_ne hc
    (by decide) (by decide)).mono fun v _ hv =>
      ⟨(F.source_iff v).mpr hv.1,(F.target_iff v).mpr hv.2⟩

lemma FinCase.no_containment (F : FinCase h) (hh : ∀ x, x ≠ 0 → HasPred h x → HasSucc h x) :
    False := by
  obtain ⟨u,hu,v,hv,he⟩ := F.source
  apply F.finite
  apply ff_of_closed_vertices {x | x ≠ 0 ∧ HasSucc h x}
    ⟨u,hu,v,hv,he⟩ (fun _ hx => hx.1)
  rintro x ⟨hx,y,hy,hxy⟩
  exact ⟨y,⟨hy,hh y hy ⟨x,hx,hxy⟩⟩,hxy⟩

lemma FinCase.forms_ne (F : FinCase h) (c : ℂ) : F.sourceForm ≠ c • F.targetForm := by
  intro he
  apply F.no_containment
  intro x _ hx
  rw [← F.source_iff,he,smul_eq_C_mul,map_mul,(F.target_iff _).mpr hx,mul_zero]

lemma path_mid {n : ℕ} (p : QBranch.Path h n) (i : Fin n) (hi : 0 < i.val)
    (hl : i.val+1 < n) : Mid h (p.v i) := by
  let j : Fin n := ⟨i.val-1,by omega⟩
  have hj : j.val+1 < n := by change i.val-1+1 < n; omega
  have hh : (⟨j.val+1,hj⟩ : Fin n) = i := Fin.ext (by change i.val-1+1 = i.val; omega)
  exact ⟨⟨_,p.nz _,p.edge i hl⟩,⟨_,p.nz j,hh ▸ p.edge j hj⟩⟩

lemma path_middle_bound (F : FinCase h) (H : Bound (Mid h) m) :
    NoPath h (m+3) := by
  intro p
  let q := p.window 1 (m+1) (by omega)
  have he := H.length (path_distinct q F.finite) (fun i => path_mid p
    ⟨1+i.val,by omega⟩ (by simp) (by simp; omega))
  omega

theorem FinCase.coprime_no_path (F : FinCase h) (hc : IsRelPrime F.sourceForm F.targetForm) :
    NoPath h 12 := path_middle_bound F (F.coprime hc)

end
end QR3
end PU2
