module

public import PU2.OneDUndecidableROM
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# An effective enumeration of the physical alphabet

Every address and role gets four digits of the current radix. Noncanonical
control states of passive sites stay in the alphabet and are banned on
bonds. This makes the dimension an elementary function of the input.
-/
namespace PU2.Sim
open Register
noncomputable section

/-- A fixed seven-symbol numbering. -/
def roles : Role ≃ Fin 7 :=
  Fintype.equivFinOfCardEq (by decide)

abbrev Raw := (Site × Fin 7) × (ℕ × ℕ) × (ℕ × ℕ)

def unpack (a : Raw) : Letter :=
  ⟨a.1.1,roles.symm a.1.2,⟨a.2.1.1,a.2.1.2⟩,⟨a.2.2.1,a.2.2.2⟩⟩

def packRaw (x : Letter) : Raw :=
  ((x.j,roles x.role),(x.z.d,x.z.p),(x.c.pc,x.c.acc))

@[simp] lemma unpack_pack (x : Letter) : unpack (packRaw x) = x := by
  simp [unpack,packRaw]

@[simp] lemma pack_unpack (a : Raw) : packRaw (unpack a) = a := by
  simp [unpack,packRaw]

def pairs (N : ℕ) : List (ℕ × ℕ) := (List.range N) ×ˢ (List.range N)

def enum (N : ℕ) : List Raw :=
  (Finset.univ.toList : List (Site × Fin 7)) ×ˢ ((pairs N) ×ˢ (pairs N))

def label (N i : ℕ) : Letter := unpack ((enum N).getD i default)

lemma mem_pairs {N : ℕ} {a : ℕ × ℕ} : a ∈ pairs N ↔ a.1 < N ∧ a.2 < N := by
  rcases a with ⟨i,j⟩
  simp [pairs]

lemma enum_mem {N : ℕ} {a : Raw} : a ∈ enum N ↔ (unpack a).Bounded N := by
  rcases a with ⟨i,j,k⟩
  simp [enum,mem_pairs,unpack,Letter.Bounded,Cell.Bounded,Control.Bounded]

lemma enum_length (N : ℕ) : (enum N).length = 448 * N^4 := by
  simp [enum,pairs,List.length_product,Fintype.card_prod,Site]
  ring

def Covers (N d : ℕ) (D : ℕ → Letter) : Prop :=
  ∀ x : Letter, x.Bounded N → ∃ i : Fin d, D i.val = x

lemma label_get (N : ℕ) (i : Fin (enum N).length) : label N i.val = unpack ((enum N).get i) := by
  simp [label,List.getD]

theorem complete_label (N : ℕ) : Covers N (enum N).length (label N) := by
  intro x hx
  have hm : packRaw x ∈ enum N := enum_mem.mpr (by simpa using hx)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i,by rw [label_get,hi,unpack_pack]⟩

lemma label_bound (N : ℕ) (i : Fin (enum N).length) : (label N i.val).Bounded N := by
  rw [label_get]
  exact enum_mem.mp (List.get_mem _ i)

lemma enum_nodup (N : ℕ) : (enum N).Nodup := by
  have h : (pairs N).Nodup := List.nodup_range.product List.nodup_range
  exact (Finset.nodup_toList _).product (h.product h)

lemma label_inj (N : ℕ) : Function.Injective (fun i : Fin (enum N).length => label N i.val) := by
  intro i j he
  simp only [label_get] at he
  exact (List.nodup_iff_injective_get.mp (enum_nodup N)) (by simpa using congrArg packRaw he)

/-- A direct primitive recursive product of lists. -/
lemma prim_product {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → List γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).product (g a)) := by
  have hh : Primrec (fun p : α × β => (g p.1).map (fun c => (p.2,c))) :=
    Primrec.list_map (hg.comp .fst) ((Primrec.snd.comp .fst).pair .snd).to₂
  exact (Primrec.list_flatMap hf hh.to₂).of_eq (fun _ => rfl)

lemma prim_pairs : Primrec pairs := prim_product Primrec.list_range Primrec.list_range

lemma prim_enum : Primrec enum :=
  prim_product (.const _) (prim_product prim_pairs prim_pairs)

lemma prim_raw : Primrec₂ (fun N i => (enum N).getD i default) :=
  ((Primrec.list_getD default).comp (prim_enum.comp .fst) .snd).to₂

namespace Family

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] (A : Family Q R)

def dimension (e : ℕ) := (enum (A.radix e)).length

lemma dimension_eq (e : ℕ) : A.dimension e = 448*(A.reserve+e)^4 :=
  enum_length _

lemma dim_ge (e : ℕ) : 448 ≤ A.dimension e := by
  rw [dimension,enum_length]
  have ht : 1 ≤ (A.radix e)^4 := Nat.one_le_pow _ _ (A.radix_pos e)
  omega

lemma dim_pos (e : ℕ) : 0 < A.dimension e :=
  lt_of_lt_of_le (by decide : 0 < 448) (A.dim_ge _)

lemma radix_prim : Primrec A.radix :=
  Primrec.nat_add.comp (.const A.reserve) .id

lemma dimension_prim : Primrec A.dimension :=
  Primrec.list_length.comp (prim_enum.comp A.radix_prim)

end Family
end
end PU2.Sim
