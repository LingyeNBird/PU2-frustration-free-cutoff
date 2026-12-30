module

public import PU2.Qutrit2DRecord18Square
public import PU2.Qutrit2DRecord18Stage18

@[expose] public section


/-!
# A genuinely two-dimensional open qutrit cutoff of at least 18

The certificate consists of implications between two overlapping strip
windows at each width. The final parameter space has no coordinates.
-/
namespace PU2

open scoped ComplexOrder

namespace Record18

lemma controlled : Blocks 8 32 p2.out (reverseBase p2) 16 := by
  apply step_blocks (valid_full verify3)
  apply step_blocks (valid_full verify4)
  apply step_blocks (valid_full verify5)
  apply step_blocks (valid_full verify6)
  apply step_blocks (valid_full verify7)
  apply step_blocks (valid_full verify8)
  apply step_blocks (valid_full verify9)
  apply step_blocks (valid_full verify10)
  apply step_blocks (valid_full verify11)
  apply step_blocks (valid_full verify12)
  apply step_blocks (valid_full verify13)
  apply step_blocks (valid_full verify14)
  apply step_blocks (valid_full verify15)
  apply step_blocks (valid_full verify16)
  apply step_blocks (valid_full verify17)
  apply step_blocks (valid_full verify18)
  exact end_blocks _ _ _ _

theorem no_square18 : ¬ IsFF2DOpenQ hH hV 18 :=
  lift_square fun _ h => strip_zero h (valid_full verify2) controlled

end Record18

/-- The two nonzero interactions have ranks two and one. Each permits every
open length separately, yet together they fail first on the 18 by 18 square. -/
theorem qutrit_2d_open_cutoff_ge_18_genuinely_2d :
    ∃ hH hV : TwoQuditOp 3, hH.PosSemidef ∧ hV.PosSemidef ∧ hH ≠ 0 ∧ hV ≠ 0 ∧
      Module.finrank ℂ (rowSpaceQ hH) = 2 ∧ Module.finrank ℂ (rowSpaceQ hV) = 1 ∧
      (∀ L, IsFF1DOpenQ hH L) ∧ (∀ L, IsFF1DOpenQ hV L) ∧
      IsFF2DOpenQ hH hV 17 ∧ ¬ IsFF2DOpenQ hH hV 18 :=
  ⟨Record18.hH, Record18.hV, Record18.hH_psd, Record18.hV_psd, Record18.hH_ne,
   Record18.hV_ne, Record18.rankH, Record18.rankV, Record18.horizontal_all,
   Record18.vertical_all, Record18.square17, Record18.no_square18⟩

end PU2
