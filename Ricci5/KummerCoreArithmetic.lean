import Ricci5.KummerFlatShape

/-! Arithmetic bounds on the injectivity neighborhood, independent of a
particular lattice basis. -/
noncomputable section
namespace Ricci5.Kummer

variable [flatShapeData : FlatShape]

theorem core_sq_pos : 0 < coreRadius^2 := sq_pos_of_pos coreRadius_pos

theorem core_sq_le : coreRadius^2 ≤ (1/16 : ℝ)^2 :=
  pow_le_pow_left₀ coreRadius_pos.le coreRadius_le 2

theorem core_three_quarters : (3*coreRadius/4)^2 < coreRadius^2 := by
  nlinarith only [core_sq_pos]

/-- Discharge arithmetic involving the two chart cutoffs. -/
macro "core_bound" : tactic =>
  `(tactic| (have hk := Ricci5.Kummer.coreRadius_pos
             norm_num [Ricci5.Kummer.gateRadius] <;>
               first | positivity | linarith only [hk, Ricci5.Kummer.coreRadius_le,
                 Ricci5.Kummer.core_sq_pos, Ricci5.Kummer.core_sq_le]))

end Ricci5.Kummer
