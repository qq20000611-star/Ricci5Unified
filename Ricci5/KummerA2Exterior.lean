import Ricci5.KummerA2WeightedPairs
import Ricci5.KummerA2Rough

/-! # The annular forcing has a global Hölder extension by zero on the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def exteriorCost (r : Radius) (s : Collar) (a θ : ℝ) :=
  pairCost s a θ + 2 * (wall s a θ * r.R^(1+θ)) + pairCost s a θ * (r.R+1)^(1+θ-a)

variable {r : Radius} {s : Collar} {T a θ M : ℝ} {F : Field}

theorem pair_le_exterior (r s a θ) : pairCost s a θ ≤ exteriorCost r s a θ := by
  have p := pairCost_pos s a θ
  have w := wall_pos s a θ
  have d := r.pos
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem exterior_pos (r s a θ) : 0 < exteriorCost r s a θ :=
  (pairCost_pos _ _ _).trans_le (pair_le_exterior _ _ _ _)

theorem exterior_room (r : Radius) (s a θ) :
    2 * (wall s a θ * r.R^(1+θ)) ≤ exteriorCost r s a θ := by
  have p := pairCost_pos s a θ
  have d := r.pos
  exact (le_add_of_nonneg_left p.le).trans (le_add_of_nonneg_right (by positivity))

namespace Tail
variable (f : Tail r s T a θ M F)
include f

theorem globalSup : Bdd (slab T) F (wall s a θ * r.R^(1+θ) * M) := by
  intro z t
  rw [mul_right_comm]
  exact (f.center t).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (r.nn _) (r.bound _) f.exp.source.le)
    (mul_nonneg (wall_pos _ _ _).le f.nn))

theorem globalOsc : Osc (slab T) F a (exteriorCost r s a θ*M) := by
  intro z x y t h d j
  have p := pairCost_pos s a θ
  have w := wall_pos s a θ
  have m := f.nn
  have b := r.pos
  have u := exterior_pos r s a θ
  rcases le_total h 1 with c|c
  · apply (f.pair x t d j).trans
    rw [mul_right_comm (pairCost s a θ)]
    have l := Real.rpow_le_rpow (add_nonneg (r.nn _) d.le)
      (add_le_add (r.bound z.2) c) f.exp.weight.le
    have g : pairCost s a θ * (r.R+1)^(1+θ-a) ≤ exteriorCost r s a θ :=
      le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left l p.le).trans g) m) (by positivity)
  apply (abs_sub _ _).trans
  apply (add_le_add (f.globalSup y t) (f.globalSup z x)).trans
  rw [←two_mul,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (exterior_room r s a θ) m).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow c f.exp.pos.le))

theorem rough : Rough T a (exteriorCost r s a θ*M) (extend T F) := by
  have m := f.nn
  have w := wall_pos s a θ
  have b := r.pos
  have u := exterior_pos r s a θ
  apply extend_rough f.exp.alpha (by positivity) _ f.globalOsc
  apply f.globalSup.mono
  exact mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
      (exterior_room r s a θ)) m
end Tail

end Ricci5.Kummer.AxisHeat
