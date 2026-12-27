import Ricci5.KummerA2RestEquation

/-! # Realization of the spatial remainder jet as an absolutely convergent sum -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {r : Radius} {T a θ M B : ℝ} {F : Field} {w : Word}

theorem coherent_difference {u v : Family} (s : Converges B u w) (t : Converges B v w) :
    Converges B (u-v) w := fun z => (s z).sub (t z)

theorem total_difference {u v : Family} (s : Converges B u w) (t : Converges B v w) :
    total B (u-v) w = total B u w - total B v w := by
  funext z
  exact (s z).tsum_sub (t z)

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B)
include f d

theorem restSum (s : HasSpace w) (l : degree w ≤ 2) :
    Converges B (remainder r F) w :=
  coherent_difference (f.rough.spaceSum d s l) (f.rebuildSum d (by omega))

theorem rest_eq (s : HasSpace w) (l : degree w ≤ 2) :
    rest r B F w = total B (remainder r F) w := by
  rw [remainder,total_difference (f.rough.spaceSum d s l) (f.rebuildSum d (by omega))]
  rw [rest,Pi.sub_apply,rough_space _ _ s]
  rfl

theorem rest_empty : rest r B F [] = total B (remainder r F) [] := by
  rw [remainder,total_difference (f.rough.lowSum (w:=[]) d (by decide))
    (f.rebuildSum d (by decide))]
  rw [rest,Pi.sub_apply,rough_empty]
  rfl
end Weighted

end Ricci5.Kummer.AxisHeat
