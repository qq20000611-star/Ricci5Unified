import Ricci5.KummerB4Models
import Ricci5.KummerB4SmoothBase

/-! # A uniform difference estimate for the tapered reference operator -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

namespace Base
variable (a : Frame (Space X) ι) (x y : Space X) (p : Base X)
theorem baseline_smooth :
    ContDiff ℝ 2 (fun z : Base X × Form (Space X) => baseline a x y z.1 z.2) := by
  simp only [baseline,evaluate,Shift.operator,modified_self,lie]
  fun_prop

theorem baseline_diff {P Q : Points I → Base X} {t t' : Points I → Form (Space X)}
    (e : Nearby d w P Q) (r : Nearby d w t t') :
    H d w (fun i => baseline a x y (P i) (t i) - baseline a x y (Q i) (t' i)) :=
  ((e.pair r).map (baseline_smooth a x y)).dist

end Base

end Ricci5.Kummer.Residual
