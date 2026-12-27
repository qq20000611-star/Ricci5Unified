import Ricci5.KummerA1Differentiate

/-! # Scaled first derivatives as averages against cancelling kernels -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


variable [OpenD D]

theorem Sampling.scaled_dx (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (i : Ix) (j : z ∈ D) :
    u z * X i (avg u K F) z =
      unit (some i) 0 * avg u (X 0 K) F z -
      X i u 0 * (avg u (X 0 (K*sp 0)) F z + 2 * avg u (Dt (K*time)) F z) := by
  rw [s.avg_dx k f i j,←s.bySpace k f j,←s.bySpace k.sigma f j,←s.byTime k.time f j]
  ring

theorem Sampling.scaled_dt (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (j : z ∈ D) : (u z)^2 * Dt (avg u K F) z = avg u (Dt K) F z := by
  rw [s.avg_dt k f j,s.byTime k f j]

theorem Sampling.u_dt (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F) :
    EqOn (Dt (u*avg u K F)) (u*avg u K (Dt F)) D := by
  intro z j
  have g : Smooth D u := fun _ _ => s.smooth.contDiffAt
  rw [Dt,g.pmul (s.smoothAvg k f) _ j]
  simp [show pd none u = _ from s.toScale.dt,show pd none (avg u K F) z = _ from s.avg_dt k f j]

theorem Sampling.u_dx (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (i : Ix) (j : z ∈ D) :
    X i (u * avg u K F) z =
      X i u 0 * avg u K F z + (unit (some i) 0 * avg u (X 0 K) F z -
      X i u 0 * (avg u (X 0 (K*sp 0)) F z + 2 * avg u (Dt (K*time)) F z)) := by
  have g : Smooth D u := fun _ _ => s.smooth.contDiffAt
  rw [←s.scaled_dx k f i j,←s.space i z,X,g.pmul (s.smoothAvg k f) _ j]
  simp [mul_comm]

end Ricci5.Kummer.AxisChart
