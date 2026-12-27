import Ricci5.KummerMotionBox
import Ricci5.KummerMotionTrace

/-! # Compatibility of heat changes of charts with the time direction -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

structure HeatChange (P : Map) (g h : Family) (z : Z) : Prop where
  smooth : ContDiffAt ℝ ∞ P z
  metric : MetricChangeAt (g z.1) (h z.1) (sl P z.1) z.2
  heat : ∀ i, clock (fun y => P y i) z = lap (g z.1) (fun x => P (z.1,x) i) z.2

variable {P B : Map}

theorem Follows.transport (a : Follows F g z) (hP : HeatChange P g h (move F z)) :
    Follows (P ∘ move F) h z := by
  intro i
  have u := advect ((contDiffAt_pi.mp hP.smooth i).differentiableAt (by simp)) a
  rw [hP.heat] at u
  exact u.congr_deriv (trace_rule hP.metric i)

theorem Follows.tangent (a : Follows F g z) :
    HasDerivAt (fun s => move F (s,z.2)) (1, (fun v : Z => -W (g v.1) v.2) (move F z)) z.1 := by
  have e : HasDerivAt (fun s => F (s,z.2)) ((fun v : Z => -W (g v.1) v.2) (move F z)) z.1 := hasDerivAt_pi.mpr a
  exact (hasDerivAt_id' _).prodMk e

theorem Pair.inverse_tangent (r : Pair F G) (a : Follows F g (move G y)) :
    fderiv ℝ G y (1,(fun v : Z => -W (g v.1) v.2) y) = 0 := by
  have t := a.tangent
  rw [r.inverse_right] at t
  have u : HasDerivAt (fun s => G (move F (s,(move G y).2))) (fderiv ℝ G y (1,(fun v : Z => -W (g v.1) v.2) y)) y.1 := by
    have d : HasFDerivAt G (fderiv ℝ G y) (move F ((move G y).1,(move G y).2)) := by
      rw [Prod.mk.eta,r.inverse_right]
      exact (r.inverse.differentiable (by simp) _).hasFDerivAt
    exact d.comp_hasDerivAt _ t
  simp only [r.left] at u
  exact u.unique (hasDerivAt_const _ _)

def StationaryAt (P : Map) (z : Z) := HasDerivAt (fun s => P (s,z.2)) 0 z.1

theorem Pair.stationary (r : Pair B G) (a : Follows F g z)
    (b : Follows B h (move G (move P (move F z)))) (e : HeatChange P g h (move F z)) :
    StationaryAt (G ∘ move (P ∘ move F)) z := by
  have d := a.transport e
  have c := (r.inverse.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z.1 d.tangent
  exact c.congr_deriv (r.inverse_tangent b)

end Ricci5.Motion
