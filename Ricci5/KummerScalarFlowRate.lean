import Ricci5.KummerScalarFlowSmooth
import Ricci5.KummerScalarFlowDiverge

/-! # Time derivative of the connection and spatial differentiation of a metric rate -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.ScalarFlow

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g f h : MetricField} {x : Space5} {i j k l a b : Index5}

open Motion
open LocalMetric.ShiftedSlice.Bochner
variable {u v : Family} {z y : Z} {t : ℝ}

def shift (u : Family) (t : ℝ) : Shift :=
  fun j x p k => clock (gamma u p j k) (t,x)

def timeField (u : Family) (t : ℝ) : MetricField :=
  fun x i j => clock (entry u i j) (t,x)

theorem clock_deriv {f : Z → ℝ} (d : ContDiffAt ℝ ∞ f z) :
    HasDerivAt (fun t => f (t,z.2)) (clock f z) z.1 := by
  have e : DifferentiableAt ℝ (fun t => (t,z.2)) z.1 := by fun_prop
  exact ((d.differentiableAt (by simp)).comp _ e).hasDerivAt

theorem clock_smooth {f : Z → ℝ} (d : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (clock f) z :=
  (delta_smooth d tau).congr_of_eventuallyEq ((regular_near d).mono fun _ h => clock_eq h)

theorem spatial_rate (s : ∀ i j, ContDiffAt ℝ ∞ (entry u i j) z) (a : Index5) :
    Vel (fun t => matD (u t) a z.2) (matD (timeField u z.1) a z.2) z.1 := by
  intro i j
  have e := clock_deriv (dx_smooth (s i j) a)
  rw [mixed (s i j)] at e
  exact e

theorem shift_deriv (s : Smooth u z) (a : Index5) :
    Vel (fun t => C₀ (u t) a z.2) (shift u z.1 a z.2) z.1 :=
  fun i j => clock_deriv (s.symbol i a j)

theorem shift_spatial (s : Smooth u z) (i a : Index5) :
    Vel (fun t => matD (C₀ (u t) a) i z.2) (matD (shift u z.1 a) i z.2) z.1 :=
  spatial_rate (u:=fun t => C₀ (u t) a) (fun k l => s.symbol k a l) i

theorem shift_smooth (s : Smooth u z) (a : Index5) : EntryDiff (shift u z.1 a) z.2 := by
  have e : DifferentiableAt ℝ (fun x => (z.1,x)) z.2 := by fun_prop
  exact fun k l => ((clock_smooth (s.symbol k a l)).differentiableAt (by simp)).comp z.2 e

theorem rate (s : Solution u z) :
    Vel (fun t => u t z.2) ((-2:ℝ) • ricciMatrix (u z.1) z.2) z.1 := s.equation

theorem actual (s : ∀ᶠ y in 𝓝 z, Solution u y) :
    timeField u z.1 =ᶠ[𝓝 z.2] fun x => (-2:ℝ) • ricciMatrix (u z.1) x := by
  have e : ContinuousAt (fun x => (z.1,x)) z.2 := by fun_prop
  filter_upwards [e.eventually s] with x r
  exact Matrix.ext fun i j => (r.equation i j).deriv

theorem regular (s : ∀ᶠ y in 𝓝 z, Solution u y) : Strong (u z.1) z.2 :=
  strong (s.mono fun _ h => ⟨h.positive,h.smooth⟩)

end Ricci5.ScalarFlow
