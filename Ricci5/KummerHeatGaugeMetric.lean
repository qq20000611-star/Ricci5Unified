import Ricci5.KummerHeatGaugeTime
import Ricci5.KummerB2RicciSymmetry

/-! # Componentwise Ricci evolution with the connection-trace gauge -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.HeatGauge

open LocalMetric LocalMetric.ShiftedSlice
open LocalMetric.ShiftedSlice.Bochner
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
variable {g : Space5 → MetricMatrix} {x : Space5} {p v : Space5} {i j k : Index5}

open Kummer.AxisHeat Parametrix HeatJet Ricci5.Bochner
local notation "N" => Ricci5.Bochner.inner
variable {a : Square}

open OrthogonalSlice Kummer.AxialGauge.Axis
variable {t : ℝ} {K G : ℝ → MetricMatrix}

theorem metric_eq (h : RegularAt g x) (k : K t = (g x)⁻¹) (c : G t = g x)
    (d : TimeDiff K t) (l : TimeDiff G t) (e : ∀ᶠ u in 𝓝 t, K u * G u = 1)
    (p : ∀ᶠ u in 𝓝 t, (G u).PosDef)
    (r : ∀ i j, speed K t i j = system g x i j) (i j : Index5) :
    deriv (fun u => G u i j) t - lieMetric g (W g) x i j = -2 * ricci g x i j := by
  have w := time_inverse d l e
  rw [k,c] at w
  have b : Symm (fun i j => speed G t i j - metricRate g x i j) := by
    intro i j
    change speed G t i j - metricRate g x i j = speed G t j i - metricRate g x j i
    simp only [metricRate,show speed G t i j = speed G t j i from speed_sym p i j,
      lie_symm h (W g) i j,ricci_symm h i j]
  change speed G t i j - _ = _
  rw [rate_of_system h w b r,metricRate]
  ring

end Ricci5.HeatGauge
