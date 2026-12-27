import Ricci5.KummerHeatGaugeEquation
import Ricci5.KummerHeatGaugeMetric

/-! # Classical Ricci–DeTurck evolution for the heat-gauge metric -/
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

open AtlasHeat hiding Square
open Upgrade Bootstrap
variable {F : Field} {D : Set Y} {α T t : ℝ} {m : Ix → Ix → Field} {z : Y}

namespace Classical
variable (r : Classical T α m D)
include r

open OrthogonalSlice

theorem deturck (h : (t,eu x) ∈ D) (i j : Ix) :
    deriv (fun u => field m u x i j) t -
      lieMetric (field m t) (W (field m t)) x i j = -2 * ricci (field m t) x i j := by
  have c : ContinuousAt (fun u : ℝ => (u,eu x)) t := by fun_prop
  have w := c.eventually (r.domain.openSet.mem_nhds h)
  have e := r.timeD h
  exact metric_eq (r.regular h) (r.inverse h).symm rfl e.1 e.2
    (w.mono fun u q => mul_nonsing_inv _ (r.pos q).det_pos.ne'.isUnit)
    (w.mono fun u q => (r.pos q).inv) (r.speed_eq h) i j

end Classical

end Ricci5.HeatGauge
