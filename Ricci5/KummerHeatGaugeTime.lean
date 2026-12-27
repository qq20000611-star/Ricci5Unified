import Ricci5.KummerHeatGaugeResidual

/-! # Time derivative of the cometric and its inverse -/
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

variable {t : ℝ} {L B : MetricMatrix} {K G : ℝ → MetricMatrix}

def speed (K : ℝ → MetricMatrix) (t : ℝ) : MetricMatrix :=
  fun i j => deriv (fun u => K u i j) t

def TimeDiff (K : ℝ → MetricMatrix) (t : ℝ) :=
  ∀ i j, DifferentiableAt ℝ (fun u => K u i j) t

theorem speed_sym (h : ∀ᶠ u in 𝓝 t, (G u).PosDef) : Symm (fun i j => speed G t i j) := by
  intro i j
  have r : (fun u => G u i j) =ᶠ[𝓝 t] fun u => G u j i := h.mono fun _ a => real_metric_symm a i j
  exact r.deriv_eq

theorem time_inverse (a : TimeDiff K t) (b : TimeDiff G t)
    (e : ∀ᶠ u in 𝓝 t, K u * G u = 1) :
    speed K t * G t + K t * speed G t = 0 := by
  ext i j
  have r : HasDerivAt (fun u => (K u * G u) i j)
      ((speed K t * G t + K t * speed G t) i j) t := by
    simp only [Matrix.add_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun l _ => (a i l).hasDerivAt.fun_mul (b l j).hasDerivAt
  exact r.unique ((hasDerivAt_const t ((1 : MetricMatrix) i j)).congr_of_eventuallyEq
    (e.mono fun _ h => congrArg (fun U : MetricMatrix => U i j) h))

end Ricci5.HeatGauge
