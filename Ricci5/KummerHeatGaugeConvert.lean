import Ricci5.KummerHeatGaugeTime
import Ricci5.KummerBochnerRational

/-! # Matching the two coordinate calculi for spatial and temporal derivatives -/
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

def eu : Space5 ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Ix => ℝ)).symm

@[simp] theorem eu_apply (x : Space5) (i : Ix) : eu x i = x i := rfl
@[simp] theorem eu_axis (i : Ix) : eu (Pi.single i 1) = e i := by
  ext j
  simp [e,Pi.single_apply]

def atTime (F : Field) (t : ℝ) (x : Space5) := F (t,eu x)

theorem eu_partial (d : DifferentiableAt ℝ F (t,eu x)) (i : Ix) :
    ∂₀ (atTime F t) i x = ds i F (t,eu x) := by
  have c : DifferentiableAt ℝ (slice F t) (eu x) :=
    d.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  change fderiv ℝ (slice F t ∘ eu) x (Pi.single i 1) = _
  rw [(c.hasFDerivAt.comp x eu.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (slice F t) (eu x) (eu (Pi.single i 1)) = _
  rw [eu_axis]; rfl

theorem eu_time (o : Interior T α D) (h : z ∈ D) :
    rate T F z = deriv (fun u => F (u,z.2)) z.1 := by
  have c : ContinuousAt (fun u : ℝ => (u,z.2)) z.1 := by fun_prop
  have w : Icc 0 T ∈ 𝓝 z.1 :=
    Filter.mem_of_superset (c (o.openSet.mem_nhds h)) fun _ r => o.slabSet r
  exact derivWithin_of_mem_nhds w

end Ricci5.HeatGauge
