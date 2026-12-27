import Ricci5.AdaptedCap
import Ricci5.ChartCalculus

/-! # A moving fibre plane in an arbitrary family of local charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry
open scoped ContDiff Matrix
variable {T : ℝ} {A G : ℝ → MetricField} {x : ℝ → Space5} {a : ℝ → ℝ}

def core (A : ℝ → MetricField) (x : ℝ → Space5) (a : ℝ → ℝ) (t : ℝ) :=
  radialPull (a t) (rawFibre (A t) (x t) (a t))

def ShapeSmall (T : ℝ) (A : ℝ → MetricField) (x : ℝ → Space5) (a : ℝ → ℝ) : Prop :=
  Tendsto (fun t => a t * (second (A t) (x t)).uu) (𝓝[<] T) (𝓝 0) ∧
  Tendsto (fun t => a t * (second (A t) (x t)).vv) (𝓝[<] T) (𝓝 0) ∧
  Tendsto (fun t => a t * (second (A t) (x t)).uv) (𝓝[<] T) (𝓝 0)

structure Probe (T : ℝ) (A : ℝ → MetricField) (x : ℝ → Space5) (a : ℝ → ℝ) : Prop where
  positive : ∀ᶠ t in 𝓝[<] T, 0 < a t
  shrink : Tendsto a (𝓝[<] T) (𝓝 0)
  shape : ShapeSmall T A x a
  model : MetricTwoJetLimit (𝓝[<] T) (fun _ => samplePoint 1) (samplePoint 1)
    (fun t y => ((a t)^2)⁻¹ • core A x a t y) (metric 1)

theorem Probe.limit (b : Probe T A x a) :
    Tendsto (fun t => a t ^ 2 * coordinateSectional (core A x a t) (samplePoint 1) 0 1)
      (𝓝[<] T) (𝓝 (-(1/32) : ℝ)) := by
  have hs := sample_mem (a := 1) (by norm_num)
  have hg := metric_posDef (by norm_num : (0:ℝ)<1) hs
  have hp := radial_gram_pos (by norm_num : (0:ℝ)<1) hs
  have hlim := b.model.sectional hg.det_pos.ne' 0 1 hp.ne'
  rw [unit_radial_sectional] at hlim
  apply hlim.congr'
  filter_upwards [b.positive] with t ha
  rw [sectional_scale (core A x a t) (inv_ne_zero (pow_ne_zero _ ha.ne')),
    div_inv_eq_mul, mul_comm]

/-- The original metric may have only one derivative across the slices.
Only the induced germ and three second-form entries need to agree. -/
structure Matches (A G : MetricField) (x : Space5) : Prop where
  regular : RegularAt G x
  induced : LocalMetric.induced A (x 0) =ᶠ[𝓝 (tailCov x)] LocalMetric.induced G (x 0)
  second : AdaptedGeometry.second A x = AdaptedGeometry.second G x

end Ricci5.Intrinsic
