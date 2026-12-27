import Ricci5.KummerB3MetricFrames
import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative

/-! # Lifting ordinary smooth metric data to the path used in the Hodge proof -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator


/-- Only the pointwise action of the two multiplication operators
is specified. The inverse-matrix, volume and operator differentiability
conditions of MetricPath are derived below. -/
structure MetricData (K : Type*) [TopologicalSpace K] (F : FormSpace μ H) where
  g : ℝ → X → Mat
  U : ℝ → X → Mat
  W : X → Mat
  G : ℝ → End H
  C : ℝ → End H
  center : ∀ x, g 0 x = 1
  positive : ∀ᶠ s in 𝓝 0, ∀ x, (g s x).PosDef
  metric : ∀ᶠ s in 𝓝 0, ∀ x, HasDerivAt (fun t => g t x) (U s x) s
  accel : ∀ x, HasDerivAt (fun s => U s x) (W x) 0
  frames : ∀ᶠ s in 𝓝 0, Nonempty (MetricFrames K X (fun t x => (g t x)⁻¹) U
    (fun t x => Real.sqrt (g t x).det) s)
  density : ∀ᶠ s in 𝓝 0, ∀ h, F.val (G s h) =ᵐ[μ] fun x =>
    change (g s x)⁻¹ (Real.sqrt (g s x).det) (F.val h x)
  slots : ∀ᶠ s in 𝓝 0, F.Acts (C s) (fun x => U s x*(g s x)⁻¹)

namespace MetricData
variable {K : Type*} [TopologicalSpace K] {F : FormSpace μ H} (q : MetricData K F)

theorem symmetric : ∀ᶠ s in 𝓝 0, ∀ x, (q.U s x)ᵀ = q.U s x := by
  filter_upwards [eventually_eventually_nhds.mpr q.positive,q.metric] with s h e
  intro x
  ext i j
  have p : (fun t => q.g t x i j) =ᶠ[𝓝 s] fun t => q.g t x j i :=
    h.mono fun t a => congrFun (congrFun (isHermitian_iff_isSymm.mp (a x).isHermitian) j) i
  exact ((entry_derivative (e x) j i).congr_of_eventuallyEq p).unique
    (entry_derivative (e x) i j)

def path [CompleteSpace H] [CompactSpace K] : MetricPath F where
  g := q.g
  b t x := (q.g t x)⁻¹
  r t x := Real.sqrt (q.g t x).det
  U := q.U
  W := q.W
  G := q.G
  C := q.C
  unit x := by rw [q.center,inv_one]
  base x := by rw [q.center,det_one,Real.sqrt_one]
  inv := q.positive.mono fun _ p x => nonsing_inv_mul _ (p x).det_pos.ne'.isUnit
  sym := (q.positive.and q.symmetric).mono fun _ h x =>
    ⟨isHermitian_iff_isSymm.mp (h.1 x).inv.isHermitian,h.2 x⟩
  metric := q.metric
  smooth := by
    filter_upwards [q.positive,q.metric] with s h d
    intro x
    simp_rw [nonsing_inv_eq_ringInverse]
    exact (d x).differentiableAt.inverse ((isUnit_iff_isUnit_det _).mpr (h x).det_pos.ne'.isUnit)
  volume := by
    filter_upwards [q.positive,q.metric] with s h d
    intro x
    apply (DifferentialGeometry.Integral.Measure.hasDerivAt_sqrt_det_eq_half_trace_inv_mul
      (fun t => q.g t x) (q.U s x) s (entry_derivative (d x)) (h x).det_pos).congr_deriv
    ring
  accel := q.accel
  density := q.density
  slots := q.slots
  dG := (q.frames.and (eventually_eventually_nhds.mpr q.density)).mono fun _ h =>
    h.1.some.dG F h.2
  dC := q.frames.self_of_nhds.some.dC F q.slots

end MetricData

end Ricci5.Kummer.Projection.Tensor

