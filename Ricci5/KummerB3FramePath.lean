import Ricci5.KummerB3TwoPath

/-! # Matrix calculus on a compact family of local frames -/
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


namespace TwoForms

/-- The local metrics and their first two derivatives are jointly
continuous near the central fibre in each of finitely many frame patches. -/
structure FramePath (K : Type*) [TopologicalSpace K] where
  g : ℝ → K → Mat
  U : ℝ → K → Mat
  W : ℝ → K → Mat
  center : ∀ y, g 0 y = 1
  positive : ∀ᶠ s in 𝓝 0, ∀ y, (g s y).PosDef
  metric : ∀ᶠ s in 𝓝 0, ∀ y, HasDerivAt (fun t => g t y) (U s y) s
  accel : ∀ᶠ s in 𝓝 0, ∀ y, HasDerivAt (fun t => U t y) (W s y) s
  cg : ∀ᶠ s in 𝓝 0, ∀ y, ContinuousAt (Function.uncurry g) (s,y)
  cu : ∀ᶠ s in 𝓝 0, ∀ y, ContinuousAt (Function.uncurry U) (s,y)
  cw : ∀ᶠ s in 𝓝 0, ∀ y, ContinuousAt (Function.uncurry W) (s,y)

namespace FramePath
variable {K : Type*} [TopologicalSpace K] (p : FramePath K)

def B (t y) := (p.g t y)⁻¹
def R (t y) := Real.sqrt (p.g t y).det

theorem inverse :
    ∀ᶠ s in 𝓝 0, ∀ y, HasDerivAt (fun t => p.B t y) (dualD (p.B s y) (p.U s y)) s := by
  filter_upwards [eventually_eventually_nhds.mpr p.positive,p.metric] with s h d
  intro y
  have k := (h.self_of_nhds y).det_pos.ne'.isUnit
  apply dual_derivative (g:=fun t => p.g t y)
    (h.mono fun _ q => nonsing_inv_mul _ (q y).det_pos.ne'.isUnit) (d y)
  simp_rw [nonsing_inv_eq_ringInverse]
  exact (d y).differentiableAt.inverse ((isUnit_iff_isUnit_det _).mpr k)

theorem volume :
    ∀ᶠ s in 𝓝 0, ∀ y,
      HasDerivAt (fun t => p.R t y) ((p.B s y*p.U s y).trace*p.R s y/2) s := by
  filter_upwards [p.positive,p.metric] with s h d
  intro y
  apply (DifferentialGeometry.Integral.Measure.hasDerivAt_sqrt_det_eq_half_trace_inv_mul
    (fun t => p.g t y) (p.U s y) s (entry_derivative (d y)) (h y).det_pos).congr_deriv
  unfold B R
  ring

theorem cb : ∀ᶠ s in 𝓝 0, ∀ y, ContinuousAt (Function.uncurry p.B) (s,y) := by
  filter_upwards [p.positive,p.cg] with s h a
  intro y
  apply (continuousAt_matrix_inv (p.g s y) _).comp (f:=Function.uncurry p.g) (a y)
  rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext x; exact Ring.inverse_eq_inv _]
  exact continuousAt_inv₀ (h y).det_pos.ne'

theorem cr : ∀ᶠ s in 𝓝 0, ∀ y, ContinuousAt (Function.uncurry p.R) (s,y) := by
  have d := (continuous_id (X:=Mat)).matrix_det
  exact p.cg.mono fun _ h y => (d.continuousAt.comp (h y)).sqrt

end FramePath
end TwoForms
end Ricci5.Kummer.Projection.Tensor

