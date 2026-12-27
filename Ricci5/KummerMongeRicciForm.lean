import Ricci5.KummerMongeEllipticity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The canonical density of a positive twice differentiable potential
solving the exact volume equation has locally constant logarithm. Hence
its Chern–Ricci potential has zero exterior complex Hessian, without
taking any third derivative of the original Kähler potential. -/
noncomputable section
open Set Filter Topology Function
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity RealGeometry RadialHodge

def chartLogDensity (P : BackgroundScale) (v : Resolved → ℝ) (i : ChartIndex) [Nonempty i.domain] (x : C2) :=
  Real.log (leviJet (secondJet (chartTotal P v i) x)).determinant

theorem chart_log_density_constant (P : BackgroundScale) {v : Resolved → ℝ} {m : ℝ}
    (sm : ∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (eqn : ∀ y, mongeDensity P v 1 y=m*(P.relativeDensity y)⁻¹)
    (i : ChartIndex) [Nonempty i.domain] (p : i.domain) (ha : i.param p∈i.active P.S) :
    chartLogDensity P v i =ᶠ[𝓝 p.val] fun _ => Real.log (m*Complex.normSq i.areaCoefficient) := by
  have ht : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
  have hy : i.chart.symm p.val∈i.active P.S := by rw [i.chart_symm_param]; exact ha
  have near := (i.chart.symm.continuousAt ht).preimage_mem_nhds ((i.active_open P.S).mem_nhds hy)
  filter_upwards [i.domain_open.mem_nhds p.property,near] with x hx hy
  let q : i.domain := ⟨x,hx⟩
  change i.chart.symm q.val∈i.active P.S at hy
  rw [i.chart_symm_param q] at hy
  exact congrArg Real.log (chartTotal_determinant P sm eqn i q hy)

theorem chart_ricci_form_zero (P : BackgroundScale) {v : Resolved → ℝ} {m : ℝ}
    (sm : ∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (eqn : ∀ y, mongeDensity P v 1 y=m*(P.relativeDensity y)⁻¹)
    (i : ChartIndex) [Nonempty i.domain] (p : i.domain) (ha : i.param p∈i.active P.S) (u w : C2) :
    dOne (dc (chartLogDensity P v i)) p.val ![u,w]=0 := by
  have c := chart_log_density_constant P sm eqn i p ha
  have s : ContDiffAt ℝ 2 (chartLogDensity P v i) p.val := contDiffAt_const.congr_of_eventuallyEq c
  have jet := (c.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
  rw [ddc_at_two s,jet]
  simp

end Ricci5.Kummer.Forms
