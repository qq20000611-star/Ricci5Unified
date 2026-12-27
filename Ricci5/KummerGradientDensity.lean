import Ricci5.KummerExactGauge
import Ricci5.KummerMetricDivergence
import Ricci5.KummerActualDensityRatio

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compare the canonical flux of a scalar gradient to the Voss--Weyl integrand. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open RealCoordinates
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure

def metricDensity (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    (y : Resolved) := P.relativeDensity y * riemannianVolumeDensity (smoothMetric P) g y

theorem metricDensity_pos (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    (y : Resolved) : 0 < metricDensity P g y :=
  mul_pos (P.relativeDensity_positive y) (riemannianVolumeDensity_pos _ _ y)

theorem metricDensity_smooth (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved) :
    ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (metricDensity P g) :=
  (RealGeometry.density_smooth P).mul (riemannianVolumeDensity_contMDiff _ _)

theorem metricDensity_chart (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    {α y : Resolved} (F : SurfaceFrame y) (hc : chartAt ComplexPlane α = F.chart)
    (ha : y ∈ F.index.active P.S) :
    chartDensity g α y = metricDensity P g y * Complex.normSq F.index.areaCoefficient := by
  have hy : y ∈ (chartAt ComplexPlane α).source := hc.symm ▸ F.in_source
  have dp := P.determinant_relative_to_area F.index F.parameter (F.at_point.symm ▸ ha)
  rw [F.at_point] at dp
  have pos := chartDensity_pos (smoothMetric P) α hy
  rw [metricDensity,riemannianVolumeDensity_apply_of_mem_chart_source _ _ α hy,
    mul_right_comm,←dp,←active_volume_density P F hc ha,mul_div_cancel₀ _ pos.ne']

theorem differential_mfderiv (P : BackgroundScale) {u : Resolved → ℝ}
    (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) (y : Resolved) :
    scalarDifferential P u y = mfderiv realModel 𝓘(ℝ,ℝ) u y := by
  let F := P.frame y
  have he : inCoordinates F u ∘ F.chart =ᶠ[𝓝 y] u := by
    filter_upwards [F.chart.open_source.mem_nhds F.in_source] with z hz
    simp [inCoordinates,F.chart.left_inv hz]
  have h₁ := ((realChart_smooth F).contMDiffAt
    (F.chart.open_source.mem_nhds F.in_source)).mdifferentiableAt (by simp)
  have h₂ := (smooth_inCoordinates hu F).differentiableAt (by simp)
  rw [←F.value] at h₂
  have hh := he.mfderiv_eq (I:=realModel) (I':=𝓘(ℝ,ℝ))
  rw [mfderiv_comp y h₂.mdifferentiableAt h₁,mfderiv_eq_fderiv] at hh
  apply ContinuousLinearMap.ext
  intro v
  have ev := congrArg (fun D : TangentSpace realModel y →L[ℝ] ℝ => D v) hh
  change fderiv ℝ (inCoordinates F u) (F.chart y) (realFrame F v) = mfderiv realModel 𝓘(ℝ,ℝ) u y v at ev
  rw [F.value] at ev
  exact ev

theorem raised_differential (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    {u : Resolved → ℝ} (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) (y : Resolved) :
    raisedCovector g (scalarDifferential P u) y = gradFun g u y := by
  apply (metricFlatEquiv g y).injective
  ext v
  change g.inner y _ v = g.inner y _ v
  rw [raisedCovector_pair,differential_mfderiv P hu,inner_gradFun]
  rfl

theorem grad_coordinate (g : SmoothRiemannianMetric realModel Resolved)
    {α y : Resolved} (F : SurfaceFrame y) (hc : chartAt ComplexPlane α = F.chart)
    {u : Resolved → ℝ} (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) (k : Fin 4) :
    tangentBasis.repr (realFrame F (gradFun g u y)) k =
      gradChartCoeff g α u (indexEquiv k) y := by
  have hy : y ∈ (chartAt ComplexPlane α).source := hc.symm ▸ F.in_source
  have hx : y ∈ (trivializationAt R4 (TangentSpace realModel (M:=Resolved)) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]; exact hy
  have ht : extChartAt realModel α y ∈ interior (extChartAt realModel α).target := by
    rw [(isOpen_extChartAt_target α).interior_eq]
    apply (extChartAt realModel α).map_source
    rw [extChartAt_source_eq_chartAt_source]; exact hy
  rw [←gradChartLocal_eq_gradFun g α (hu.mdifferentiable (by simp) y) hx ht,gradChartLocal,
    ←indexEquiv.sum_comp (fun i => gradChartCoeff g α u i y •
      chartBasisVecFiber (I:=realModel) α i y)]
  simp only [map_sum,map_smul,model_chart_components F hc,←tangentBasis_val,
    Module.Basis.repr_self,Finsupp.coe_finsetSum,Finset.sum_apply]
  simp [Finsupp.single_apply]

def densityFlux (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    (a : RealCovector) := cutFlux (raisedCovector g a) (metricDensity P g)

theorem densityFlux_smooth (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) : SmoothFlux (densityFlux P g a) :=
  cutFlux_smooth (smoothFlux_of_section (smooth_raised_total g ha)) (metricDensity_smooth P g)

theorem densityFlux_integrand (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    {α y : Resolved} (F : SurfaceFrame y) (hc : chartAt ComplexPlane α = F.chart)
    (ha : y ∈ F.index.active P.S) {u : Resolved → ℝ} (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u)
    (k : Fin 4) :
    chartVossWeylIntegrand g α u (indexEquiv k) (toR4 F.parameter.val) =
      Complex.normSq F.index.areaCoefficient *
      fluxChart (densityFlux P g (scalarDifferential P u)) F.index k F.parameter.val := by
  have ep : (extChartAt realModel α).symm (toR4 F.parameter.val) = y :=
    (extended_inverse F hc _).trans (frame_inverse_parameter F)
  have e : extChartAt realModel α y = toR4 F.parameter.val := by
    change toR4 ((chartAt ComplexPlane α) y) = _
    rw [hc,F.value]
  rw [flux_eval,densityFlux,cutFlux,raised_differential P g hu,map_smul,map_smul,
    Finsupp.smul_apply,smul_eq_mul,grad_coordinate g F hc hu]
  simp only [chartVossWeylIntegrand_def,gradChartCoeffOnE_def,chartInvGramOnE_def,
    chartDensityOnE,ep,gradChartCoeff_def,e,metricDensity_chart P g F hc ha]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
