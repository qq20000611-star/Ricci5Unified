import Ricci5.KummerGradientDensity
import DifferentialGeometry.Analysis.Integration.Measure.Conformal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Canonical divergence of the metric gradient on the real four-manifold. -/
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

theorem densityLaplacian (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    {u : Resolved → ℝ} (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) (y : Resolved) :
    flatDivergence P (densityFlux P g (scalarDifferential P u)) y =
      ΔG g ⟨u,hu⟩ y * metricDensity P g y := by
  obtain ⟨α,F,hc,ha⟩ := active_distinguished_frame P y
  let V := densityFlux P g (scalarDifferential P u)
  have hv : SmoothFlux V := densityFlux_smooth P g (scalarDifferential_smooth P hu)
  let p := F.parameter.val
  let C := Complex.normSq F.index.areaCoefficient
  have cn : C ≠ 0 := fun h => area_nonzero F.index (by change 2 * C = 0; rw [h,mul_zero])
  have hy : y ∈ (chartAt ComplexPlane α).source := hc.symm ▸ F.in_source
  have e : extChartAt realModel α y = toR4 p := by
    change toR4 ((chartAt ComplexPlane α) y)=_; rw [hc,F.value]
  have germ (k : Fin 4) : chartVossWeylIntegrand g α u (indexEquiv k) ∘ toR4 =ᶠ[𝓝 p]
      fun x => C * fluxChart V F.index k x := by
    letI : Nonempty F.index.domain := ⟨F.parameter⟩
    have hs := F.chart.symm.continuousAt (frame_parameter_mem_target F)
    have am := (congrArg (fun z => z∈F.index.active P.S) (frame_inverse_parameter F)).mpr ha
    have active := (F.index.active_open P.S).mem_nhds am
    filter_upwards [F.index.domain_open.mem_nhds F.parameter.property,hs.preimage_mem_nhds active] with q hq ha'
    let w : F.index.domain := ⟨q,hq⟩
    let B := F.index.atParam w
    have hz : F.index.param w∈F.index.active P.S := by
      change F.chart.symm q∈F.index.active P.S at ha'
      rwa [show F.chart.symm q=F.index.param w from F.index.chart_symm_param w] at ha'
    exact densityFlux_integrand P g B hc hz hu k
  have num : (∑ i, partialDeriv i (chartVossWeylIntegrand g α u i) (toR4 p)) =
      C * chartDiv (fluxChart V F.index) p := by
    rw [←indexEquiv.sum_comp (fun i => partialDeriv i (chartVossWeylIntegrand g α u i) (toR4 p)),
      chartDiv,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [chart_partial_real,(germ k).fderiv_eq,fderiv_const_mul ((hv F k).differentiableAt (by simp)),
      realAxes_values,←tangentBasis_val]
    rfl
  rw [flatDivergence_spec P hv F,voss_weyl_laplacian_formula_of_closed g α hu hy,
    chartVossWeylLaplacian_def,e,num,metricDensity_chart P g F hc ha]
  change chartDiv (fluxChart V F.index) p =
    C * chartDiv (fluxChart V F.index) p / (metricDensity P g y * C) * metricDensity P g y
  have pos := (metricDensity_pos P g y).ne'
  field_simp

theorem metricDensity_conformal (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    (u : C^∞⟮realModel, Resolved; ℝ⟯) (y : Resolved) :
    metricDensity P (conformalMetric g u) y = Real.exp (2 * u y)^2 * metricDensity P g y := by
  unfold metricDensity
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ y (mem_chart_source ComplexPlane y),
    riemannianVolumeDensity_apply_of_mem_chart_source _ g y (mem_chart_source ComplexPlane y),
    chartDensity_conformalMetric,show Module.finrank ℝ R4 = 4 by simp [R4],sq,←Real.exp_add]
  norm_num
  rw [show 4 * u y = 2 * u y + 2 * u y by ring]
  ring

theorem conformal_dual (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    (u : C^∞⟮realModel, Resolved; ℝ⟯) (a : RealCovector) (y : Resolved) :
    densityFlux P (conformalMetric g u) a y =
      (Real.exp (2 * u y) * metricDensity P g y) • raisedCovector g a y := by
  have rel : Real.exp (2 * u y) • raisedCovector (conformalMetric g u) a y =
      raisedCovector g a y := by
    apply (metricFlatEquiv g y).injective
    ext v
    change g.inner y _ v = g.inner y _ v
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,←conformalMetric_inner,raisedCovector_pair,
      raisedCovector_pair]
  rw [densityFlux,cutFlux,metricDensity_conformal,←rel,smul_smul]
  congr 1
  ring

theorem conformal_flux_exists (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : SmoothRiemannianMetric realModel Resolved) :
    ∃ G : SmoothRiemannianMetric realModel Resolved,
      ∀ a : RealCovector, densityFlux M.atlas G a = M.dualFlux g a := by
  let P := M.atlas
  let r (y) := M.volumeFactor y / metricDensity P g y
  have hr : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ r :=
    (M.volumeFactor_smooth h).div₀ (metricDensity_smooth P g) fun y => (metricDensity_pos P g y).ne'
  have pos (y) : 0 < r y := div_pos (M.markedVolume_pos h y) (metricDensity_pos P g y)
  have hl : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y => Real.log (r y)) := by
    intro y
    have l : ContDiffAt ℝ ∞ Real.log (r y) := Real.contDiffAt_log.mpr (pos y).ne'
    exact l.contMDiffAt.comp y (hr y)
  let u : C^∞⟮realModel, Resolved; ℝ⟯ := ⟨fun y => (1/2:ℝ) * Real.log (r y),contMDiff_const.mul hl⟩
  refine ⟨conformalMetric g u,fun a => ?_⟩
  funext y
  have e : Real.exp (2 * u y) = r y := by
    change Real.exp (2 * (1/2 * Real.log (r y))) = _
    rw [←mul_assoc,show (2:ℝ) * (1/2) = 1 by norm_num,one_mul,Real.exp_log (pos y)]
  rw [conformal_dual,e,show r y * metricDensity M.atlas g y = M.volumeFactor y from
    div_mul_cancel₀ _ (metricDensity_pos P g y).ne']
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
