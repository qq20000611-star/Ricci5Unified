import Ricci5.KummerGramCoefficients
import Ricci5.KummerRealFlux
import Ricci5.KummerScalarCoordinates
import Ricci5.KummerDistinguishedFrames

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Voss--Weyl for the actual smooth Riemannian metric, in the same
holomorphic Kummer coordinates as the scalar determinant equation. -/
noncomputable section
open Bundle Manifold Set Function Filter Topology
open scoped Manifold ContDiff Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric MetricRigidity RadialHodge
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure

theorem extended_inverse {α y : Resolved} (F : SurfaceFrame y) (hc : chartAt ComplexPlane α=F.chart)
    (p : C2) : (extChartAt realModel α).symm (toR4 p)=F.chart.symm p := by
  change (chartAt ComplexPlane α).symm (toR4.symm (toR4 p))=_
  rw [hc,toR4.symm_apply_apply]

theorem scalar_components {α y : Resolved} (F : SurfaceFrame y) (hc : chartAt ComplexPlane α=F.chart)
    (f : Resolved → ℝ) : (scalarOnE (I:=realModel) α f) ∘ toR4=inCoordinates F f := by
  funext p
  change f ((extChartAt realModel α).symm (toR4 p))=_
  rw [extended_inverse F hc]; rfl

theorem integrand_in_coordinates (P : BackgroundScale) {α y : Resolved} (F : SurfaceFrame y)
    (hc : chartAt ComplexPlane α=F.chart) (ha : y∈F.index.active P.S) (f : Resolved → ℝ) (k : Fin 4) :
    chartVossWeylIntegrand (smoothMetric P) α f (RealCoordinates.indexEquiv k) (toR4 F.parameter.val)=
      realFlux P F.index (inCoordinates F f) k F.parameter.val := by
  let E := RealCoordinates.indexEquiv
  let g := smoothMetric P
  let p := F.parameter.val
  have ep : (extChartAt realModel α).symm (toR4 F.parameter.val)=y :=
    (extended_inverse F hc p).trans (frame_inverse_parameter F)
  let V := chartInvGramMatrix g α y (E k)
  let u := scalarOnE (I:=realModel) α f
  let ρ := chartDensity g α y
  simp only [chartVossWeylIntegrand_def,gradChartCoeffOnE_def,chartInvGramOnE_def,
    chartDensityOnE,ep]
  change (∑ j, V j*partialDeriv j u (toR4 p))*ρ=_
  rw [Finset.sum_mul,←E.sum_comp (fun j => V j*partialDeriv j u (toR4 p)*ρ)]
  unfold realFlux
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show V (E l)*partialDeriv (E l) u (toR4 p)*ρ=
    (ρ*V (E l))*partialDeriv (E l) u (toR4 p) by ring]
  rw [show ρ*V (E l)=_ from active_density_inverse P F hc ha k l,chart_partial_real]
  rw [show u ∘ toR4=inCoordinates F f from scalar_components F hc f]

theorem metric_laplacian_divergence (P : BackgroundScale) {α y : Resolved} (F : SurfaceFrame y)
    (hc : chartAt ComplexPlane α=F.chart) (ha : y∈F.index.active P.S) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) :
    ΔG (smoothMetric P) ⟨f,hf⟩ y=
      (∑ k, fderiv ℝ (realFlux P F.index (inCoordinates F f) k) F.parameter.val (realAxes k))/
        (P.chartMatrix F.index F.parameter).determinant := by
  let p := F.parameter.val
  let E := RealCoordinates.indexEquiv
  let G := smoothMetric P
  have hy : y∈(chartAt ComplexPlane α).source := hc ▸ F.in_source
  have e : extChartAt realModel α y=toR4 p := by
    change toR4 ((chartAt ComplexPlane α) y)=_; rw [hc,F.value]
  have germ (k : Fin 4) : chartVossWeylIntegrand G α f (E k) ∘ toR4 =ᶠ[𝓝 p]
      realFlux P F.index (inCoordinates F f) k := by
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
    exact integrand_in_coordinates P B hc hz f k
  rw [voss_weyl_laplacian_formula_of_closed (smoothMetric P) α hf hy,chartVossWeylLaplacian_def,
    e,active_volume_density P F hc ha]
  congr 1
  rw [←E.sum_comp (fun i => partialDeriv i (chartVossWeylIntegrand G α f i) (toR4 p))]
  apply Finset.sum_congr rfl; intro k _
  rw [chart_partial_real,(germ k).fderiv_eq]

end Ricci5.Kummer.RealGeometry
