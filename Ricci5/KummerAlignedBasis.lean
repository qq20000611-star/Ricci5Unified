import Ricci5.KummerBundledMetric
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The real tangent vectors in the Riemannian library's distinguished
charts have the four expected complex-coordinate components on Kummer K3. -/
noncomputable section
open Bundle Manifold Set Function Filter Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm DifferentialGeometry.Tensor.Coordinates

theorem differential_chart_basis {α y : Resolved} (hy : y∈(chartAt ComplexPlane α).source)
    (i : Fin (Module.finrank ℝ R4)) :
    mfderiv realModel 𝓘(ℝ,R4) (extChartAt realModel α) y
      (chartBasisVecFiber (I:=realModel) α i y)=chartModelBasis R4 i := by
  have base : y∈(trivializationAt R4 (TangentSpace realModel (M:=Resolved)) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]; exact hy
  rw [←TangentBundle.continuousLinearMapAt_trivializationAt (𝕜:=ℝ) (I:=realModel)
    (x₀:=α) (x:=y) hy]
  exact Bundle.Trivialization.continuousLinearMapAt_symmL _ base _

theorem model_chart_components {α y : Resolved} (F : SurfaceFrame y)
    (hF : chartAt ComplexPlane α=F.chart) (k : Fin 4) :
    realFrame F (chartBasisVecFiber (I:=realModel) α (RealCoordinates.indexEquiv k) y) =
      ![(1,0),(Complex.I,0),(0,1),(0,Complex.I)] k := by
  let i := RealCoordinates.indexEquiv k
  have hy : y∈(chartAt ComplexPlane α).source := hF ▸ F.in_source
  have de := differential_chart_basis hy i
  have ec : (extChartAt realModel α : Resolved → R4)=toR4 ∘ F.chart := by
    change (fun x => toR4 ((chartAt ComplexPlane α) x))=_
    rw [hF]; rfl
  have df := ((realChart_smooth F).contMDiffAt
    (F.chart.open_source.mem_nhds F.in_source)).mdifferentiableAt (by simp)
  rw [ec,mfderiv_comp y toR4.differentiableAt.mdifferentiableAt df,
    mfderiv_eq_fderiv,toR4.fderiv] at de
  apply toR4.injective
  change toR4 ((forward F) (chartBasisVecFiber (I:=realModel) α i y))=_
  rw [show toR4 (![(1,0),(Complex.I,0),(0,1),(0,Complex.I)] k)=RealCoordinates.modelBasis i from
    RealCoordinates.identification_axis k]
  exact de.trans (by unfold chartModelBasis RealCoordinates.modelBasis; rfl)

end Ricci5.Kummer.RealGeometry
