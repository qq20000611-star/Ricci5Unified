import Ricci5.KummerAlignedBasis
import Ricci5.KummerRealVolumeChart
import DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Actual distinguished-chart Gram matrix, volume density and inverse
coefficients of the bundled Riemannian metric on Kummer K3. -/
noncomputable section
open Bundle Manifold Function Set
open scoped Manifold ContDiff Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric MetricRigidity Wirtinger
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure

theorem realAxes_values (k : Fin 4) :
    realAxes k=![(1,0),(Complex.I,0),(0,1),(0,Complex.I)] k := by
  fin_cases k <;> simp [realAxes,axis,Prod.smul_mk]

theorem active_gram (P : BackgroundScale) {α y : Resolved} (F : SurfaceFrame y)
    (hc : chartAt ComplexPlane α=F.chart) (ha : y∈F.index.active P.S) :
    chartGramMatrix (smoothMetric P) α y=Matrix.reindex RealCoordinates.indexEquiv
      RealCoordinates.indexEquiv (realGram (P.chartMatrix F.index F.parameter)) := by
  let E := RealCoordinates.indexEquiv
  ext i j
  obtain ⟨k,rfl⟩ := E.surjective i
  obtain ⟨l,rfl⟩ := E.surjective j
  rw [chartGramMatrix_apply,smoothMetric_pair,←bilinear_apply,bilinear_chart P F ha]
  rw [model_chart_components F hc,model_chart_components F hc,←realAxes_values,←realAxes_values]
  change _=realGram _ (E.symm (E k)) (E.symm (E l))
  rw [E.symm_apply_apply,E.symm_apply_apply,realGram_entry]

theorem active_volume_density (P : BackgroundScale) {α y : Resolved} (F : SurfaceFrame y)
    (hc : chartAt ComplexPlane α=F.chart) (ha : y∈F.index.active P.S) :
    DifferentialGeometry.Integral.Measure.chartDensity (smoothMetric P) α y=
      (P.chartMatrix F.index F.parameter).determinant := by
  unfold DifferentialGeometry.Integral.Measure.chartDensity
  rw [active_gram P F hc ha,Matrix.det_reindex_self,realGram_volume]

theorem active_density_inverse (P : BackgroundScale) {α y : Resolved} (F : SurfaceFrame y)
    (hc : chartAt ComplexPlane α=F.chart) (ha : y∈F.index.active P.S) (k l : Fin 4) :
    DifferentialGeometry.Integral.Measure.chartDensity (smoothMetric P) α y*
      chartInvGramMatrix (smoothMetric P) α y (RealCoordinates.indexEquiv k) (RealCoordinates.indexEquiv l)=
        realGram (adjForm (P.chartMatrix F.index F.parameter)) k l := by
  let G := P.chartMatrix F.index F.parameter
  rw [active_volume_density P F hc ha,chartInvGramMatrix,active_gram P F hc ha,Matrix.inv_reindex]
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M k l)
    (realGram_inverse G (chart_hessian_det_pos P F.index F.parameter).ne')

theorem chart_partial_real (g : R4 → ℝ) (k : Fin 4) (p : C2) :
    partialDeriv (RealCoordinates.indexEquiv k) g (toR4 p) =
      fderiv ℝ (g ∘ toR4) p (realAxes k) := by
  rw [toR4.comp_right_fderiv]
  change fderiv ℝ g (toR4 p) _=fderiv ℝ g (toR4 p) (toR4 (realAxes k))
  rw [realAxes_values,show toR4 (![(1,0),(Complex.I,0),(0,1),(0,Complex.I)] k)=
    RealCoordinates.modelBasis (RealCoordinates.indexEquiv k) from RealCoordinates.identification_axis k]
  congr 1
  unfold chartModelBasis RealCoordinates.modelBasis
  rfl

end Ricci5.Kummer.RealGeometry
