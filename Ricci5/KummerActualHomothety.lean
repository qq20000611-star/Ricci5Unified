import Ricci5.KummerNonlinearIteration
import Ricci5.KummerBundledMetric
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Constant positive homotheties of the actual smooth real metric on
the resolved Kummer surface. Its four real dimensions give the square
of the factor in the Riemannian measure. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem homotheticMetric_exists (P : BackgroundScale) (c : ℝ) (hc : 0 < c) :
    ∃ g : SmoothRiemannianMetric realModel Resolved,
      ∀ (x : Resolved) (v w : TangentSpace realModel x),
        g.inner x v w = c * (smoothMetric P).inner x v w := by
  have sy (x : Resolved) (v w : TangentSpace realModel x) :
      (c • bilinear P x) v w = (c • bilinear P x) w v :=
    congrArg (c * ·) (pairing_symm P x v w)
  have pos (x : Resolved) (v : TangentSpace realModel x) (hv : v ≠ 0) :
      0 < (c • bilinear P x) v v := mul_pos hc (pairing_pos P x v hv)
  simp only [smoothMetric_pair]
  apply smoothMetric_of_localCoeff (fun x => c • bilinear P x) sy pos
  intro x₀ i j x hx
  let e := trivializationAt R4 (TangentSpace realModel (M:=Resolved)) x₀
  have hv (k : Fin (Module.finrank ℝ R4)) :
      ContMDiffAt realModel realModel.tangent ∞
        (fun y => (⟨y,frameVec (I:=realModel) x₀ k y⟩ : TangentBundle realModel Resolved)) x := by
    apply ContMDiffOn.contMDiffAt (s:=e.baseSet)
    · exact e.contMDiffOn_symmL_section _
    · exact e.open_baseSet.mem_nhds hx
  have pair := pairing_smoothAt P x _ _ (hv i) (hv j)
  exact ((contMDiffAt_const (c:=c)).mul pair).contMDiffWithinAt

def homotheticMetric (P : BackgroundScale) (c : ℝ) (hc : 0 < c) :
    SmoothRiemannianMetric realModel Resolved :=
  (homotheticMetric_exists P c hc).choose

theorem homotheticMetric_pair (P : BackgroundScale) (c : ℝ) (hc : 0 < c)
    (x : Resolved) (v w : TangentSpace realModel x) :
    (homotheticMetric P c hc).inner x v w = c * (smoothMetric P).inner x v w :=
  (homotheticMetric_exists P c hc).choose_spec x v w

theorem homothetic_gram (P : BackgroundScale) (c : ℝ) (hc : 0 < c) (a x : Resolved) :
    chartGramMatrix (homotheticMetric P c hc) a x = c • chartGramMatrix (smoothMetric P) a x := by
  ext i j
  exact homotheticMetric_pair P c hc x _ _

theorem homothetic_chartDensity (P : BackgroundScale) (c : ℝ) (hc : 0 < c)
    (a x : Resolved) :
    chartDensity (homotheticMetric P c hc) a x = c^2 * chartDensity (smoothMetric P) a x := by
  have dim : Fintype.card (Fin (Module.finrank ℝ R4)) = 4 := by simp [R4]
  rw [chartDensity, chartDensity, homothetic_gram, Matrix.det_smul, dim,
    Real.sqrt_mul (pow_nonneg hc.le _), show c^4 = (c^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg c)]

theorem homothetic_volumeDensity (P : BackgroundScale) (c : ℝ) (hc : 0 < c)
    (x : Resolved) :
    riemannianVolumeDensity (smoothMetric P) (homotheticMetric P c hc) x = c^2 := by
  have hx := mem_chart_source CanonicalForm.C2 x
  rw [riemannianVolumeDensity_apply_of_mem_chart_source
    (smoothMetric P) (homotheticMetric P c hc) x hx, homothetic_chartDensity,
    mul_div_cancel_right₀ _ (chartDensity_pos (smoothMetric P) x hx).ne']

theorem homothetic_volume (P : BackgroundScale) (c : ℝ) (hc : 0 < c) :
    (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved)
      (homotheticMetric P c hc)) = c^2 * ∫ _ : Resolved, (1:ℝ) ∂metricMeasure P := by
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
    (smoothMetric P) (homotheticMetric P c hc)]
  simp only [homothetic_volumeDensity, smul_eq_mul]
  exact integral_const_mul _ _

end Ricci5.Kummer.RealGeometry

