import Ricci5.KummerMarkedVolume
import Ricci5.KummerActualHomothety

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Prescribe a positive total volume while retaining the relative areas
of the marked exceptional curves. Each point has the same Gram matrix as
a homothety of its chosen background, so the density factor is constant. -/
noncomputable section
open Bundle Manifold MeasureTheory Filter Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

variable {m : ℝ}

theorem markedNormalized_exists (hm : 0 < m) (P : BackgroundScale) (u : Tip → ℝ) :
    ∃ g : SmoothRiemannianMetric realModel Resolved,
      ∀ (x : Resolved) (v w : TangentSpace realModel x),
        g.inner x v w = Real.sqrt (m / markedVolume P u) * (markedMetric P u).inner x v w := by
  let c := Real.sqrt (m / markedVolume P u)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hm (markedVolume_pos P u))
  let Q := markedScale P u
  have sy (x : Resolved) (v w : TangentSpace realModel x) :
      (c • bilinear (Q x) x) v w = (c • bilinear (Q x) x) w v :=
    congrArg (c * ·) (pairing_symm (Q x) x v w)
  have pos (x : Resolved) (v : TangentSpace realModel x) (hv : v ≠ 0) :
      0 < (c • bilinear (Q x) x) v v := mul_pos hc (pairing_pos (Q x) x v hv)
  simp only [markedMetric_pair]
  apply smoothMetric_of_localCoeff (fun x => c • bilinear (Q x) x) sy pos
  intro a i j x hx
  let e := trivializationAt R4 (TangentSpace realModel (M:=Resolved)) a
  have hv (k : Fin (Module.finrank ℝ R4)) :
      ContMDiffAt realModel realModel.tangent ∞
        (fun z => (⟨z,frameVec (I:=realModel) a k z⟩ : TangentBundle realModel Resolved)) x := by
    apply ContMDiffOn.contMDiffAt (s:=e.baseSet)
    · exact e.contMDiffOn_symmL_section _
    · exact e.open_baseSet.mem_nhds hx
  have pair := pairing_smoothAt (Q x) x _ _ (hv i) (hv j)
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contMDiffAt_const (c:=c)).mul pair).congr_of_eventuallyEq
  filter_upwards [markedScale_local P u x] with z hz
  exact congrArg (c * ·) (hz _ _)

def markedNormalized (hm : 0 < m) (P : BackgroundScale) (u : Tip → ℝ) :
    SmoothRiemannianMetric realModel Resolved :=
  (markedNormalized_exists hm P u).choose

theorem markedNormalized_pair (hm : 0 < m) (P : BackgroundScale) (u : Tip → ℝ)
    (x : Resolved) (v w : TangentSpace realModel x) :
    (markedNormalized hm P u).inner x v w =
      Real.sqrt (m / markedVolume P u) * (markedMetric P u).inner x v w :=
  (markedNormalized_exists hm P u).choose_spec x v w

theorem markedNormalized_density (hm : 0 < m) (P : BackgroundScale) (u : Tip → ℝ)
    (x : Resolved) :
    riemannianVolumeDensity (markedMetric P u) (markedNormalized hm P u) x =
      m / markedVolume P u := by
  let c := Real.sqrt (m / markedVolume P u)
  have hp := div_pos hm (markedVolume_pos P u)
  have hc : 0 < c := Real.sqrt_pos.mpr hp
  let Q := markedScale P u x
  have gram : chartGramMatrix (markedNormalized hm P u) x x =
      chartGramMatrix (homotheticMetric Q c hc) x x := by
    ext i j
    exact (markedNormalized_pair hm P u x _ _).trans
      ((congrArg (c * ·) ((markedMetric_pair P u x _ _).trans
        (smoothMetric_pair Q x _ _).symm)).trans (homotheticMetric_pair Q c hc x _ _).symm)
  have gram₀ : chartGramMatrix (markedMetric P u) x x = chartGramMatrix (smoothMetric Q) x x :=
    smoothChosenMetric_gram _ _ x x
  have hx := mem_chart_source CanonicalForm.C2 x
  have d := homothetic_volumeDensity Q c hc x
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ x hx, chartDensity, chartDensity] at d
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ x hx,
    chartDensity, chartDensity, gram, gram₀, d, Real.sq_sqrt hp.le]

theorem markedNormalized_volume (hm : 0 < m) (P : BackgroundScale) (u : Tip → ℝ) :
    (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved)
      (markedNormalized hm P u)) = m := by
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
    (markedMetric P u) (markedNormalized hm P u)]
  simp only [markedNormalized_density, smul_eq_mul]
  rw [integral_const_mul]
  exact div_mul_cancel₀ _ (markedVolume_pos P u).ne'

end Ricci5.Kummer.RealGeometry
