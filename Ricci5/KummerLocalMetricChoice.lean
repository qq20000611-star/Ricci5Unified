import Ricci5.KummerBundledMetric
import Ricci5.KummerActualDensityRatio

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A pointwise choice of Kummer backgrounds gives a smooth metric when
the pairings agree locally with the background at each base point.
The chosen scale parameters themselves may jump on overlap regions. -/
noncomputable section
open Bundle Manifold Filter Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable (Q : Resolved → BackgroundScale)
  (h : ∀ y : Resolved, ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace realModel z,
    pairing (Q z) z v w = pairing (Q y) z v w)

include h in
theorem smoothChosenMetric_exists :
    ∃ g : SmoothRiemannianMetric realModel Resolved,
      ∀ (y : Resolved) (v w : TangentSpace realModel y), g.inner y v w = pairing (Q y) y v w := by
  apply smoothMetric_of_localCoeff (fun y => bilinear (Q y) y)
    (fun y => pairing_symm (Q y) y) (fun y => pairing_pos (Q y) y)
  intro a i j y hy
  let e := trivializationAt R4 (TangentSpace realModel (M:=Resolved)) a
  have hv (k : Fin (Module.finrank ℝ R4)) :
      ContMDiffAt realModel realModel.tangent ∞
        (fun z => (⟨z,frameVec (I:=realModel) a k z⟩ : TangentBundle realModel Resolved)) y := by
    apply ContMDiffOn.contMDiffAt (s:=e.baseSet)
    · exact e.contMDiffOn_symmL_section _
    · exact e.open_baseSet.mem_nhds hy
  apply ContMDiffAt.contMDiffWithinAt
  apply (pairing_smoothAt (Q y) y _ _ (hv i) (hv j)).congr_of_eventuallyEq
  filter_upwards [h y] with z hz
  exact hz _ _

def smoothChosenMetric : SmoothRiemannianMetric realModel Resolved :=
  (smoothChosenMetric_exists Q h).choose

theorem smoothChosenMetric_pair (y : Resolved) (v w : TangentSpace realModel y) :
    (smoothChosenMetric Q h).inner y v w = pairing (Q y) y v w :=
  (smoothChosenMetric_exists Q h).choose_spec y v w

theorem smoothChosenMetric_gram (a y : Resolved) :
    chartGramMatrix (smoothChosenMetric Q h) a y =
      chartGramMatrix (smoothMetric (Q y)) a y := by
  ext i j
  exact (smoothChosenMetric_pair Q h y _ _).trans (smoothMetric_pair (Q y) y _ _).symm

theorem smoothChosenMetric_density (P : BackgroundScale) (Q : Resolved → BackgroundScale)
    (h : ∀ y : Resolved, ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace realModel z,
      pairing (Q z) z v w = pairing (Q y) z v w) (y : Resolved) :
    riemannianVolumeDensity (smoothMetric P) (smoothChosenMetric Q h) y =
      (Q y).relativeDensity y / P.relativeDensity y := by
  have hy := mem_chart_source CanonicalForm.C2 y
  rw [← actual_density_ratio P (Q y) y,
    riemannianVolumeDensity_apply_of_mem_chart_source (smoothMetric P) (smoothChosenMetric Q h) y hy,
    riemannianVolumeDensity_apply_of_mem_chart_source (smoothMetric P) (smoothMetric (Q y)) y hy]
  simp only [chartDensity, smoothChosenMetric_gram]

end Ricci5.Kummer.RealGeometry
