import Ricci5.KummerRealMetric
import Ricci5.KummerConnected
import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients
import DifferentialGeometry.Bundle.Section

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The globally defined Kummer metric, bundled as an actual smooth real
Riemannian metric for the differential geometry library. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open DifferentialGeometry DifferentialGeometry.Geometry

theorem smoothMetric_exists (P : BackgroundScale) :
    ∃ g : SmoothRiemannianMetric realModel Resolved,
      ∀ (x : Resolved) (v w : TangentSpace realModel x), g.inner x v w=pairing P x v w := by
  apply smoothMetric_of_localCoeff (bilinear P) (pairing_symm P) (pairing_pos P)
  intro x₀ i j x hx
  let e := trivializationAt R4 (TangentSpace realModel (M:=Resolved)) x₀
  have hv (k : Fin (Module.finrank ℝ R4)) :
      ContMDiffAt realModel realModel.tangent ∞
        (fun y => (⟨y,frameVec (I:=realModel) x₀ k y⟩ : TangentBundle realModel Resolved)) x := by
    apply ContMDiffOn.contMDiffAt (s:=e.baseSet)
    · exact e.contMDiffOn_symmL_section _
    · exact e.open_baseSet.mem_nhds hx
  exact (pairing_smoothAt P x _ _ (hv i) (hv j)).contMDiffWithinAt

def smoothMetric (P : BackgroundScale) : SmoothRiemannianMetric realModel Resolved :=
  (smoothMetric_exists P).choose

theorem smoothMetric_pair (P : BackgroundScale) (x : Resolved) (v w : TangentSpace realModel x) :
    (smoothMetric P).inner x v w=pairing P x v w :=
  (smoothMetric_exists P).choose_spec x v w

end Ricci5.Kummer.RealGeometry
