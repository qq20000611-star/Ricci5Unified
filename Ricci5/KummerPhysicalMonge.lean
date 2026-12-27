import Ricci5.KummerMongeDivergence
import Ricci5.KummerMetricDivergence

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Identification of the global determinant differential with the intrinsic
metric Laplacian on the whole Kummer surface, including every exceptional curve. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open Forms DifferentialGeometry.Geometry.Operator

theorem laplacian_eq_mongeLinear (P : BackgroundScale) (u : C^∞⟮realModel, Resolved; ℝ⟯)
    (x : Resolved) : ΔG (smoothMetric P) u x=4*mongeLinear P u x := by
  obtain ⟨α,F,hα,ha⟩ := active_distinguished_frame P x
  exact (metric_laplacian_divergence P F hα ha u.contMDiff).trans
    (local_monge_divergence P u.contMDiff F ha)

end Ricci5.Kummer.RealGeometry
