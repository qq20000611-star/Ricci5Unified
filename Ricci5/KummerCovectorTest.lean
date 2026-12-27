import Ricci5.KummerTensorCovectorRead
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.LocalFrame
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Evaluation of a smooth real covector on an arbitrary smooth
local field, including points on the exceptional spheres. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection

namespace Ricci5.Kummer.RealGeometry
variable {g : SmoothRiemannianMetric realModel Resolved}

theorem field_eval_smooth (u : SmoothCcTensor g 0 1) (x : Resolved)
    (V : (y : Resolved) → TangentSpace realModel y)
    (h : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,V y⟩ : TangentBundle realModel Resolved)) x) :
    ContMDiffAt realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (fun y => readReal u y (V y)) x := by
  have a := tensorRS_eval_contMDiffAt (I:=realModel) (M:=Resolved) (r:=0) (s:=1)
    (fun y => u.toSection y) (fun y => unitZeroSec (I:=realModel) y) (fun _ => V) x
    (u.toSection.contMDiff x)
    ((unitZeroSec (I:=realModel) (M:=Resolved)).contMDiff x) (fun _ => h)
  exact a

end Ricci5.Kummer.RealGeometry
