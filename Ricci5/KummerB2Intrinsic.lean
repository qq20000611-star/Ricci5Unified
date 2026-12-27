import Ricci5.KummerBackgroundFredholm
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Defs

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Evaluation of the intrinsic covariant derivatives in their original slot order. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry

/- Generalization of KummerRoughTraceDef to an arbitrary metric of the
marked family. All these bundles live on the same smooth Kummer surface. -/
abbrev Metric := SmoothRiemannianMetric realModel Resolved
abbrev Section (P : Metric) := SmoothCcTensor P 0 1

private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩

open DifferentialGeometry.Analysis.Elliptic
def lap (P : Metric) (v : Section P) : Section P :=
  rawTensorConnLapSmooth (I:=realModel) P 0 1 v

def readFirst (P : Metric) (T : Section P) (x : Resolved)
    (u v : TangentSpace realModel x) : ℝ :=
  Tensor0SSpace.eval
    (((covGrad (I:=realModel) P 0 1 T).toSection x).toCLM (scalarOne x))
    (Fin.cons u (fun _ : Fin 1 => v))

def readSecond (P : Metric) (T : Section P) (x : Resolved)
    (u w v : TangentSpace realModel x) : ℝ :=
  Tensor0SSpace.eval
    (((covGrad (I:=realModel) P 0 2
      (covGrad (I:=realModel) P 0 1 T)).toSection x).toCLM (scalarOne x))
    (Fin.cons u (Fin.cons w (fun _ : Fin 1 => v)))

end Ricci5.Kummer.AxialGauge.Intrinsic
