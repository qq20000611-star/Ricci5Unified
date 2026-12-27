import Ricci5.KummerBundledMetric
import Ricci5.KummerAxialReference
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import Mathlib.Geometry.Manifold.Instances.Sphere

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The compact Kummer background product and the corresponding metric on
its open cap times the circle, before the time-dependent material pullback. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open DifferentialGeometry

abbrev productModel := realModel.prod (𝓡 1)
abbrev K3Circle := Resolved × Circle

def circleBackground : SmoothRiemannianMetric (𝓡 1) Circle :=
  Classical.choice (Geometry.nonempty_smoothRiemannianMetric (I:=𝓡 1) (M:=Circle))

def productBackground (P : BackgroundScale) : SmoothRiemannianMetric productModel K3Circle :=
  (smoothMetric P).prod circleBackground


def ambientCapMetric (P : BackgroundScale) (b : Tip) :
    SmoothRiemannianMetric MovingDisk.axialModel (MovingDisk.AxialPatch b) :=
  ((smoothMetric P).restrictOpen (MovingDisk.capOpen b)).prod circleBackground

end Ricci5.Kummer.RealGeometry
