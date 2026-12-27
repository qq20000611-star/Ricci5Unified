import Ricci5.KummerAxialDiskAtlas
import DifferentialGeometry.Geometry.Metric.Construction.Existence

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Fixed-domain geometry for a finite axial cap truncation. The circle
projection is smooth even on the boundary, and the Hilbert heat scale can
be based on a smooth reference metric on this actual compact domain. -/
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry

abbrev SmoothCut (A : Circle → Cut) :=
  ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun z => (A z).val)

variable (b : Tip) (A : Circle → Cut) (hA : SmoothCut A)

def AxialTruncation (_hA : SmoothCut A) := axialDisk b A

instance : TopologicalSpace (AxialTruncation b A hA) := inferInstanceAs (TopologicalSpace (axialDisk b A))
instance : T2Space (AxialTruncation b A hA) := inferInstanceAs (T2Space (axialDisk b A))
instance : CompactSpace (AxialTruncation b A hA) := isCompact_iff_compactSpace.mp (axialDisk_compact b hA)
instance : ChartedSpace (EuclideanHalfSpace 5) (AxialTruncation b A hA) := (axialDiskAtlas b hA).toChartedSpace
instance : IsManifold (𝓡∂ 5) ∞ (AxialTruncation b A hA) := (axialDiskAtlas b hA).isManifold

def axialInclusion : AxialTruncation b A hA → AxialPatch b := Subtype.val
theorem axialInclusion_smooth : ContMDiff (𝓡∂ 5) axialModel ∞ (axialInclusion b A hA) :=
  (axialDiskAtlas b hA).contMDiff_subtype_val

def basePoint (x : AxialTruncation b A hA) : Circle := (axialInclusion b A hA x).2
def fibrePoint (x : AxialTruncation b A hA) : Resolved := (axialInclusion b A hA x).1.val

theorem basePoint_smooth : ContMDiff (𝓡∂ 5) (𝓡 1) ∞ (basePoint b A hA) :=
  contMDiff_snd.comp (axialInclusion_smooth b A hA)

theorem fibrePoint_smooth : ContMDiff (𝓡∂ 5) realModel ∞ (fibrePoint b A hA) :=
  (contMDiff_subtype_val (I:=realModel) (U:=capOpen b) (n:=∞)).comp
    (contMDiff_fst.comp (axialInclusion_smooth b A hA))

theorem boundary_point_iff (x : AxialTruncation b A hA) :
    (𝓡∂ 5).IsBoundaryPoint x ↔ capHeight b (fibrePoint b A hA x)=(A (basePoint b A hA x)).val^2 :=
  axial_boundary_iff b hA x

def referenceMetric : Bundle.ContMDiffRiemannianMetric (𝓡∂ 5) ∞ (EuclideanSpace ℝ (Fin 5))
    (TangentSpace (𝓡∂ 5) : AxialTruncation b A hA → Type _) :=
  Classical.choice (DifferentialGeometry.Geometry.nonempty_smoothRiemannianMetric (I:=𝓡∂ 5))

end Ricci5.Kummer.MovingDisk
