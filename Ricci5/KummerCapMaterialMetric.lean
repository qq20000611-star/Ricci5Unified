import Ricci5.KummerMaterialCylinder
import Ricci5.KummerBoundaryDifferential
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pulling an ambient metric back to the fixed five-dimensional cap by
the joint material placement, up to the lateral boundary. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry DifferentialGeometry.Geometry.Curvature

variable {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace T] [ChartedSpace H T]
variable (b : Tip) {A : Circle → Cut} (hA : SmoothCut A) {B : T × Circle → Cut} (hB : SmoothCutFamily J B)

def placementAt (t : T) (x : AxialTruncation b A hA) : AxialPatch b := materialPlacement b hA hB (t,x)

theorem placementAt_smooth (t : T) : ContMDiff (𝓡∂ 5) axialModel ∞ (placementAt b hA hB t) :=
  (axialInclusion_smooth b _ (hB.slice t)).comp (materialSlice b hA hB t).contMDiff

theorem placementAt_injective_mfderiv (t : T) (x : AxialTruncation b A hA) :
    Injective (mfderiv (𝓡∂ 5) axialModel (placementAt b hA hB t) x) := by
  let e := materialSlice b hA hB t
  change Injective (mfderiv (𝓡∂ 5) axialModel (axialInclusion b _ (hB.slice t) ∘ e) x)
  rw [mfderiv_comp x ((axialInclusion_smooth b _ (hB.slice t)).mdifferentiableAt (by simp))
    (e.contMDiff.mdifferentiableAt (by simp))]
  apply (axialInclusion_injective_mfderiv b _ (hB.slice t) (e x)).comp
  rw [←e.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) x]
  exact (e.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).injective

def materialMetric (g : T → SmoothRiemannianMetric axialModel (AxialPatch b)) (t : T) :
    SmoothRiemannianMetric (𝓡∂ 5) (AxialTruncation b A hA) :=
  (g t).pullbackOfImmersion (placementAt b hA hB t) (placementAt_smooth b hA hB t)
    (placementAt_injective_mfderiv b hA hB t)

theorem materialMetric_inner (g : T → SmoothRiemannianMetric axialModel (AxialPatch b))
    (t : T) (x : AxialTruncation b A hA) (v w : TangentSpace (𝓡∂ 5) x) :
    (materialMetric b hA hB g t).inner x v w = (g t).inner (placementAt b hA hB t x)
      (mfderiv (𝓡∂ 5) axialModel (placementAt b hA hB t) x v)
      (mfderiv (𝓡∂ 5) axialModel (placementAt b hA hB t) x w) := rfl

theorem materialMetric_family {B : ℝ × Circle → Cut} (sm : SmoothTimeCut B)
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric axialModel (AxialPatch b))
    (joint : ContMDiffOn ((𝓘(ℝ,ℝ)).prod axialModel)
      (axialModel.prod 𝓘(ℝ,(R4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (R4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × AxialPatch b => TotalSpace.mk' ((R4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (R4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) (E:=fun x : AxialPatch b => TangentSpace axialModel x →L[ℝ] TangentSpace axialModel x →L[ℝ] ℝ) p.2 ((g p.1).inner p.2))
      (D.carrier ×ˢ univ)) :
    MetricFamilySmoothOn D (materialMetric b hA sm g) := by
  apply metricFamilySmoothOn_of_contMDiffOn
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on
  intro x i j
  exact chartGramMatrix_joint_contMDiffOn_of_parametric_pullback g D.carrier joint (materialMetric b hA sm g)
    (placementAt b hA sm) (materialPlacement_smooth b hA sm)
    (fun t _ y u v => materialMetric_inner b hA sm g t y u v) x i j

end Ricci5.Kummer.MovingDisk
