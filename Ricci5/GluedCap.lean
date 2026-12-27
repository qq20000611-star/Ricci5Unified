import Ricci5.CoreJets
import Ricci5.CoreWeights
import Ricci5.EguchiHansonChart
import Ricci5.ModelReduction

/-! On the shrinking fibre the two errors are differences of the actual
metric fields in a common chart. Dilation and division by a² are performed
before taking the spatial derivatives. -/

noncomputable section
open Filter Topology
namespace Ricci5
open EguchiHanson

structure GluedCap {X : Type*} (T : ℝ) (q : ℝ → X → ℝ) extends CapPlaneValues T q where
  axial : CapScaleEstimates (𝓝[<] T) scale ii11 ii22 ii12
  radii : CoreRadii (𝓝[<] T) scale
  compactMetric : ℝ → Space4 → Mat4
  assembledMetric : ℝ → Space4 → Mat4
  gluingConstant : ℝ
  perturbationConstant : ℝ
  regularSize : ℝ
  plane : ∀ᶠ t in 𝓝[<] T, intrinsic t =
    LocalMetric.coordinateSectional (radialPull (scale t) (assembledMetric t)) (samplePoint 1) 0 1
  elliptic_bound : ∀ᶠ t in 𝓝[<] T, JetBoundAt (samplePoint 1)
    (fun y => rescaledPull (scale t) (compactMetric t) y - rescaledPull (scale t) (metric (scale t)) y)
    (gluingConstant * compactCoreWeight (scale t) (radii.chartRadius t))
  horizontal_bound : ∀ᶠ t in 𝓝[<] T, JetBoundAt (samplePoint 1)
    (fun y => rescaledPull (scale t) (assembledMetric t) y - rescaledPull (scale t) (compactMetric t) y)
    (perturbationConstant * (regularSize*(radii.chartRadius t)^2 +
      innerCoreWeight (radii.reference t) (axial.slow t) (radii.chartRadius t)))

namespace GluedCap
variable {X : Type*} {T : ℝ} {q : ℝ → X → ℝ} (cap : GluedCap T q)

/-- The conclusion is the two-jet convergence that entered the second
version of the main theorem as a geometric hypothesis. -/
theorem twoJetLimit : MetricTwoJetLimit (𝓝[<] T) (fun _ => samplePoint 1) (samplePoint 1)
    (fun t => rescaledPull (cap.scale t) (cap.assembledMetric t)) (metric 1) := by
  apply MetricTwoJetLimit.of_weighted_assembly (hm := fun i j =>
    metric_entry_smooth (by norm_num) (sample_mem (a := 1) (by norm_num)) i j)
    (he := cap.elliptic_bound) (hh := cap.horizontal_bound)
  · filter_upwards [cap.axial.scale_pos] with t ha
    apply Filter.Eventually.of_forall
    intro y
    simp only [rescaledPull_metric ha.ne']
    abel
  · simpa using (cap.radii.compact_error_zero cap.axial).const_mul cap.gluingConstant
  · simpa using (cap.radii.horizontal_error_zero cap.axial cap.regularSize).const_mul cap.perturbationConstant

def modelCap : EguchiHansonCap T q where
  toCapPlaneValues := cap.toCapPlaneValues
  estimates := cap.axial
  fibre_metric := fun t => radialPull (cap.scale t) (cap.assembledMetric t)
  chart_point := fun _ => samplePoint 1
  intrinsic_plane := cap.plane
  convergence := cap.twoJetLimit

theorem intrinsic_curvature_limit :
    Tendsto (fun t => cap.scale t^2 * cap.intrinsic t) (𝓝[<] T) (𝓝 (-(1/32) : ℝ)) :=
  cap.modelCap.rescaled_sectional_limit

end GluedCap
end Ricci5
