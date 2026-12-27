import Ricci5.KummerIntrinsicNormal

/-! # Weighted assembly criteria for the mobile curvature probe -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry
open scoped ContDiff Matrix
variable {T : ℝ} {A G : ℝ → MetricField} {x : ℝ → Space5} {a : ℝ → ℝ}

structure Bounds (T : ℝ) (A : ℝ → MetricField) (x : ℝ → Space5) (a : ℝ → ℝ) where
  axial : AxialScales (𝓝[<] T) a
  radii : CoreRadii (𝓝[<] T) a
  compactMetric : ℝ → Space4 → Mat4
  gluingConstant : ℝ
  perturbationConstant : ℝ
  regularSize : ℝ
  lapseFloor : ℝ
  lapseFloor_pos : 0 < lapseFloor
  strainConstant : ℝ
  lapse_bound : ∀ᶠ t in 𝓝[<] T, lapseFloor ≤ lapse (A t (x t))
  strain_bound : ∀ᶠ t in 𝓝[<] T, ∀ v ∈ coordinatePlane (0 : Fin 4) 1,
    |a t * formValue (strain (A t) (x t)) v v| ≤
      strainConstant * capNormalError (a t) (axial.slow t) *
        formValue (tangents (A t (x t))) v v
  elliptic_bound : ∀ᶠ t in 𝓝[<] T, JetBoundAt (samplePoint 1)
    (fun y => rescaledPull (a t) (compactMetric t) y - rescaledPull (a t) (metric (a t)) y)
    (gluingConstant * compactCoreWeight (a t) (radii.chartRadius t))
  horizontal_bound : ∀ᶠ t in 𝓝[<] T, JetBoundAt (samplePoint 1)
    (fun y => rescaledPull (a t) (rawFibre (A t) (x t) (a t)) y -
      rescaledPull (a t) (compactMetric t) y)
    (perturbationConstant * (regularSize*(radii.chartRadius t)^2 +
      innerCoreWeight (radii.reference t) (axial.slow t) (radii.chartRadius t)))


theorem Bounds.probe (c : Bounds T A x a) {H : ℝ → MetricField} {F : ℝ → Space5 → Space5}
    (m : ∀ᶠ t in 𝓝[<] T, Low (A t) (H t) (F t) (x t)) : Probe T A x a := by
  let n : CapScaleEstimates (𝓝[<] T) a (fun t => (second (A t) (x t)).uu)
      (fun t => (second (A t) (x t)).vv) (fun t => (second (A t) (x t)).uv) := {
    toAxialScales := c.axial
    normalConstant := c.strainConstant/(2*c.lapseFloor)
    normal_bound := by
      filter_upwards [m, c.lapse_bound, c.strain_bound] with t hr hl hs
      have hb := hr.control c.lapseFloor_pos hl hs
      rw [show c.strainConstant * capNormalError (a t) (c.axial.slow t) / (2*c.lapseFloor) =
        c.strainConstant/(2*c.lapseFloor) * capNormalError (a t) (c.axial.slow t) by ring] at hb
      exact hb }
  refine ⟨n.scale_pos,n.radius_zero,
    ⟨n.normal_component_zero _ (n.normal_bound.mono fun _ h => h.1),
     n.normal_component_zero _ (n.normal_bound.mono fun _ h => h.2.1),
     n.normal_component_zero _ (n.normal_bound.mono fun _ h => h.2.2)⟩,?_⟩
  apply MetricTwoJetLimit.of_weighted_assembly (hm := fun i j =>
    metric_entry_smooth (by norm_num) (sample_mem (a := 1) (by norm_num)) i j)
    (he := c.elliptic_bound) (hh := c.horizontal_bound)
  · filter_upwards [n.scale_pos] with t ha
    apply Filter.Eventually.of_forall
    intro y
    simp only [rescaledPull_metric ha.ne']
    unfold rescaledPull core
    abel
  · simpa only [mul_zero] using (c.radii.compact_error_zero n).const_mul c.gluingConstant
  · simpa only [mul_zero] using (c.radii.horizontal_error_zero n c.regularSize).const_mul
      c.perturbationConstant

end Ricci5.Intrinsic
