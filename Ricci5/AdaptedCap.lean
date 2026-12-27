import Ricci5.AdaptedGeometry
import Ricci5.GluedCap
import Ricci5.SingularityRate

/-! All sampled curvature values, the slice metric and the second form are
computed from the chart metric of the same five-dimensional flow. -/

noncomputable section
open Filter Topology Set
namespace Ricci5
open EguchiHanson LocalMetric AdaptedGeometry

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X] {T : ℝ}

def chartCentre (c : X) : Space5 := chartAt Space5 c c

def sampledFibre (g : ChartRicciFlow X T) (t : ℝ) (c : X) (a : ℝ) : Space4 → Mat4 :=
  rawFibre (g.metric c t) (chartCentre c) a

/-- The preferred charts at the marked points are adapted to the fibre
and its two marked directions. All weighted comparisons below concern
coefficients or first/second spatial derivatives of actual metric fields. -/
structure AdaptedCap (g : ChartRicciFlow X T) where
  point : ℝ → X
  scale : ℝ → ℝ
  axial : AxialScales (𝓝[<] T) scale
  radii : CoreRadii (𝓝[<] T) scale
  compactMetric : ℝ → Space4 → Mat4
  gluingConstant : ℝ
  perturbationConstant : ℝ
  regularSize : ℝ
  lapseFloor : ℝ
  lapseFloor_pos : 0 < lapseFloor
  strainConstant : ℝ
  lapse_bound : ∀ᶠ t in 𝓝[<] T, lapseFloor ≤ lapse (g.metric (point t) t (chartCentre (point t)))
  strain_bound : ∀ᶠ t in 𝓝[<] T, ∀ v ∈ coordinatePlane (0 : Fin 4) 1,
    |scale t * formValue (strain (g.metric (point t) t) (chartCentre (point t))) v v| ≤
      strainConstant * capNormalError (scale t) (axial.slow t) *
        formValue (tangents (g.metric (point t) t (chartCentre (point t)))) v v
  elliptic_bound : ∀ᶠ t in 𝓝[<] T, JetBoundAt (samplePoint 1)
    (fun y => rescaledPull (scale t) (compactMetric t) y - rescaledPull (scale t) (metric (scale t)) y)
    (gluingConstant * compactCoreWeight (scale t) (radii.chartRadius t))
  horizontal_bound : ∀ᶠ t in 𝓝[<] T, JetBoundAt (samplePoint 1)
    (fun y => rescaledPull (scale t) (sampledFibre g t (point t) (scale t)) y -
      rescaledPull (scale t) (compactMetric t) y)
    (perturbationConstant * (regularSize*(radii.chartRadius t)^2 +
      innerCoreWeight (radii.reference t) (axial.slow t) (radii.chartRadius t)))

namespace AdaptedCap
variable {g : ChartRicciFlow X T} (c : AdaptedCap g)

private theorem regular (hT : 0 < T) :
    ∀ᶠ t in 𝓝[<] T, RegularAt (g.metric (c.point t) t) (chartCentre (c.point t)) := by
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact g.regular_spatial_chart (c.point t) ht (mem_chart_target Space5 (c.point t))

def planeValues (hT : 0 < T) : CapPlaneValues T g.riemannNorm where
  point := c.point
  scale := c.scale
  intrinsic := fun t => coordinateSectional (radialPull (c.scale t) (sampledFibre g t (c.point t) (c.scale t)))
    (samplePoint 1) 0 1
  ambient := fun t => ambientPlane (g.metric (c.point t) t) (chartCentre (c.point t))
  ii11 := fun t => (second (g.metric (c.point t) t) (chartCentre (c.point t))).uu
  ii22 := fun t => (second (g.metric (c.point t) t) (chartCentre (c.point t))).vv
  ii12 := fun t => (second (g.metric (c.point t) t) (chartCentre (c.point t))).uv
  gauss := ((c.regular hT).and c.axial.scale_pos).mono fun _ ht => sampled_gauss ht.1 ht.2
  sectional_bound := (c.regular hT).mono fun _ ht => sampled_norm ht

def normalEstimates (hT : 0 < T) : CapScaleEstimates (𝓝[<] T) c.scale
    (c.planeValues hT).ii11 (c.planeValues hT).ii22 (c.planeValues hT).ii12 where
  toAxialScales := c.axial
  normalConstant := c.strainConstant/(2*c.lapseFloor)
  normal_bound := by
    filter_upwards [c.regular hT, c.lapse_bound, c.strain_bound] with t hr hl hs
    have hb := second_bound_of_strain hr c.lapseFloor_pos hl hs
    rw [show c.strainConstant * capNormalError (c.scale t) (c.axial.slow t) / (2*c.lapseFloor) =
      c.strainConstant/(2*c.lapseFloor) * capNormalError (c.scale t) (c.axial.slow t) by ring] at hb
    exact hb

def gluedCap (hT : 0 < T) : GluedCap T g.riemannNorm where
  toCapPlaneValues := c.planeValues hT
  axial := c.normalEstimates hT
  radii := c.radii
  compactMetric := c.compactMetric
  assembledMetric := fun t => sampledFibre g t (c.point t) (c.scale t)
  gluingConstant := c.gluingConstant
  perturbationConstant := c.perturbationConstant
  regularSize := c.regularSize
  plane := .of_forall fun _ => rfl
  elliptic_bound := c.elliptic_bound
  horizontal_bound := c.horizontal_bound

theorem ambient_limit (hT : 0 < T) :
    Tendsto (fun t => c.scale t^2 * ambientPlane (g.metric (c.point t) t) (chartCentre (c.point t)))
      (𝓝[<] T) (𝓝 (-(1/32) : ℝ)) := (c.gluedCap hT).ambient_curvature_limit

/-- The Hilbert tensor norm used in this project sees four equal-magnitude
curvature components on the same orthonormal two-plane. -/
theorem marked_norm_lower (hT : 0 < T) {b : ℝ} (hb : b < 1/16) :
    ∀ᶠ t in 𝓝[<] T, b < c.scale t^2*g.riemannNorm t (c.point t) := by
  have h := (c.ambient_limit hT).abs.const_mul 2
  rw [show (2:ℝ)*|(-(1/32):ℝ)| = 1/16 by norm_num] at h
  filter_upwards [h.eventually_const_lt hb, c.regular hT] with t ht hr
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm] at ht
  exact ht.trans_le (mul_le_mul_of_nonneg_left (twice_abs_sectional_le_riemannNorm hr
    (i := (0:Fin 4).succ) (j := (1:Fin 4).succ) (by decide)) (sq_nonneg _))

/-- Along the marked points the full norm tends to infinity as a left
limit, without assumptions on heat kernels or the spatial supremum. -/
theorem marked_norm_blowup (hT : 0 < T) :
    Tendsto (fun t => g.riemannNorm t (c.point t)) (𝓝[<] T) atTop := by
  let k := c.gluedCap hT
  exact gauss_curvature_blowup (by norm_num : (-(1/32) : ℝ) ≠ 0)
    k.axial.radius_zero k.axial.scale_pos k.intrinsic_curvature_limit
    k.modelCap.shrinkingCap.ii11_small k.modelCap.shrinkingCap.ii22_small
    k.modelCap.shrinkingCap.ii12_small k.gauss k.sectional_bound

end AdaptedCap
end Ricci5
