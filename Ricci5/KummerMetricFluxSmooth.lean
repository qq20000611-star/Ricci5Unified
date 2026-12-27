import Ricci5.KummerAugmentedRigidity
import Ricci5.KummerAlignedBasis
import Ricci5.KummerDeterminantSource
import DifferentialGeometry.Geometry.Operator.Gradient.MetricSharpSmoothness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! From the ordinary real chart expression to the smooth metric dual,
and back to smooth coefficients in every active or inactive chart. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open RealCoordinates

theorem covector_basis_smooth {a : RealCovector} (ha : SmoothCovector a)
    (α : Resolved) (j : Fin (Module.finrank ℝ R4)) :
    ContMDiffOn realModel 𝓘(ℝ,ℝ) ∞
      (fun z => a z (chartBasisVecFiber (I:=realModel) α j z)) (chartAt ComplexPlane α).source := by
  obtain ⟨k,rfl⟩ := indexEquiv.surjective j
  obtain ⟨i,hi,eq⟩ := atlas_presentation (chart_mem_atlas ComplexPlane α)
  let : Nonempty i.domain := hi
  rw [eq]
  intro y hy
  obtain ⟨p,hp⟩ := i.source_rep hy
  let F : SurfaceFrame y := ⟨i,p,hp⟩
  have ev : ContDiffAt ℝ ∞ (fun x => covChart a i x (tangentBasis k)) (F.chart y) := by
    rw [F.value]
    exact (ha F).clm_apply contDiffAt_const
  have chartS := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  apply ContMDiffAt.contMDiffWithinAt
  apply (ev.contMDiffAt.comp y chartS).congr_of_eventuallyEq
  filter_upwards [i.chart.open_source.mem_nhds hy] with z hz
  obtain ⟨q,hq⟩ := i.source_rep hz
  let G : SurfaceFrame z := ⟨i,q,hq⟩
  have val : F.chart z = G.parameter.val := G.value
  change _ = covChart a G.index (F.chart z) _
  rw [val,covChart_eval,tangentBasis_val,←model_chart_components G eq k,
    ContinuousLinearEquiv.symm_apply_apply]

theorem smooth_raised_total (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) :
    ContMDiff realModel realModel.tangent ∞
      (fun y => (⟨y,raisedCovector g a y⟩ : TangentBundle realModel Resolved)) := by
  let cv := fun y => (a y).toLinearMap
  have eq : raisedCovector g a = fun y => metricSharp (I:=realModel) g y (cv y) := by
    funext y
    apply (metricFlatEquiv g y).injective
    apply LinearMap.ext
    intro v
    change g.inner y (raisedCovector g a y) v =
      g.inner y (metricSharp (I:=realModel) g y (cv y)) v
    rw [raisedCovector_pair,inner_metricSharp]
    rfl
  rw [eq]
  exact metricSharp_contMDiff_total (I:=realModel) g (cv:=cv) (covector_basis_smooth ha)

theorem smoothFlux_of_section {V : RealFlux}
    (hV : ContMDiff realModel realModel.tangent ∞
      (fun y => (⟨y,V y⟩ : TangentBundle realModel Resolved))) : SmoothFlux V := by
  intro y F k
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let L := (tangentBasis.coord k).toContinuousLinearMap
  have hv := vector_coordinates_smoothAt F V (hV y)
  have dh := (realChart_symm_smooth F).contMDiffAt
    (F.chart.open_target.mem_nhds (frame_parameter_mem_target F))
  have atY : ContMDiffAt realModel complexCoordinatesModel ∞
      (fun x => mfderiv realModel complexCoordinatesModel F.chart x (V x))
      (F.chart.symm F.parameter.val) := by rw [frame_inverse_parameter]; exact hv
  have sm := L.contDiff.contDiffAt.comp F.parameter.val ((atY.comp _ dh).contDiffAt)
  apply sm.congr_of_eventuallyEq
  filter_upwards [F.index.domain_open.mem_nhds F.parameter.property] with x hx
  let p : F.index.domain := ⟨x,hx⟩
  change fluxChart V F.index k x = L (mfderiv realModel complexCoordinatesModel F.chart
    (F.index.chart.symm x) (V (F.index.chart.symm x)))
  rw [show F.index.chart.symm x = F.index.param p from F.index.chart_symm_param p]
  exact flux_eval V (F.index.atParam p) k


theorem local_gram (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) :
    ∃ b, ∀ᶠ z in 𝓝 y, M.wedgeDensity z =
      raw ((M.tip b).scale.relativeDensity z) (p b) := by
  let F := M.atlas.frame y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  refine ⟨index F.index,?_⟩
  filter_upwards [F.chart.open_source.mem_nhds F.in_source,
    (F.index.active_open _).mem_nhds (M.atlas.frame_active y)] with z hz ht
  obtain ⟨q,hq⟩ := F.index.source_rep hz
  let G : SurfaceFrame z := ⟨F.index,q,hq⟩
  have eq : M.wedgeDensity z = M.wedgeInFrame G := by
    ext i j
    exact (M.frame_sum h _ (M.atlas.frame_active z) i j).trans (M.frame_sum h G ht i j).symm
  exact eq.trans (M.frame_raw h G ht)

theorem volumeFactor_smooth (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ M.volumeFactor := by
  intro y
  obtain ⟨b,hb⟩ := M.local_gram h y
  let P := (M.tip b).scale
  have pow : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ (1/3:ℝ)) (P.relativeDensity y) :=
    contDiffAt_id.rpow_const_of_ne (P.relativeDensity_positive y).ne'
  apply (pow.contMDiffAt.comp y (RealGeometry.density_smooth P y)).congr_of_eventuallyEq
  filter_upwards [hb] with z hz
  rw [volumeFactor,hz,raw_det _ (realizes_pos h b)]
  rfl

theorem dualFlux_smooth (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) : SmoothFlux (M.dualFlux g a) :=
  cutFlux_smooth (smoothFlux_of_section (smooth_raised_total g ha)) (M.volumeFactor_smooth h)

/-- Rigidity in the actual marked volume for every smooth metric, without
a separate regularity or cohomology assumption. -/
theorem homogeneous_kernel_zero (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a)
    {c : ℝ} {v : Period} (h₁ : M.ScalarEquation (M.dualFlux g a) 0 c)
    (h₂ : M.pairedDerivative a + M.basisTerm v = 0) : a = 0 ∧ c = 0 ∧ v = 0 :=
  M.augmented_rigidity h hp g ha (M.dualFlux_smooth h g ha) h₁ h₂

end Ricci5.Kummer.Forms.IndependentMarking
