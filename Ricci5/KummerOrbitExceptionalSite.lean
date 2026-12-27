import Ricci5.KummerOrbitExceptionalHarmonic

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

structure ModeSite where
  i : ChartIndex
  inst : Nonempty i.domain
  o : C2
  r : ℝ
  t : ℝ
  hr : 0 < r
  ht : 0 < t
  inside : ∀ x ∈ ball (0:C2) (1/2), zoom o r t x ∈ i.domain

attribute [instance] ModeSite.inst

def modeBall := ball (0:C2) (1/2)
def ModeSite.point (s : ModeSite) (x : C2) := s.i.chart.symm (zoom s.o s.r s.t x)
def ModeSite.back (s : ModeSite) (z : C2) := stretchMap s.r⁻¹ s.t⁻¹ (z-s.o)
def ModeSite.coord (s : ModeSite) (y : Resolved) := s.back (s.i.chart y)
def ModeSite.region (s : ModeSite) := s.i.chart.source ∩ s.coord ⁻¹' modeBall

variable (s : ModeSite)

theorem ModeSite.back_zoom (x : C2) : s.back (zoom s.o s.r s.t x) = x := by
  unfold back zoom
  rw [add_sub_cancel_left]
  exact Prod.ext (inv_smul_smul₀ s.hr.ne' x.1) (inv_smul_smul₀ s.ht.ne' x.2)

theorem ModeSite.zoom_back (x : C2) : zoom s.o s.r s.t (s.back x) = x := by
  have e : stretchMap s.r s.t (s.back x) = x-s.o :=
    Prod.ext (smul_inv_smul₀ s.hr.ne' (x-s.o).1) (smul_inv_smul₀ s.ht.ne' (x-s.o).2)
  rw [zoom,e,add_sub_cancel]

theorem ModeSite.target {x : C2} (hx : x ∈ modeBall) : zoom s.o s.r s.t x ∈ s.i.chart.target :=
  s.i.chart_target.symm ▸ s.inside x hx

theorem ModeSite.coord_point {x : C2} (hx : x ∈ modeBall) : s.coord (s.point x) = x := by
  rw [coord,point,s.i.chart.right_inv (s.target hx),back_zoom]

theorem ModeSite.point_coord {y : Resolved} (hy : y ∈ s.region) : s.point (s.coord y) = y := by
  rw [point,coord,zoom_back,s.i.chart.left_inv hy.1]

theorem ModeSite.mem_region {x : C2} (hx : x ∈ modeBall) : s.point x ∈ s.region :=
  ⟨s.i.chart.map_target (s.target hx),show s.coord (s.point x) ∈ modeBall by rwa [s.coord_point hx]⟩

theorem ModeSite.back_continuous : Continuous s.back :=
  (stretchMap _ _).continuous.comp (continuous_id.sub continuous_const)

theorem ModeSite.open_region : IsOpen s.region :=
  s.i.chart.isOpen_inter_preimage (isOpen_ball.preimage s.back_continuous)

theorem ModeSite.point_continuous : ContinuousOn s.point modeBall :=
  s.i.chart.continuousOn_symm.comp (zoom_smooth _ _ _).continuous.continuousOn
    (fun _ hx => s.target hx)


theorem ModeSite.ae_coord {P : C2 → Prop} (a : ∀ᵐ x ∂windowHaar, P x) :
    ∀ᵐ y ∂flatMeasure, y ∈ s.i.chart.source → P (s.coord y) := by
  have back : ∀ᵐ z ∂windowHaar, P (s.back z) := by
    have e : (windowHaar.map (zoom s.o s.r s.t)).map s.back = windowHaar := by
      rw [Measure.map_map s.back_continuous.measurable (zoom_smooth _ _ _).continuous.measurable,
        show s.back ∘ zoom s.o s.r s.t = id from funext s.back_zoom,Measure.map_id]
    have q := ae_of_ae_map s.back_continuous.measurable.aemeasurable
      (show ∀ᵐ x ∂(windowHaar.map (zoom s.o s.r s.t)).map s.back, P x from e.symm ▸ a)
    rw [zoom_measure s.o s.hr s.ht,Measure.ae_ennreal_smul_measure_iff
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos (mul_pos s.hr s.ht)))).ne'] at q
    exact q
  rw [←ae_restrict_iff' s.i.chart.open_source.measurableSet]
  apply ae_of_ae_map (p:=fun z => P (s.back z))
    (s.i.chart.continuousOn.aemeasurable s.i.chart.open_source.measurableSet)
  let μ := windowHaar.restrict s.i.chart.target
  have cm : AEMeasurable s.i.chart (μ.map s.i.chart.symm) := by
    have m := s.i.chart.continuousOn.aemeasurable
      (μ:=flatMeasure) s.i.chart.open_source.measurableSet
    rw [flat_chart_restrict] at m
    exact ⟨m.mk _,m.measurable_mk, (Measure.ae_ennreal_smul_measure_iff
      (chart_weight_pos s.i)).mp m.ae_eq_mk⟩
  rw [flat_chart_restrict,Measure.map_smul,
    AEMeasurable.map_map_of_aemeasurable cm
      (s.i.chart.continuousOn_symm.aemeasurable s.i.chart.open_target.measurableSet)]
  have eq : s.i.chart ∘ s.i.chart.symm =ᵐ[μ] id :=
    ae_restrict_of_forall_mem s.i.chart.open_target.measurableSet (fun _ hx => s.i.chart.right_inv hx)
  rw [Measure.map_congr eq,Measure.map_id]
  exact Measure.ae_smul_measure (ae_restrict_of_ae back) _
  exact cm

end Ricci5.Kummer.Forms.IndependentMarking
