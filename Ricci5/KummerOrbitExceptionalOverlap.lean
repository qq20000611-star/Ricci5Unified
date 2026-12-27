import Ricci5.KummerOrbitExceptionalSiteFrame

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

variable {s t : ModeSite} {M : IndependentMarking} {X : Resolved → Two}
  {F G : C2 → Two}

def SiteRepresentative (s : ModeSite) (M : IndependentMarking)
    (X : Resolved → Two) (F : C2 → Two) : Prop :=
  ContinuousOn F modeBall ∧ s.read M X =ᵐ[windowHaar.restrict modeBall] F

theorem SiteRepresentative.ae (h : SiteRepresentative s M X F) :
    ∀ᵐ y ∂flatMeasure, y ∈ s.region → s.read M X (s.coord y) = F (s.coord y) := by
  have a := h.2
  rw [Filter.EventuallyEq,ae_restrict_iff' (show MeasurableSet modeBall from measurableSet_ball)] at a
  filter_upwards [s.ae_coord a] with y hy
  exact fun h => hy h.1 h.2

theorem ModeSite.of_ae {U : Set Resolved} (s : ModeSite) (op : IsOpen U)
    {f g : Resolved → Two} (cf : ContinuousOn f U) (cg : ContinuousOn g U)
    (a : ∀ᵐ y ∂flatMeasure, y ∈ U → f y = g y) {y : Resolved} (hy : y ∈ U)
    (hs : y ∈ s.region) : f y = g y := by
  let V := modeBall ∩ s.point ⁻¹' U
  have v : IsOpen V := s.point_continuous.isOpen_inter_preimage isOpen_ball op
  have inside : s.coord y ∈ V := ⟨hs.2,by change s.point (s.coord y) ∈ U; rwa [s.point_coord hs]⟩
  have e : (f ∘ s.point) =ᵐ[windowHaar.restrict V] (g ∘ s.point) := by
    filter_upwards [ae_restrict_mem v.measurableSet,
      ae_restrict_of_ae (zoom_ae a s.i s.o s.hr s.ht)] with x hx ax
    exact ax (s.target hx.1) hx.2
  have z := Measure.eqOn_open_of_ae_eq e v
    (cf.comp (s.point_continuous.mono inter_subset_left) (fun _ h => h.2))
    (cg.comp (s.point_continuous.mono inter_subset_left) (fun _ h => h.2)) inside
  simpa only [Function.comp_apply,s.point_coord hs] using z

theorem ModeSite.coord_continuous (s : ModeSite) {y : Resolved} (h : y ∈ s.region) :
    ContinuousAt s.coord y :=
  s.back_continuous.continuousAt.comp (s.i.chart.continuousAt h.1)

theorem SiteRepresentative.change (h : SiteRepresentative s M X F)
    (k : SiteRepresentative t M X G) {y : Resolved} (hs : y ∈ s.region) (ht : y ∈ t.region) :
    F (s.coord y) = (G (t.coord y)).compContinuousLinearMap (s.matrix t y) := by
  let P := fun y => F (s.coord y)
  let Q := fun y => (G (t.coord y)).compContinuousLinearMap (s.matrix t y)
  change P y = Q y
  apply s.of_ae (s.open_region.inter t.open_region) _ _ _ ⟨hs,ht⟩ hs
  · intro z hz
    exact ((h.1.continuousAt (isOpen_ball.mem_nhds hz.1.2)).comp
      (s.coord_continuous hz.1)).continuousWithinAt
  · intro z hz
    have c : ContinuousAt (fun y => G (t.coord y)) z :=
      (k.1.continuousAt (isOpen_ball.mem_nhds hz.2.2)).comp (t.coord_continuous hz.2)
    have m : ContinuousAt (fun y => (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (s.matrix t y) : Two →L[ℝ] Two)) z :=
      ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt.comp
        (s.matrix_continuous t hz.1 hz.2)
    exact (m.clm_apply c).continuousWithinAt
  · filter_upwards [h.ae,k.ae] with z hz kz
    intro u
    unfold P Q
    rw [←hz u.1,←kz u.2]
    ext w
    have a : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [a]
    change _ = t.read M X (t.coord z) (s.matrix t z ∘ ![w 0,w 1])
    rw [show s.matrix t z ∘ ![w 0,w 1] = ![s.matrix t z (w 0),s.matrix t z (w 1)] by
      funext i; fin_cases i <;> rfl]
    exact s.read_change t M X u.1 u.2 _ _

end Ricci5.Kummer.Forms.IndependentMarking
