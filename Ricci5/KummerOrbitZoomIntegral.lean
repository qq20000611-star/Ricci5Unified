import Ricci5.KummerOrbitWindow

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

theorem zoom_measure (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    windowHaar.map (zoom o r t) = ENNReal.ofReal ((r*t)^2)⁻¹ • windowHaar := by
  have hd : (stretchMap r t).toLinearMap.det ≠ 0 := by rw [stretch_det];positivity
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar windowHaar hd
  change windowHaar.map ((fun x => o + x) ∘ ⇑(stretchMap r t).toLinearMap) = _
  rw [←Measure.map_map (show Measurable (fun x : C2 => o + x) by fun_prop) (show Measurable (stretchMap r t).toLinearMap from (stretchMap r t).continuous.measurable),
    hm,stretch_det,abs_of_pos (by positivity),Measure.map_smul,
    Measure.IsAddLeftInvariant.map_add_left_eq_self]
  exact (show Measurable (fun x : C2 => o + x) by fun_prop).aemeasurable

theorem zoom_integral_le (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) {K : Set C2} (hk : IsCompact K)
    (sub : MapsTo (zoom o r t) K i.chart.target)
    {F : Resolved → ℝ} (hi : Integrable F flatMeasure) (nn : ∀ y, 0 ≤ F y)
    {D : C2 → ℝ} (di : IntegrableOn D K windowHaar)
    (bd : ∀ x ∈ K, D x ≤ F (i.chart.symm (zoom o r t x))) :
    (2 * Complex.normSq i.areaCoefficient) * ((r*t)^2 * ∫ x in K, D x ∂windowHaar) ≤
      ∫ y, F y ∂flatMeasure := by
  have h : Integrable F (flatMeasure.restrict i.chart.source) := hi.restrict
  rw [flat_chart_restrict,integrable_smul_measure (chart_weight_pos i) (by finiteness)] at h
  have hm := i.chart.continuousOn_symm.aemeasurable i.chart.open_target.measurableSet (μ:=windowHaar)
  let f := i.chart.target.indicator (F ∘ i.chart.symm)
  have fi : Integrable f windowHaar :=
    (integrable_indicator_iff i.chart.open_target.measurableSet).mpr
      ((integrable_map_measure h.aestronglyMeasurable hm).mp h)
  have fm : Integrable f (windowHaar.map (zoom o r t)) := by
    rw [zoom_measure o hr ht]
    exact fi.smul_measure (by finiteness)
  have zm := (zoom_smooth o r t).continuous.measurable.aemeasurable (μ:=windowHaar)
  have cmp : (∫ x, K.indicator D x ∂windowHaar) ≤ ∫ x, f (zoom o r t x) ∂windowHaar := by
    apply integral_mono ((integrable_indicator_iff hk.measurableSet).mpr di)
      ((integrable_map_measure fm.aestronglyMeasurable zm).mp fm)
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      simpa only [f,Function.comp_apply,indicator_of_mem (sub hx)] using bd x hx
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ => nn _) _
  rw [integral_indicator hk.measurableSet,← integral_map zm fm.aestronglyMeasurable,
    zoom_measure o hr ht,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at cmp
  have eq : (∫ y in i.chart.source, F y ∂flatMeasure) =
      2 * Complex.normSq i.areaCoefficient * ∫ x, f x ∂windowHaar := by
    rw [flat_chart_restrict,integral_smul_measure,integral_map hm h.aestronglyMeasurable,
      ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Complex.normSq_nonneg _),
      smul_eq_mul]
    unfold f
    rw [integral_indicator i.chart.open_target.measurableSet]
    rfl
  refine le_trans ?_ (setIntegral_le_integral (s:=i.chart.source) hi (Eventually.of_forall nn))
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  exact (le_inv_mul_iff₀ (by positivity : 0 < (r*t)^2)).mp cmp

end Ricci5.Kummer.Forms.IndependentMarking
