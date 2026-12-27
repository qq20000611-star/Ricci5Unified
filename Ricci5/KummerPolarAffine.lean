import Ricci5.KummerPolarAxes

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Flat integration on a core patch in a single affine chart. -/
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


open Hopf Metric EHBolt

def northInv (b : Tip) : C2 → Resolved :=
  (@ChartIndex.chart _ (.cap b false) ⟨boltParameter 0⟩).symm

theorem affine_meas (S : ℝ) : MeasurableSet (affineCell S) := by
  have h : Continuous radiusSq := by unfold radiusSq CapMetric.weight; fun_prop
  exact (isOpen_lt h continuous_const).measurableSet.inter
    (((isClosed_eq continuous_fst continuous_const).isOpen_compl.inter
      (isClosed_eq continuous_snd continuous_const).isOpen_compl).measurableSet)

theorem patch_affine (P : BackgroundScale) (b : Tip) {F : Resolved → ℝ}
    (hi : Integrable F flatMeasure) :
    IntegrableOn (F ∘ northInv b) (affineCell P.S) windowHaar ∧
    (∫ y in corePatch b P.S, F y ∂flatMeasure) =
      1/2 * ∫ x in affineCell P.S, (F ∘ northInv b) x ∂windowHaar := by
  let i := ChartIndex.cap b false
  let : Nonempty i.domain := ⟨boltParameter 0⟩
  let s := corePatch b P.S ∩ i.chart.source
  have ms : MeasurableSet s := (patch_meas b _).inter i.chart.open_source.measurableSet
  have eq : corePatch b P.S =ᵐ[flatMeasure] s := by
    filter_upwards [patch_north b P] with y hy
    apply propext
    refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
    let p := affineChart b false ⟨y,hy h⟩
    have e : i.param p = y :=
      congrArg Subtype.val ((affineChart b false).symm_apply_apply ⟨y,hy h⟩)
    exact e ▸ i.param_mem_source p
  let G := s.indicator F
  obtain ⟨hg,eg⟩ := weak_chart_integral i (hi.indicator ms)
    (fun y hy => indicator_of_notMem (fun h => hy h.2) _)
  have sub : affineCell P.S ⊆ i.chart.target := by
    rw [i.chart_target]
    exact fun x hx => hx.1.trans (patch_height P)
  have mem (x : C2) (hx : x ∈ i.chart.target) : i.chart.symm x ∈ s ↔ radiusSq x < P.S := by
    have hh := i.chart.map_target hx
    rw [i.chart_target] at hx
    let p : i.domain := ⟨x,hx⟩
    have e : i.chart.symm x = chartParam b false p := i.chart_symm_param p
    change (_ ∧ _) ↔ _
    rw [and_iff_left hh,e,cap_in_patch]
  refine ⟨(hg.mono_set sub).congr_fun (fun x hx =>
    indicator_of_mem ((mem x (sub hx)).mpr hx.1) F) (affine_meas _),?_⟩
  have ae : (fun x => G (i.chart.symm x)) =ᵐ[windowHaar.restrict i.chart.target]
      (affineCell P.S).indicator (F ∘ northInv b) := by
    filter_upwards [ae_restrict_mem i.chart.open_target.measurableSet,
      ae_restrict_of_ae axes_null] with x hx hz
    have iff : x ∈ affineCell P.S ↔ radiusSq x < P.S := and_iff_left hz
    by_cases h : radiusSq x < P.S
    · exact (indicator_of_mem ((mem x hx).mpr h) F).trans (indicator_of_mem (iff.mpr h) (F ∘ northInv b)).symm
    · exact (indicator_of_notMem (mt (mem x hx).mp h) F).trans
        (indicator_of_notMem (mt iff.mp h) _).symm
  have coeff : 2 * Complex.normSq i.areaCoefficient = 1/2 := by
    norm_num [i,ChartIndex.areaCoefficient,Complex.normSq_apply]
  rw [setIntegral_congr_set eq,← integral_indicator ms,eg,coeff]
  change 1/2 * (∫ x in i.chart.target, G (i.chart.symm x) ∂windowHaar) = _
  rw [integral_congr_ae ae,integral_indicator (affine_meas _),
    Measure.restrict_restrict (affine_meas _),inter_eq_self_of_subset_left sub]

end Ricci5.Kummer.Forms.IndependentMarking
