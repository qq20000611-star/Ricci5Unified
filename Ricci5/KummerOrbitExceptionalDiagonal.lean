import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitExceptionalDescent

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


open Hopf FlatHodge
open private cover cover_preserves wrap_preserves cube denom_in_cube from Ricci5.KummerGlobalVolume

theorem seedSquare_continuous (M : IndependentMarking) (b : Tip) : Continuous (M.seedSquare b) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let F := M.atlas.frame y
  let i := F.index
  let : Nonempty i.domain := ⟨F.parameter⟩
  have hy : y ∈ i.chart.source := F.in_source
  have ha : y ∈ i.active M.atlas.S := M.atlas.frame_active y
  let f := fun z => M.exceptionalSeed b i (i.chart z)
  have cf : ContinuousAt f y := (M.exceptional_closed b i).1.continuous.continuousAt.comp
    (i.chart.continuousAt hy)
  have t : ContinuousAt (fun z => formPfCross (f z) (f z) /
      (2 * Complex.normSq i.areaCoefficient)) y :=
    (cross_continuous.continuousAt.comp (cf.prodMk_nhds cf)).div_const _
  apply t.congr_of_eventuallyEq
  filter_upwards [i.chart.open_source.mem_nhds hy,(i.active_open M.atlas.S).mem_nhds ha] with z hz h
  obtain ⟨p,rfl⟩ := i.source_rep hz
  rw [M.seedSquare_frame b (i.atParam p) h]
  simp only [f,i.chart_param]
  rfl

theorem coneSeed_integrable (M : IndependentMarking) (b : Tip) :
    Integrable (fun x => formPf (M.coneSeed b x)) windowHaar := by
  by_contra hn
  have a := integral_undef hn
  unfold coneSeed at a
  rw [cone_seed_square_integral] at a
  norm_num at a

theorem seedSquare_on_cube (M : IndependentMarking) (b : Tip) (v : Source)
    (hv : v ∈ cube) (nz : v ≠ 0) :
    M.seedSquare b (cover (halfPeriod b + wrap v)) = formPf (M.coneSeed b (windowLinear v)) := by
  have f : flatNorm (windowLinear v) = mass v := flat_mass v
  by_cases sm : mass v ≤ 2*(M.tip b).scale.S
  · have hx : flatNorm (windowLinear v) < coreRadius^2 :=
      f.trans_lt ((sm.trans_lt (M.tip b).scale.fit).trans (by core_bound))
    have ne : windowLinear v ≠ 0 := (map_ne_zero_iff windowLinear windowLinear.injective).mpr nz
    obtain ⟨i,hi⟩ : ∃ i, lead i (windowLinear v) ≠ 0 := by
      by_contra! h
      exact ne (Prod.ext (h false) (h true))
    have e : periods (windowLinear v) = wrap v := congrArg wrap (pair_first_second v)
    rw [←e]
    exact M.seedSquare_encode b i hi hx
  · have off : cover (halfPeriod b + wrap v) ∉ closedCore (M.tip b).scale.S b := by
      change ¬(‖halfPeriod b + (halfPeriod b + wrap v)‖ ≤ gateRadius/2 ∧
        denomAt (halfPeriod b + (halfPeriod b + wrap v)) ≤ 2*(M.tip b).scale.S)
      rw [half_center]
      rintro ⟨h,k⟩
      exact sm ((denom_in_cube hv h).symm.trans_le k)
    rw [M.seedSquare_outside b off,M.coneSeed_outside b (lt_of_not_ge (by rwa [f]))]
    simp [formPf,pf]

theorem seedIntersection_diagonal (M : IndependentMarking) (b : Tip) :
    M.seedIntersection b b = -1/2 := by
  let φ := fun v : Source => cover (halfPeriod b + wrap v)
  have mp : MeasurePreserving φ (volume.restrict cube) flatMeasure :=
    cover_preserves.comp ((measurePreserving_add_left volume (halfPeriod b)).comp wrap_preserves)
  have ms : MeasurableSet cube := latticeCell_measurable
  have ne : ∀ᵐ v ∂(volume : Measure Source), v ≠ 0 := by simp [ae_iff]
  change (∫ y, M.seedSquare b y ∂flatMeasure) = _
  calc
    _ = ∫ v in cube, M.seedSquare b (φ v) := by
      rw [←mp.map_eq]
      exact integral_map mp.measurable.aemeasurable (M.seedSquare_continuous b).aestronglyMeasurable
    _ = ∫ v in cube, formPf (M.coneSeed b (windowLinear v)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ms,ae_restrict_of_ae ne] with v hv hn
      exact M.seedSquare_on_cube b v hv hn
    _ = ∫ v : Source, formPf (M.coneSeed b (windowLinear v)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv
      have h : 2*(M.tip b).scale.S < flatNorm (windowLinear v) := by
        rw [show flatNorm (windowLinear v) = mass v from flat_mass v]
        by_contra! lt
        apply hv
        apply core_latticeCell
        apply (pi_norm_le_iff_of_nonneg coreRadius_pos.le).mpr
        intro i
        have small := sq_lt_sq.mp ((component_le_mass v i).trans_lt (lt.trans_lt (M.tip b).scale.fit))
        rw [Real.norm_eq_abs]
        exact small.le.trans ((abs_of_pos (half_pos coreRadius_pos)).trans_le
          (half_le_self coreRadius_pos.le))
      rw [M.coneSeed_outside b h]
      simp [formPf,pf]
    _ = ∫ x, formPf (M.coneSeed b x) ∂windowHaar :=
      (integral_map windowLinear.continuous.aemeasurable
        (M.coneSeed_integrable b).aestronglyMeasurable).symm
    _ = _ := M.cone_seed_square_integral b

theorem seedIntersection_eq (M : IndependentMarking) (b c : Tip) :
    M.seedIntersection b c = if b = c then -1/2 else 0 := by
  split
  · subst c
    exact M.seedIntersection_diagonal b
  · exact M.seedIntersection_off ‹_›

end Ricci5.Kummer.Forms.IndependentMarking
