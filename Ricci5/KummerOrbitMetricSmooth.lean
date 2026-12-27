import Ricci5.KummerOrbitMetricNormalize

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


variable {B : ChartTriple}

theorem remove_smooth {X Y : ChartTriple → Two}
    (a : ContDiffAt ℝ ∞ X B) (b : ContDiffAt ℝ ∞ Y B) (p : 0 < formPf (X B)) :
    ContDiffAt ℝ ∞ (fun Z => removeSlot (X Z) (Y Z)) B := by
  have q := pf_smooth.contDiffAt.comp B a
  exact b.sub (((((pf_smooth.contDiffAt.comp B (b.add a)).sub
    (pf_smooth.contDiffAt.comp B b)).sub q).div (contDiffAt_const.mul q)
      (mul_pos (by norm_num : (0:ℝ) < 2) p).ne').smul a)

theorem DefiniteFrame.orth_smooth (h : DefiniteFrame B) : ContDiffAt ℝ ∞ orthFrame B := by
  have e (i : Fin 3) : ContDiffAt ℝ ∞ (fun Z : ChartTriple => Z i) B :=
    (contDiffAt_pi.mp contDiffAt_id) i
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact e 0
  · exact remove_smooth (e 0) (e 1) (h 0)
  · exact remove_smooth (remove_smooth (e 0) (e 1) (h 0)) (remove_smooth (e 0) (e 2) (h 0)) (h 1)

theorem definite_open : IsOpen {B : ChartTriple | DefiniteFrame B} := by
  apply isOpen_iff_mem_nhds.mpr
  intro B h
  have p : DefiniteFrame B := h
  exact eventually_all.mpr fun i => ((pf_smooth.continuous.continuousAt.comp
    (contDiffAt_pi.mp p.orth_smooth i).continuousAt).eventually (lt_mem_nhds (p i)))

theorem pfGram_det_smooth : ContDiff ℝ ∞ (fun Z : ChartTriple => (pfGram Z).det) := by
  have e (i : Fin 3) : ContDiff ℝ ∞ (fun Z : ChartTriple => Z i) :=
    contDiff_pi.mp contDiff_id i
  have q (i j : Fin 3) : ContDiff ℝ ∞ (fun Z => pfGram Z i j) :=
    (((pf_smooth.comp ((e i).add (e j))).sub (pf_smooth.comp (e i))).sub
      (pf_smooth.comp (e j))).div_const _
  simp only [det_fin_three]
  repeat' first | exact q _ _ | apply ContDiff.sub | apply ContDiff.add | apply ContDiff.mul

theorem DefiniteFrame.frame_smooth (h : DefiniteFrame B) : ContDiffAt ℝ ∞ canonicalFrame B := by
  have v : ContDiffAt ℝ ∞ canonicalVolume B :=
    pfGram_det_smooth.contDiffAt.rpow_const_of_ne h.det_pos.ne'
  apply contDiffAt_pi.mpr
  intro i
  have a := contDiffAt_pi.mp h.orth_smooth i
  exact ((v.div (pf_smooth.contDiffAt.comp B a) (h i).ne').sqrt
    (div_pos h.volume_pos (h i)).ne').smul a

theorem DefiniteFrame.raw_smooth (h : DefiniteFrame B) (x y : C2) :
    ContDiffAt ℝ ∞ (fun Z => wedgeMetric (canonicalFrame Z) x y) B := by
  have rd (j : Fin 3) (v w : C2) : ContDiffAt ℝ ∞ (fun Z => canonicalFrame Z j ![v,w]) B :=
    (frameRead j v w).contDiff.contDiffAt.comp B h.frame_smooth
  have sl (A : Two) (v w : C2) : twoSlot A v w = A ![v,w] := rfl
  unfold wedgeMetric
  apply ContDiffAt.div
  case hx => exact h.normal_unit.pos.ne'
  all_goals
    simp only [wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
      simpleTwo_eval,sl]
    repeat' first | exact rd _ _ _ | apply ContDiffAt.neg | apply ContDiffAt.add | apply ContDiffAt.sub | apply ContDiffAt.mul

theorem DefiniteFrame.metric_smooth (h : DefiniteFrame B) (x y : C2) :
    ContDiffAt ℝ ∞ (fun Z => canonicalMetric Z x y) B := by
  apply (contDiffAt_const (c:=wedgeSign (canonicalFrame B)) |>.mul
    (h.raw_smooth x y)).congr_of_eventuallyEq
  have c := (h.raw_smooth (1,0) (1,0)).continuousAt
  rcases lt_or_gt_of_ne (h.normal_unit.nonzero (x:=(1,0)) (by simp)) with e|e
  · filter_upwards [c.eventually (gt_mem_nhds e)] with z hz
    rw [canonicalMetric,tripleMetric_apply,wedgeSign,wedgeSign,ite_eq_right (not_lt_of_ge (le_of_lt hz)),
      ite_eq_right (not_lt_of_ge e.le)]
  · filter_upwards [c.eventually (lt_mem_nhds e)] with z hz
    rw [canonicalMetric,tripleMetric_apply,wedgeSign,wedgeSign,ite_eq_left hz,ite_eq_left e]

end Ricci5.Kummer.Forms.IndependentMarking
