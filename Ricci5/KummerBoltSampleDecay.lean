import Ricci5.KummerBoltSampleProbe

/-! # Uniform inverse-radius decay of the rescaled sample on the entire cylinder -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltSample

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas (J Fibre Tensor live assign)
open EguchiHanson EguchiHanson.Link PeriodMoments.QuaternionFrame
open Microscope (Focus atTime angle)
open SpanGauge (Budget price)
open BoltRate (span unit)
open AxialFamily (patch fits)
open scoped RealInnerProductSpace
variable [FlatShape] {L : Setup} {a : Panel.Stage L} {f : Focus a}
    {b : Tip} {d : Bool} {U : Tensor} {M c s r : ℝ} {p q : C2} {w : OpenChart}

open BoltProfile (pos)
open BoltMoment (mask model probe)
open MeasureTheory

theorem local_norm (k : 0 ≤ M) (m : Budget c a U M) (l : weight f w ≠ 0) (b : Tip) :
    ‖BoltProfile.field (coeff c f b U) w‖ ≤ 4*(1600*M / span (pos w)) := by
  obtain ⟨h,v⟩ := supported l
  have t := bound k m h v b false
  have d : 0 ≤ 1600*M / span (pos w) := div_nonneg (by positivity) (BoltRate.pos _).le
  refine BoltColumns.norm_le (BoltColumns.point w 3)
    (A:=BoltProfile.mat w (coeff c f b U false (pos w))) d ?_
  intro i j
  exact t (BoltProfile.physical_unit f.direction w i).le (BoltProfile.physical_unit f.direction w j).le

theorem decay (k : 0 ≤ M) (m : Budget c a U M) (f : Focus a) (b : Tip) (w : OpenChart) :
    ‖draw c f b U w‖ ≤ 25600*M * distanceR 1 w ^ (-(1:ℝ)) := by
  have d : 0 < distanceR 1 w := one_pos.trans (distanceR_gt one_pos w)
  rw [draw_eq,Real.rpow_neg_one,←div_eq_mul_inv]
  by_cases l : weight f w = 0
  · rw [l,zero_smul,norm_zero]
    positivity
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul (weight_bound f w) (local_norm k m l b) (norm_nonneg _) (by norm_num)).trans ?_
  have s := BoltRate.pos (pos w)
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ s d]
  nlinarith [mul_le_mul_of_nonneg_right (BoltProfile.near w) k]

end Ricci5.BoltSample
