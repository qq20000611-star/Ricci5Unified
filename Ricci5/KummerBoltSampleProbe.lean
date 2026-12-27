import Ricci5.KummerBoltSampleControl
import Ricci5.KummerBoltMomentMask

/-! # The normalized sample is an actual cap reading at every finite scale -/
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

def draw (c : ℝ) (f : Focus a) (b : Tip) (U : Tensor) :=
  probe f.mass (price c f f.mass) (CapRead.field patch b U f.t f.u)

def weight (f : Focus a) (w : OpenChart) :=
  mask f.mass (distanceR f.mass w) * CapRead.keep patch (CapScale.dilate f.mass (pos w))

theorem draw_eq (c : ℝ) (f : Focus a) (b : Tip) (U : Tensor) (w : OpenChart) :
    draw c f b U w = weight f w • BoltProfile.field (coeff c f b U) w := by
  rw [draw,probe,BoltMoment.read f.positive fits,weight,BoltProfile.field,coeff]
  unfold BoltProfile.map
  simp only [ContinuousLinearMap.comp_apply,map_smul,smul_smul]
  rw [mul_comm _ (price c f f.mass),mul_assoc]
  rfl

theorem weight_bound (f : Focus a) (w : OpenChart) : |weight f w| ≤ 2 := by
  rw [weight,abs_mul]
  exact (mul_le_mul_of_nonneg_left (BoltMoment.keep_bound _ _) (abs_nonneg _)).trans
    (by rw [mul_one]; exact BoltMoment.mask_bound _ _)

theorem supported (h : weight f w ≠ 0) :
    span (pos w)*f.mass ≤ 4*Real.sqrt f.mass ∧ CapScale.dilate f.mass (pos w) ∈ affineDomain := by
  unfold weight at h
  have l := left_ne_zero_of_mul h
  have r := right_ne_zero_of_mul h
  constructor
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (BoltMoment.span_le w) f.positive.le).trans
      (BoltMoment.mask_range f.positive l)
  by_contra e
  exact r (CapRead.off fits e).self_of_nhds

end Ricci5.BoltSample
