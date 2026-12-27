import Ricci5.KummerBoltRateIntrinsic

/-! # The parabolic budget controls each finite cap at its marked time -/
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

def coeff (c : ℝ) (f : Focus a) (b : Tip) (U : Tensor) (d : Bool) (p : C2) :=
  price c f f.mass • Reframe.record f.mass b d U f.t f.u p

theorem value (g : Budget c a U M) (f : Focus a) (h : SpanGauge.Range f r q)
    (b : Tip) (d : Bool) (j : J) :
    |price c f r * Reframe.record r b d U f.t f.u q j| ≤ M := by
  have l := g f r q h b d j
  rw [SpanGauge.amount,SpanGauge.total] at l
  have v := le_trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))) l
  have t : r ≠ 0 := ne_of_gt (by linarith [h.lo,f.positive])
  simpa only [SpanGauge.sampleField,atTime,angle,Reading.center,PiLp.zero_apply,mul_zero,add_zero,
    mul_div_cancel₀ _ (pow_ne_zero 2 t),add_sub_cancel] using v

theorem valid (f : Focus a) (h : span p*f.mass ≤ 4*Real.sqrt f.mass) (l : ‖p.1‖ ≤ 1) :
    SpanGauge.Range f (span p*f.mass) (unit p) := by
  have m := BoltRate.ring l
  refine ⟨?_,?_,m.bound,fun a => m.unit ?_⟩
  · nlinarith [m.radius,f.positive]
  · linarith [Real.sqrt_nonneg f.mass]
  exact lt_of_mul_lt_mul_right (by linarith [f.positive] : 2*f.mass < span p*f.mass) f.positive.le

end Ricci5.BoltSample
