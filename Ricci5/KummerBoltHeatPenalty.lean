import Ricci5.KummerBoltHeatSubheat

/-! # The vertical second derivative costs exactly twice the penalty coefficient -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltHeat

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open BoltFrame (encode)
open BoltScalar (roof)
open Spatial (standard)
variable {p : C2} {i : Bool} {V : ALE.Spin} {f : Quantity} {w : Space Space4}
  {s T t l u L η D δ z₀ z : ℝ}

variable [FlatShape]
namespace Subheat
variable (h : Subheat V T f)
include h

theorem gap (a : t ≤ T) (i : Bool) (m : IsLocalMax (penalty η δ z₀ (view f t i)) w)
    (e : 0 < η) : diffusion V (view f t i) w + η*16 - δ*2 ≤ 0 := by
  have y : ContDiff ℝ 2 (roof ∘ v) := BoltScalar.smooth.comp v.contDiff
  have b : ContDiff ℝ 2 (fun x : Space Space4 => (x.1-z₀)^2) := by fun_prop
  have d := h.smooth t a i
  have q : ContDiff ℝ 2 (view f t i + η • (roof ∘ v)) := d.add (contDiff_const.smul y)
  have j : ContDiff ℝ 2 (penalty η δ z₀ (view f t i)) := q.add (contDiff_const.smul b)
  have r := BoltFrame.metric_regular h.band
  have p := CovariantScalar.at_peak (standard 4).axial (CovariantScalar.geometry r w)
    j.contDiffAt m
  unfold penalty at p
  rw [CovariantScalar.add _ _ _ q b,CovariantScalar.add _ _ _ d y,
    CovariantScalar.product_lap r _ _ BoltScalar.smooth,CovariantScalar.axial_lap r] at p
  unfold diffusion
  linarith only [p,mul_le_mul_of_nonneg_left (BoltScalar.bound h.band h.unit (standard 4) w.2) e.le]

end Subheat

end Ricci5.BoltHeat
