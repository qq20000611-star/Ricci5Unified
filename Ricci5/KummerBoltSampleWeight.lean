import Ricci5.KummerBoltSampleProbe

/-! # Both localizations become identically one in any fixed observation neighborhood -/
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

theorem interior {I : Type*} {l : Filter I} {A : I → ℝ} {W : I → OpenChart}
    (h : Tendsto A l (𝓝 0)) (k : ∀ᶠ i in l, 0 < A i) (p : Tendsto W l (𝓝 w)) :
    ∀ᶠ i in l, mask (A i) (distanceR (A i) (W i)) *
      CapRead.keep patch (CapScale.dilate (A i) (pos (W i))) = 1 := by
  have y := (radius_cont one_pos).continuousAt.tendsto.comp p
  have a : Tendsto (fun i => Real.sqrt (A i)*distanceR 1 (W i)) l (𝓝 0) := by
    simpa using h.sqrt.mul y
  have r : Continuous (fun x => radiusSq (pos x)) := by
    have b := BoltProfile.pos_cont
    unfold radiusSq CapMetric.weight
    exact b.snd.norm.mul (continuous_const.add (Complex.continuous_normSq.comp b.fst))
  have b : Tendsto (fun i => A i ^ 2 * radiusSq (pos (W i))) l (𝓝 0) := by
    simpa using (h.pow 2).mul (r.continuousAt.tendsto.comp p)
  filter_upwards [k,a.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    b.eventually (gt_mem_nhds fits.pos)] with i m a₀ b₀
  rw [CapRead.full fits (by rw [CapScale.dilate_radius]; exact b₀.le),mul_one,mask]
  have f : VolumeRead.opening (A i^2) = Real.sqrt (A i) := by
    rw [VolumeRead.opening,Real.sqrt_sq m.le]
  rw [f,distance_scale]
  apply ExactCut.full (Real.sqrt_pos.mpr m)
  have t := mul_le_mul_of_nonneg_left a₀.le (Real.sqrt_nonneg (A i))
  rw [←mul_assoc,Real.mul_self_sqrt m.le] at t
  linarith

end Ricci5.BoltSample
