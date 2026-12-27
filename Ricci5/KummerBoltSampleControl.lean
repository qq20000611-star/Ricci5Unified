import Ricci5.KummerBoltSampleBudget

/-! # Uniform intrinsic control on the full support of the kernel probes -/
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

theorem column (f : Focus a) (b : Tip) (U : Tensor) (p : C2) (d : Bool) (j : J) (c : ℝ) :
    span p * AxialRate.column (span p) j (coeff c f b U d p) =
      price c f (span p * f.mass) *
        Reframe.record (span p * f.mass) b d U f.t f.u (unit p) j := by
  change span p * assign (CapLens.frame (span p))
    (price c f f.mass • Reframe.record f.mass b d U f.t f.u p) j = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,Reframe.record,←ProductAtlas.assign_comp,Reframe.frames,
    mul_comm f.mass,Reframe.record,←mul_assoc,price,price,←mul_div_assoc]
  rw [show CapScale.dilate f.mass p = CapScale.dilate (span p * f.mass) (unit p) by
    conv => lhs; arg 2; rw [BoltRate.recover p]
    rw [Reframe.dilate_comp,mul_comm]]

theorem local_bound (k : 0 ≤ M) (g : Budget c a U M)
    (h : span p*f.mass ≤ 4*Real.sqrt f.mass) (l : ‖p.1‖ ≤ 1) (b : Tip) (d : Bool) :
    BoltRate.Test f.face p (coeff c f b U d p) (1600*M / span p) := by
  have e := BoltRate.pos p
  rw [mul_div_assoc]
  refine BoltRate.apply (Mark.allowed f.direction) f.direction.1 l ?_ (div_nonneg k e.le)
  intro j
  rw [le_div_iff₀ e,mul_comm,←abs_of_pos e,←abs_mul]
  rw [abs_of_pos e,column]
  exact value g f (valid f h l) b d j

theorem bound (k : 0 ≤ M) (g : Budget c a U M)
    (h : span p*f.mass ≤ 4*Real.sqrt f.mass) (m : CapScale.dilate f.mass p ∈ affineDomain)
    (b : Tip) (d : Bool) :
    BoltRate.Test f.face p (coeff c f b U d p) (1600*M / span p) := by
  by_cases l : ‖p.1‖ ≤ 1
  · exact local_bound k g h l b d
  have r : p.1 ≠ 0 := by intro n; simp [n] at l
  have e : span (affineChange p) = span p := by rw [span,radiusSq_change r,span]
  have q : ‖(affineChange p).1‖ ≤ 1 := by
    change ‖p.1⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (not_le.mp l).le
  rw [←e]
  refine BoltRate.Test.swap r ?_ (local_bound k g (by rw [e]; exact h) q b (!d))
  rw [coeff,Reframe.switch f.positive m r,coeff,map_smul]
  rfl

end Ricci5.BoltSample
