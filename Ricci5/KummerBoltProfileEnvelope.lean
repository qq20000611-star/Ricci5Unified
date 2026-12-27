import Ricci5.KummerBoltProfileRadial

/-! # Uniform cubic bounds measured in the Euler radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltProfile

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J live value assign)
open AxisHeat (E Y)
open AxialRate (velocity first accel)
variable {V : ALE.Spin} {U : Bool → J → AxisHeat.Field}
    {p q : C2} {d : Bool} {x y m : Space4} {t u T M r : ℝ}
open EguchiHanson.AngularForms EguchiHanson.AngularForms.FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open BoltTensor (Data sectionAt H matrix)
open scoped Matrix.Norms.Elementwise
variable {S : Data} {i j : Fin 4} {w : OpenChart}
    {D : (J → AxisHeat.Field) → Y → ProductAtlas.Fibre}

variable [FlatShape]

theorem cubic (h : 0 ≤ M) (w : OpenChart) :
    4 * (1600*M / BoltRate.span (pos w)^3) ≤ envelope 1 1 (51200*M) w := by
  have d : 0 < distanceR 1 w := one_pos.trans (distanceR_gt one_pos w)
  have s := BoltRate.pos (pos w)
  have l := pow_le_pow_left₀ d.le (near w) 3
  change _ ≤ 51200*M * (distanceR 1 w)^(-((1:ℝ)+2))
  rw [Real.rpow_neg d.le,show (1:ℝ)+2=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ←div_eq_mul_inv,←mul_div_assoc]
  rw [div_le_div_iff₀ (pow_pos s _) (pow_pos d _)]
  nlinarith [mul_le_mul_of_nonneg_left l h]

end Ricci5.BoltProfile
