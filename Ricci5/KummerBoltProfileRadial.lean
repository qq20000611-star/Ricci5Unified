import Ricci5.KummerBoltProfileLocal

/-! # Comparison with the intrinsic transverse radius -/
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

theorem quartic (w : OpenChart) :
    radiusSq (pos w) ^ 2 = distanceR 1 w ^ 4 - 1 := by
  have a := EHBolt.euler_radius_sq one_pos (BoltColumns.mem w)
  rw [one_pow] at a
  rw [pos,raw,BoltFrame.point_north]
  exact a

theorem near (w : OpenChart) : distanceR 1 w ≤ 2 * BoltRate.span (pos w) := by
  let s := BoltRate.span (pos w)
  have b : 1 ≤ s := BoltRate.one _
  have h : 1 ≤ s^4 := one_le_pow₀ b
  have d : radiusSq (pos w) ^ 2 ≤ s^4 := by
    have m : Real.sqrt (radiusSq (pos w)) ≤ s := le_max_right _ _
    calc
      _ = (Real.sqrt (radiusSq (pos w)))^4 := by
        rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (radiusSq_nonneg _)]
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) m _
  by_contra! l
  have f := pow_lt_pow_left₀ l (show 0 ≤ 2*s by linarith) (by decide : (4:ℕ) ≠ 0)
  rw [quartic] at d
  nlinarith

end Ricci5.BoltProfile
