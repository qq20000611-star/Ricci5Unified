import Ricci5.KummerALEModes

/-! # The scale derivative of the normalized Gram density integrates to zero -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm

def signedMass (a r : ℝ) := radialEnergy a r * (1 - 2*a^4/r^4)
def high (a r : ℝ) := 8*Real.pi^2*a^8 * r^(-9:ℤ)

theorem split_mass (a r : ℝ) : signedMass a r = radialEnergy a r - high a r := by
  unfold signedMass radialEnergy high
  by_cases h : r = 0
  · simp [h]
  norm_num [_root_.zpow_neg]
  field_simp
  ring

theorem high_integrable (ha : 0 < a) : IntegrableOn (high a) (Ioi a) := by
  have k : IntegrableOn (fun r : ℝ => r^(-9:ℤ)) (Ioi a) := by
    simpa only [Real.rpow_intCast] using integrableOn_Ioi_rpow_of_lt
      (a:=((-9:ℤ):ℝ)) (by norm_num) ha
  exact k.const_mul _

theorem signed_integrable (ha : 0 < a) : IntegrableOn (signedMass a) (Ioi a) := by
  rw [show signedMass a = radialEnergy a - high a from funext (split_mass a)]
  exact (radialEnergy_integrable ha).sub (high_integrable ha)

theorem high_tail (a : ℝ) (h : 0 < r) :
    ∫ y in Ioi r, high a y = Real.pi^2*(a/r)^8 := by
  have hi := integral_Ioi_rpow_of_lt (a := ((-9:ℤ):ℝ)) (by norm_num) h
  rw [show ((-9:ℤ):ℝ)+1 = ((-8:ℤ):ℝ) by norm_num] at hi
  simp only [Real.rpow_intCast] at hi
  unfold high
  rw [integral_const_mul,hi]
  norm_num [_root_.zpow_neg]
  field_simp [h.ne']

theorem signed_zero (ha : 0 < a) : ∫ r in Ioi a, signedMass a r = 0 := by
  simp_rw [split_mass]
  rw [integral_sub (radialEnergy_integrable ha) (high_integrable ha),
    radialEnergy_tail a ha,high_tail a ha,div_self ha.ne']
  norm_num

end Ricci5.ALE
