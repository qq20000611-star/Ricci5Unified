import Ricci5.KummerMarkFar
import Ricci5.KummerMarkScale

/-! # Exact normalization of the moving background and the shift -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.Residual (ray line ray_zero ray_tendsto)
variable [FlatShape]

omit [FlatShape] in
theorem turn_scaled (k : 0 < r) (b t : ℝ) :
    ALE.turn (r^2*b) (r^2*t) = ALE.turn b t := by
  rw [ALE.turn,ALE.turn,ALE.rad_sq,ALE.rad_sq,mul_pow,mul_pow,←mul_add,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (sq_nonneg _),mul_div_mul_left _ _ (sq_pos_of_pos k).ne']

theorem cover_scaled (k : 0 < r) (b : ℝ) (u : Spin) (x : C2) :
    ALE.coverShift (r^2*b) u (r • x) = r • ALE.coverShift b u x := by
  have h (b : ℝ) (x : C2) :
      ALE.coverShift b u x = ALE.orbit u x - ALE.tiltError b u x := by
    rw [←ALE.shift_error,sub_sub_cancel]
  rw [h,h,ALE.tiltError,ALE.tiltError,ALE.orbit_scale,ALE.orbit_scale,smul_sub,
    ALE.loss,ALE.loss,Annular.flatNorm_scale,turn_scaled k,smul_comm _ r]

theorem energy_scaled (k : 0 < r) (b : ℝ) (x j : C2) :
    ALE.uncutEnergy (r^2*b) (r • x) j = ALE.uncutEnergy b x j := by
  have t := ALE.uncut_scale one_pos x j b
  simp only [one_smul,one_pow,div_one] at t
  rw [ALE.uncut_scale k,t,show (r^2*b)^2/r^4 = b^2 by field_simp]

namespace Band
variable (h : Band v)
include h

theorem generator_scaled (k : 0 < r) (w : Spin) (x : C2) :
    generator (r^2 • v) (r^2 • w) (r • x) = r • generator v w x := by
  rw [generator,generator,back_scale v k,h.arm_scaled k,magnitude_scale v (sq_pos_of_pos k),
    spin_scale v w (sq_pos_of_pos k),cover_scaled k,map_smul,h.forward_scaled k,smul_sub]

theorem length_scaled (k : 0 < r) (x j : C2) :
    length (r^2 • v) (r • x) j = length v x j := by
  rw [length,length,back_scale v k,h.back_scaled k,magnitude_scale v (sq_pos_of_pos k),
    energy_scaled k]

end Band

end Ricci5.Mark
