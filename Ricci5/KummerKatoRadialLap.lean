import Ricci5.KummerKatoRadial

/-! # The radial Laplace operator and its action on the cutoff Newtonian pole -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

def lap (r a b : ℝ) := (1-1/r^4)*b + (3/r+1/r^5)*a

theorem raised_derivative (h : 1 < r) (p : HasDerivAt v a r) :
    HasDerivAt (raised v) (a*speed 1 r+v r*(2/r^5*radialLength 1 r)) r := by
  simpa only [raised,one_pow,mul_one,mul_comm (v r)] using! p.mul (speed_deriv one_pos h)

theorem radial_div (m : x ∈ chart 1) (h : HasDerivAt v a (x 0)) :
    divergence 1 (axial (raised v)) x = lap (x 0) (v (x 0)) a := by
  have q : 1 < x 0 := m.1
  have j := zero_lt_one.trans q
  have d := (disc_pos one_pos q).ne'
  have e : discRoot 1 (x 0) ^ 2 = (x 0)^4-1 := by
    rw [discRoot,Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ zero_le_one q.le 4)),one_pow]
  rw [axial_div m (raised_derivative q h)]
  unfold lap raised speed radialLength longRate middleRate radialRate
  field_simp
  rw [e]
  ring

def probe (n : ℕ) (r : ℝ) := cut (2*unit n) r * (1/r^2)
def probeD (n : ℕ) (r : ℝ) := (cutD (2*unit n) r - 2 * cut (2*unit n) r/r) * (1/r^2)
def probeDD (n : ℕ) (r : ℝ) :=
  (cutDD (2*unit n) r - 4 * cutD (2*unit n) r/r + 6 * cut (2*unit n) r/r^2) * (1/r^2)

theorem dp (n : ℕ) (p : 0 < r) : HasDerivAt (probe n) (probeD n r) r := by
  refine ((cut_deriv (2*unit n) r).mul
    ((hasDerivAt_const _ (1:ℝ)).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ p.ne'))).congr_deriv ?_
  simp only [probeD,Pi.div_apply,Pi.pow_apply]
  field_simp
  ring

theorem ddp (n : ℕ) (p : 0 < r) : HasDerivAt (probeD n) (probeDD n r) r := by
  have d := (cutD_deriv (2*unit n) r).sub (((cut_deriv (2*unit n) r).const_mul 2).div
    (hasDerivAt_id' r) p.ne')
  refine (d.mul ((hasDerivAt_const _ (1:ℝ)).div ((hasDerivAt_id' r).pow 2)
    (pow_ne_zero _ p.ne'))).congr_deriv ?_
  simp only [probeDD,Pi.div_apply,Pi.sub_apply,Pi.pow_apply]
  field_simp
  ring

end Ricci5.Kato
