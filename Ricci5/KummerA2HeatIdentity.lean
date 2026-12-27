import Ricci5.KummerA2Laplacian

/-! # Cancellation of the heat operator on a cutoff Gaussian -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {a : ℝ → ℝ} {P Q : E → ℝ} {z : Y}


def power (t : ℝ) := t ^ (-5/2 : ℝ)
def weighted (a : ℝ → ℝ) (t : ℝ) := a t * power t
def heat (a : ℝ → ℝ) := packet (weighted a)

theorem Lag.weighted (h : Lag a) : Lag (AxisHeat.weighted a) :=
  h.mul (b:=power) fun _ p => Real.contDiffAt_rpow_const_of_ne p.ne'

theorem Lag.heat (h : Lag a) : Band (AxisHeat.heat a) := h.weighted.band

theorem heat_apply (a : ℝ → ℝ) (z : Y) :
    heat a z = a z.1 * power z.1 * gaussian z := packet_apply _ _

theorem power_diff {t : ℝ} (h : 0 < t) : HasDerivAt power ((-5/2) * (power t / t)) t := by
  simpa only [one_mul,Real.rpow_sub_one h.ne'] using!
    (hasDerivAt_id' t).rpow_const (p:=(-5/2 : ℝ)) (Or.inl h.ne')

theorem weighted_diff (h : Lag a) (t : ℝ) :
    deriv (weighted a) t = weighted (deriv a) t + 5 * axisFactor (weighted a) t := by
  by_cases e : t ∈ window
  · have w := (h.smooth.differentiable (by simp) t).hasDerivAt.mul (power_diff (window_pos e))
    rw [show deriv (weighted a) t = _ from w.deriv]
    unfold axisFactor weighted
    ring
  rw [h.weighted.derivative.outside _ e,h.derivative.weighted.outside _ e,h.weighted.axis.outside _ e]
  ring

theorem heat_identity (h : Lag a) (z : Y) :
    pd none (heat a) z - lap (heat a) z = heat (deriv a) z := by
  rw [heat,packet_lap h.weighted,packet,pd_time h.weighted (.const _),heat,packet_apply]
  simp only [term,weighted_diff h,mul_one]
  ring

theorem power_four : power 4 = (2^5 : ℝ)⁻¹ := by
  have p : (4:ℝ) = (2:ℝ)^2 := by norm_num
  rw [power,p,←Real.rpow_natCast_mul (by norm_num)]
  rw [show (↑(2:ℕ):ℝ)*(-5/2) = -↑(5:ℕ) by norm_num,Real.rpow_neg (by norm_num),
    Real.rpow_natCast]

theorem heat_double {z : Y} (t : 0 ≤ z.1) :
    2^5 * heat a (δ 2 z) = a (4*z.1) * power z.1 * gaussian z := by
  have g : gaussian (δ 2 z) = gaussian z := by
    simp only [gaussian,argument,δ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    congr 2; ring
  rw [heat_apply,g]
  have p : power (4*z.1) = power 4 * power z.1 := Real.mul_rpow (by norm_num) t
  change 2^5 * (a (2^2*z.1) * power (2^2*z.1)*gaussian z) = _
  rw [show (2:ℝ)^2 = 4 by norm_num,p,power_four]
  ring

end Ricci5.Kummer.AxisHeat
