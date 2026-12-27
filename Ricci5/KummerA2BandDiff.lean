import Ricci5.KummerA2Exponent

/-! # The closed differentiation rules for space and time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {a : ℝ → ℝ} {P Q : E → ℝ} {z : Y}


def axisFactor (a : ℝ → ℝ) (t : ℝ) := a t * (-1/(2*t))
def lagFactor (a : ℝ → ℝ) (t : ℝ) := a t * (1/(4*t^2))

theorem Lag.axis (h : Lag a) : Lag (axisFactor a) :=
  h.mul (b:=fun t => -1/(2*t)) fun t p => by fun_prop (disch:=positivity)
theorem Lag.lag (h : Lag a) : Lag (lagFactor a) :=
  h.mul (b:=fun t => 1/(4*t^2)) fun t p => by fun_prop (disch:=positivity)

theorem pd_time (h : Lag a) (p : Poly P) :
    pd none (term a P) =
      fun z => term (deriv a) P z + term (lagFactor a) (fun x => ‖x‖^2 * P x) z := by
  funext z
  by_cases t : z.1 ∈ window
  · have da := (h.smooth.differentiable (by simp) z.1).hasDerivAt
    have dt := da.scomp_of_eq (0:ℝ) (line_diff z (dir none) 0).fst (by simp)
    have e := (dt.mul (exp_deriv (dir none) (window_pos t).ne')).mul_const (P z.2)
    simp only [Function.comp_apply,line_zero,dir,one_smul,inner_zero_right,zero_div,sub_zero,
      one_mul] at e
    apply pd_eq (smooth_term h p)
    have j (s : ℝ) : (line z (dir none) s).2 = z.2 := by simp [dir,line]
    simp only [term,j,dir,lagFactor] at *
    refine e.congr_deriv ?_
    ring
  simp only [off_deriv h t,term,h.derivative.outside _ t,h.lag.outside _ t,zero_mul,add_zero]

theorem pd_space (h : Lag a) (p : Poly P) (i : Ix)
    (r : ∀ x, HasDerivAt (fun s : ℝ => P (x+s•e i)) (Q x) 0) :
    pd (some i) (term a P) =
      fun z => term a Q z + term (axisFactor a) (fun x => ⟪x,e i⟫ * P x) z := by
  funext z
  by_cases t : z.1 ∈ window
  · have u := (((exp_deriv (dir (some i)) (window_pos t).ne').const_mul (a z.1)).mul (r z.2))
    simp only [dir,line_zero,zero_smul,add_zero,zero_mul,zero_div,zero_sub] at u
    apply pd_eq (smooth_term h p)
    have j (s : ℝ) : (line z (dir (some i)) s).1 = z.1 := by simp [dir,line]
    simp only [term,j,axisFactor]
    refine u.congr_deriv ?_
    ring
  simp only [off_deriv h t,term,h.outside _ t,h.axis.outside _ t,zero_mul,add_zero]

end Ricci5.Kummer.AxisHeat
