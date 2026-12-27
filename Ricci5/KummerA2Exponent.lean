import Ricci5.KummerA2Gaussian

/-! # Differentiate the Gaussian at strictly positive lag -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {a : ℝ → ℝ} {P Q : E → ℝ} {z : Y}


theorem Lag.local_zero (h : Lag a) (e : z.1 ∉ window) (P : E → ℝ) :
    term a P =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(continuous_fst.tendsto z).eventually (h.off e)] with w hw
  simp [term,hw]

theorem smooth_term (h : Lag a) (p : Poly P) : ContDiff ℝ ∞ (term a P) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases e : y.1 ∈ window
  · have t := (window_pos e).ne'
    have v : ContDiffAt ℝ ∞ argument y :=
      (contDiffAt_snd.norm_sq ℝ).div (contDiffAt_const.mul contDiffAt_fst)
        (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) t)
    exact ((h.smooth.comp contDiff_fst).contDiffAt.mul v.neg.exp).mul
      (p.smooth.comp contDiff_snd).contDiffAt
  exact contDiffAt_const.congr_of_eventuallyEq (h.local_zero e P)

theorem exp_deriv (u : Y) (t : z.1 ≠ 0) :
    HasDerivAt (fun s => gaussian (line z u s))
      (gaussian z * (u.1 * ‖z.2‖^2 / (4*z.1^2) - ⟪z.2,u.2⟫/(2*z.1))) 0 := by
  have x : HasDerivAt (fun s => (line z u s).2) u.2 0 := (line_diff _ _ _).snd
  have y : HasDerivAt (fun s => (line z u s).1) u.1 0 := (line_diff _ _ _).fst
  have d := (x.norm_sq.div (y.const_mul 4) (by simp [t])).neg.exp
  simp only [Pi.neg_apply,Pi.div_apply,line_zero] at d
  refine d.congr_deriv ?_
  unfold gaussian argument
  congr 1
  field_simp
  ring

theorem off_deriv (h : Lag a) (e : z.1 ∉ window) (P : E → ℝ) (i : Dir) :
    pd i (term a P) z = 0 := by
  rw [pd,(h.local_zero e P).fderiv_eq]
  simp

end Ricci5.Kummer.AxisHeat
