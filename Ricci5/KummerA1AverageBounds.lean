import Ricci5.KummerA1Cancellation

/-! # Uniform scaled gradient bounds for a Hölder input -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


variable [OpenD D]

theorem Sampling.x_major (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (g : H D' a F) (i : Ix) :
    Major D (fun z => |u z|^a) (u * X i (avg u K F)) := by
  have m := ((s.cancel k f g (some 0)).smul (unit (some i) 0)).sub
    (((s.cancel k.sigma f g (some 0)).add
      ((s.cancel k.time f g none).smul 2)).smul (X i u 0))
  exact m.congr (fun _ j => (s.scaled_dx k f i j).symm)

theorem Sampling.t_major (s : Sampling D D' u) (k : Weight K) (f : Smooth D' F)
    (g : H D' a F) :
    Major D (fun z => |u z|^a) (u * Dt (u * avg u K F)) := by
  refine (s.cancel k f g none).congr (fun z j => ?_)
  rw [Pi.mul_apply,s.u_dt k f j,Pi.mul_apply,←mul_assoc,←sq]
  exact (s.byTime k f j).symm

omit [OpenD D] in
theorem weight_quot {v q C h : ℝ} (p : Fraction a) (c : 0 ≤ C)
    (d : 0 < h) (e : h ≤ |v|) (j : |v*q| ≤ C*|v|^a) :
    |q| ≤ C*h^(a-1) := by
  have b := d.trans_le e
  rw [abs_mul,mul_comm] at j
  refine (le_div_iff₀ b).mpr j |>.trans ?_
  rw [mul_div_assoc,←Real.rpow_sub_one b.ne']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos d e (by linarith [p.lt])) c

omit [OpenD D] in
theorem weight_step {h : ℝ} (a : ℝ) (d : 0 < h) : h^(a-1) * h = h^a := by
  rw [Real.rpow_sub_one d.ne',div_mul_cancel₀ _ d.ne']

end Ricci5.Kummer.AxisChart
