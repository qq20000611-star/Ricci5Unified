import Ricci5.KummerA1AverageHolder

/-! # The extra time seminorm of a degree-one extension -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D' : Set Y}


theorem path_still {t : ℝ} (e : y.2=z.2) : (path z y t).2 = z.2 := by
  simp [path,line,e]

theorem Sampling.u_tick (s : Sampling (cyl S T R) D' u) (k : Weight K)
    (p : Fraction a) (f : Reg D' a 0 F) : Kt (cyl S T R) a (u * avg u K F) := by
  obtain ⟨M,m,g⟩ := (s.avg_reg0 k p f).h
  obtain ⟨C,c,q⟩ := s.t_major k f.smooth f.h
  apply Kt.of_bound (C:=M+C)
  intro z x y l h d t e
  rw [Real.rpow_add d,Real.rpow_one,add_mul]
  by_cases b : |u z| ≤ h
  · rw [Pi.mul_apply,Pi.mul_apply,s.toScale.same e,←mul_sub,abs_mul]
    have v := mul_le_mul b (g x l d t) (abs_nonneg _) d.le
    nlinarith [mul_pos c (show 0 < h * h^a by positivity)]
  have j := ((s.toScale.reg p S T R 0).mul (s.avg_reg0 k p f)).smooth
  have i := j.time (cyl_convex _ _ _) x l e (C:=C*h^(a-1)) (fun r u₀ =>
    weight_quot p c.le d (by rw [s.toScale.same (path_still e)]; exact le_of_not_ge b)
      (q _ (path_in (cyl_convex _ _ _) x l u₀)))
  have a₁ := i.trans (mul_le_mul_of_nonneg_left t.time (by positivity))
  rw [sq,←mul_assoc,mul_assoc C,weight_step _ d] at a₁
  nlinarith [mul_pos m (show 0 < h * h^a by positivity)]

end Ricci5.Kummer.AxisChart
