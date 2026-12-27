import Ricci5.KummerA1Average

/-! # The two axial directions along a scalar parameter -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


theorem axis_curve {b c : ℝ → ℝ} {t q r : ℝ} (f : DifferentiableAt ℝ F z)
    (h : HasDerivAt b q t) (g : HasDerivAt c r t) (l : z = (b t,axisPt (c t))) :
    HasDerivAt (fun d => F (b d,axisPt (c d))) (q * Dt F z + r * X 0 F z) t := by
  have v := f.hasFDerivAt.comp_hasDerivAt_of_eq t (h.prodMk (g.smul_const (e 0))) l
  rw [show (q,r • e 0) = q • dir none + r • dir (some 0) by
    simp [dir,Prod.mk_add_mk],map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at v
  exact v

theorem clock_along (z : Y) (j : Dir) :
    HasDerivAt (fun t => (line z (dir j) t).1) (clockUnit j) 0 := by
  simp only [time_line_eq]
  simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const (clockUnit j)).const_add z.1

theorem sp_along (z : Y) (j : Dir) (i : Ix) :
    HasDerivAt (fun t => sp i (line z (dir j) t)) (unit j i) 0 := by
  simp only [sp_line]
  simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const (unit j i)).const_add (sp i z)

theorem sample_pd_right (f : Smooth D' F) (p : sample u z w ∈ D') (j : Dir) :
    pd j (fun v => F (sample u z v)) w =
      (-(u z)^2 * clockUnit j)*Dt F (sample u z w) +
      (-u z * unit j 0)*X 0 F (sample u z w) := by
  have c : ContDiffAt ℝ ∞ (sample u z) w :=
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_fst)).prodMk
      ((contDiffAt_const.sub (contDiffAt_const.mul
        (sp_smooth 0).contDiffAt)).smul (contDiffAt_const (c:=e 0)))
  have d := axis_curve (f.diff p)
    (((clock_along w j).const_mul ((u z)^2)).const_sub z.1)
    (((sp_along w j 0).const_mul (u z)).const_sub (sp 0 z)) (by simp [sample])
  have b := ((f.diff p).comp w (c.differentiableAt (by simp))).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_diff w (dir j) 0) (by simp)
  rw [neg_mul,neg_mul (u z)]
  exact b.unique d

end Ricci5.Kummer.AxisChart
