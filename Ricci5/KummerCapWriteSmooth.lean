import Ricci5.KummerCapWriteLinear

/-! # Joint regularity of the affine modes along moving periods -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open Kummer.PeriodFrame
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {A : X → C2} {B : X → ℝ} {F G : X → Spin}

omit [FlatShape] in
theorem axes_smooth (h : Mark.Band v) (u : Spin) :
    ContDiffAt ℝ ∞ (fun v => axes v u) v := by
  have l := lift_smoothAt h.1
  have k := ALE.conjugate.contDiff.contDiffAt.comp v l
  have m : ContDiffAt ℝ ∞ (fun w => ALE.trimFactor 1 • ALE.localAxes (lift w) u) v :=
    (contDiffAt_const (c:=ALE.trimFactor 1)).smul (ALE.axes.contDiff.contDiffAt.comp _
      ((k.mul (contDiffAt_const (c:=ALE.pure u))).mul l))
  refine m.congr_of_eventuallyEq ?_
  filter_upwards [h.nearby] with w e
  rw [axes,factor (a:=radius w) e.scale_pos]

theorem scale_smooth (h : 0 < B x) (b : ContDiffAt ℝ ∞ B x) (k : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun z => scaleMode (B z) (A z)) x := by
  apply Mark.form_smooth (fun _ i j => Mark.bil_symm _ i j)
  intro j
  have m : ContDiffAt ℝ ∞ (fun z => momentum (B z) (A z)) x := by
    simp_rw [momentum,add_comm (B _ ^ 2)]
    exact ALE.scaleSq_smooth h b k le_rfl
  have w := weight_smooth.contDiffAt.comp _ k.fst
  have c : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  simp only [Mark.bil_diag,HermitianCoframe.square]
  refine ((m.div (w.pow 2) (pow_ne_zero _ (weight_pos _).ne')).mul contDiffAt_const).add ?_
  apply ContDiffAt.mul (contDiffAt_const.div (contDiffAt_const.mul m)
    (mul_pos (by norm_num : (0:ℝ) < 4) (momentum_pos h _)).ne').neg
  change ContDiffAt ℝ ∞ (fun z => Complex.normSq (vertical (A z) j)) x
  simp_rw [vertical,complex_weight,coefficient]
  fun_prop

end Ricci5.CapWrite
