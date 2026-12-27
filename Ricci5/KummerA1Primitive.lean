import Ricci5.KummerA1AxialPath

/-! # Anchored oriented axis integrals and their time derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


def meanAxis (F : Scalar) : Scalar := fun z => ∫ s in unitSeg, F (runAxis z s)
def prim (F : Scalar) : Scalar := sp 0 * meanAxis F

theorem prim_eq (F : Scalar) (z : Y) :
    prim F z = ∫ s in (0:ℝ)..sp 0 z, F (pin z.1 s) := by
  have r := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun s => F (pin z.1 s)) (sp 0 z)
  rw [mul_zero,mul_one,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one,
    ←integral_Icc_eq_integral_Ioc] at r
  exact r

theorem prim_axial (D : Set Y) (F : Scalar) : Axial D (prim F) := by
  intro z _
  rw [Function.comp_apply,prim_eq,prim_eq,sp_axis]; rfl

@[simp] theorem prim_base (F : Scalar) (t : ℝ) : prim F (pin t 0) = 0 := by
  simp [prim_eq]

theorem Smooth.meanAxis (f : Smooth (cyl S T R) F) :
    Smooth (cyl S T R) (AxisChart.meanAxis F) :=
  f.run.realSmooth isCompact_Icc

theorem Smooth.prim (f : Smooth (cyl S T R) F) : Smooth (cyl S T R) (AxisChart.prim F) :=
  Smooth.mul (fun _ _ => (sp_smooth _).contDiffAt) f.meanAxis

theorem Smooth.mean_dt (f : Smooth (cyl S T R) F) :
    EqOn (Dt (AxisChart.meanAxis F)) (AxisChart.meanAxis (Dt F)) (cyl S T R) := by
  intro z j
  apply f.run.deriv isCompact_Icc j none
  intro u e
  simpa only [runAxis,time_line,pin,sp] using! f.along none (run_in j e)

theorem Smooth.prim_dt (f : Smooth (cyl S T R) F) :
    EqOn (Dt (AxisChart.prim F)) (AxisChart.prim (Dt F)) (cyl S T R) := by
  have g : Smooth (cyl S T R) (sp 0) := fun _ _ => (sp_smooth _).contDiffAt
  intro z j
  rw [Dt,AxisChart.prim,g.pmul f.meanAxis _ j,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,pd_sp,
    show pd none (AxisChart.meanAxis F) z = _ from f.mean_dt j]
  simp [unit,AxisChart.prim]

end Ricci5.Kummer.AxisChart
