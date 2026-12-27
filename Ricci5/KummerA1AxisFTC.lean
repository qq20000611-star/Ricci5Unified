import Ricci5.KummerA1Primitive
import Ricci5.KummerA1Curve

/-! # The fundamental theorem along the fixed line -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


theorem pin_smooth (t : ℝ) : ContDiff ℝ ∞ (pin t) :=
  contDiff_const.prodMk (contDiff_id.smul (contDiff_const (c:=e 0)))

theorem pin_deriv (t b : ℝ) : HasDerivAt (pin t) (dir (some 0)) b :=
  (hasDerivAt_const b t).prodMk (by simpa using! (hasDerivAt_id' b).smul_const (e 0))

theorem Smooth.pinDeriv (f : Smooth (cyl S T R) F) (j : pin t b ∈ cyl S T R) :
    HasDerivAt (fun s => F (pin t s)) (X 0 F (pin t b)) b :=
  (f.diff j).hasFDerivAt.comp_hasDerivAt b (pin_deriv t b)

theorem Smooth.pinCont (f : Smooth (cyl S T R) F) (j : t ∈ Ioo S T) :
    ContinuousOn (fun s => F (pin t s)) (Ioo (-R) R) :=
  fun _ u => (f.pinDeriv (pin_in j (abs_lt.mpr u))).continuousAt.continuousWithinAt

theorem abs_between (e : |b| < R) (g : |c| < R) (u : d ∈ uIcc b c) :
    d ∈ Ioo (-R) R := by
  rw [abs_lt] at e g
  rcases mem_uIcc.mp u with u|u
  · exact ⟨e.1.trans_le u.1,u.2.trans_lt g.2⟩
  exact ⟨g.1.trans_le u.1,u.2.trans_lt e.2⟩

theorem Smooth.interval (f : Smooth (cyl S T R) F) (j : t ∈ Ioo S T)
    (u : |b| < R) (v : |c| < R) :
    IntervalIntegrable (fun s => F (pin t s)) volume b c :=
  ((f.pinCont j).mono (fun _ e => abs_between u v e)).intervalIntegrable

theorem Smooth.ftc (f : Smooth (cyl S T R) F) (j : t ∈ Ioo S T) (u : |b| < R) :
    HasDerivAt (fun r => ∫ x in (0:ℝ)..r, F (pin t x)) (F (pin t b)) b := by
  have g := f.pinCont j
  have e := abs_lt.mp u
  exact intervalIntegral.integral_hasDerivAt_right
    (f.interval j (by simpa using (abs_nonneg _).trans_lt u) u)
    (g.stronglyMeasurableAtFilter isOpen_Ioo _ e)
    (g.continuousAt (isOpen_Ioo.mem_nhds e))

theorem Smooth.prim_x (f : Smooth (cyl S T R) F) :
    EqOn (X 0 (AxisChart.prim F)) (F ∘ AxisChart.axis) (cyl S T R) := by
  intro z j
  apply f.prim.read _ j
  have r := (f.ftc j.1 (sp_lt j 0)).comp_of_eq (0:ℝ) (sp_along z (some 0) 0) (by simp)
  simpa [Function.comp_def,unit,pin,AxisChart.axis,sp,space_line,prim_eq] using r

end Ricci5.Kummer.AxisChart
