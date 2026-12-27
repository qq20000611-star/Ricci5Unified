import Ricci5.KummerA1Parity
import Ricci5.KummerA1Extra
import Ricci5.KummerA1Axes

/-! # Taking the even or odd part while preserving the desired axis jets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


theorem Reg.symPart2 (f : Reg (cyl S T R) a 2 F) (p : Fraction a) (b : ℝ) :
    Reg (cyl S T R) a 2 (symPart b F) :=
  (f.add ((f.mirror2 p).smul b)).smul (1/2)

theorem Extra.reflect (f : Extra (cyl S T R) a F) (p : Fraction a) (b : ℝ) :
    Extra (cyl S T R) a (symPart b F) := by
  refine ⟨f.reg.symPart3 p b,(f.dt.symPart2 p b).congr (fun z j => ?_)⟩
  rw [Dt,f.reg.smooth.symPart_pd _ j]
  simp [Motion.sign]

@[simp] theorem sign_succ (i : N) : reflectSign i.succ = -1 := sign_ne_zero i.succ_ne_zero

@[simp] theorem symPart_even (F : Scalar) (z : Y) :
    symPart 1 F (axis z) = F (axis z) := by rw [symPart,mirror_axis]; ring
@[simp] theorem symPart_odd (F : Scalar) (z : Y) : symPart (-1) F (axis z) = 0 := by
  rw [symPart,mirror_axis]; ring

theorem Smooth.symPart_x (f : Smooth (cyl S T R) F) (e : z ∈ cyl S T R)
    (b : ℝ) (i : Ix) :
    X i (symPart b F) z = symPart (b*reflectSign i) (X i F) z := f.symPart_pd _ e b

theorem Smooth.symPart_xx (f : Smooth (cyl S T R) F) (e : z ∈ cyl S T R)
    (b : ℝ) (i j : Ix) : X i (X j (symPart b F)) z =
      symPart (b*reflectSign j*reflectSign i) (X i (X j F)) z := by
  have h : EqOn (X j (symPart b F)) (symPart (b*reflectSign j) (X j F)) (cyl S T R) :=
    fun _ p => f.symPart_x p _ _
  exact (pd_congr h _ e).trans ((f.partial (some j)).symPart_x e _ _)

end Ricci5.Kummer.AxisChart
