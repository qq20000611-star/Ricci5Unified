import Ricci5.KummerA1Axes

/-! # The longitudinal component of the geodesic normal two-jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


def normalChrist (G : MF Ix) (Z : Scalar) : MF N :=
  fun i j => atZ Z (gamma G 0 i.succ j.succ)
def secondNormal (G : MF Ix) (Z : Scalar) (A : MF N) : MF N :=
  fun i j => -(mm (mm (trp A) (normalChrist G Z)) A i j)

theorem secondNormal_eq (G : MF Ix) (Z : Scalar) (A : MF N) (i j : N) (z : Y) :
    secondNormal G Z A i j z =
      -form (mat (normalChrist G Z) z) (vector (column A i) z) (vector (column A j) z) :=
  congrArg Neg.neg (form_columns (mat (normalChrist G Z) z) (mat A z) (mat A z) i j)

theorem Axes.reg_normalChrist (d : Axes S T R L a G Z A) (p : Fraction a) :
    RM (cyl S T L) a 2 (normalChrist G Z) :=
  fun i j => (d.ambient.toMetricData.connection i.succ 0 j.succ).compTwo p
    (((d.regZ p).lower (by decide : 2 ≤ 3)).axMapSubst d.arc.maps)

theorem Axes.regB (d : Axes S T R L a G Z A) (p : Fraction a) :
    RM (cyl S T L) a 2 (secondNormal G Z A) :=
  fun i j => (((d.regular.tr.mul (d.reg_normalChrist p)).mul d.regular) i j).neg

theorem Axes.axialB (d : Axes S T R L a G Z A) :
    AxisM (cyl S T L) (secondNormal G Z A) := by
  have r : AxisM (cyl S T L) (normalChrist G Z) := fun _ _ => atZ_axial d.arc.axial _
  exact fun i j => (((d.axial.tr.mul r).mul d.axial) i j).neg

theorem Axes.symB (d : Axes S T R L a G Z A) :
    Sym (cyl S T L) (secondNormal G Z A) := by
  have s : Sym (cyl S T L) (normalChrist G Z) := fun _ e i j =>
    d.ambient.sym.torsion 0 i.succ j.succ (d.arc.maps e)
  intro z e i j
  rw [secondNormal_eq,secondNormal_eq,s.pair e]

end Ricci5.Kummer.AxisChart
