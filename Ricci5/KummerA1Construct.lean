import Ricci5.KummerA1TraceDerivative

/-! # A smooth equivariant extension of the axis data -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


def stitch (F : Scalar) (V : N → Scalar) : Position :=
  fun z => WithLp.toLp 2 (Fin.cons (F z) (fun i => V i z))

@[simp] theorem part_stitch0 (F : Scalar) (V : N → Scalar) :
    part (stitch F V) 0 = F := rfl
@[simp] theorem part_stitchSucc (F : Scalar) (V : N → Scalar) (i : N) :
    part (stitch F V) i.succ = V i := by
  funext z
  change Fin.cons (α:=fun _ : Ix => ℝ) (F z) (fun i => V i z) i.succ = _
  exact Fin.cons_succ _ _ _

def construct (G : MF Ix) (Z : Scalar) (A : MF N) : Position :=
  stitch (Z+correction (secondNormal G Z A)) (normalComponent A)

@[simp] theorem construct0 (G : MF Ix) (Z : Scalar) (A : MF N) :
    part (construct G Z A) 0 = Z + correction (secondNormal G Z A) := rfl
@[simp] theorem constructN (G : MF Ix) (Z : Scalar) (A : MF N) (i : N) :
    part (construct G Z A) i.succ = normalComponent A i := part_stitchSucc _ _ _

theorem Axes.construct_axis (d : Axes S T R L a G Z A) (e : z ∈ cyl S T L) :
    construct G Z A (axis z) = axisPt (Z z) := by
  apply PiLp.ext
  intro i
  change part (construct G Z A) i (axis z) = _
  cases i using Fin.cases with
  | zero =>
    have h : Z z = Z (axis z) := d.arc.axial e
    simp [h,axisPt,AxisHeat.e]
  | succ j => simp [axisPt,AxisHeat.e]

theorem Axes.construct_equivariant (d : Axes S T R L a G Z A) :
    Equivariant (cyl S T L) (construct G Z A) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [construct0,sign0]
    intro z e
    have r := signed_part (cyl S T L) 1 (by norm_num)
      (radialPart (secondNormal G Z A)) z e
    change correction _ _ = 1 * correction _ _ at r
    simp [r,d.arc.axial.even z e]
  | succ j =>
    rw [constructN,sign_succ]
    exact signed_part _ _ (by norm_num) _

end Ricci5.Kummer.AxisChart
