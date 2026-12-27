import Ricci5.KummerCliffCurve
import Ricci5.KummerCliffPlucker

/-! # The fibre involution removes mixed curvature components at the bolt -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
open Spatial (unit)
variable [FlatShape] {v w : Spin} {i j k : Fin 4} {p : C2} {x y : Space4}

def involution (p : C2) : C2 := (p.1,-p.2)
def signs : Space4 := ![1,1,-1,-1]

theorem affine_involutive (v : Spin) (p i j : C2) :
    Mark.affine v (involution p) (involution i) (involution j) = Mark.affine v p i j := by
  simp only [involution,Mark.affine,Mark.bil,Residual.bundle_apply,HermitianCoframe.pair,
    verticalLinear,EHBolt.momentum,fibreSquare,coefficient,Complex.normSq_neg]
  simp [←neg_add,-neg_add_rev]

omit [FlatShape] in
theorem opposite_coordinate (x : Space4) :
    encode.symm (axisMap 0 signs x) = involution (encode.symm x) := by
  apply Prod.ext
  · apply Complex.ext
    · change axisMap 0 signs x 0 = x 0
      simp [axisMap,signs]
    change axisMap 0 signs x 1 = x 1
    simp [axisMap,signs]
  apply Complex.ext
  · change axisMap 0 signs x 2 = -(x 2)
    simp [axisMap,signs]
  change axisMap 0 signs x 3 = -(x 3)
  simp [axisMap,signs]

theorem opposite_basis (i : Fin 4) : involution (basis i) = signs i • basis i := by
  fin_cases i <;> simp [involution,canonical,signs]

theorem opposite (v : Spin) :
    axisPull 0 signs (model v) = model v := by
  funext x i j
  have c := affine_involutive v (encode.symm x) (basis i) (basis j)
  rw [opposite_basis,opposite_basis,map_smul,map_smul] at c
  simp only [smul_apply,smul_eq_mul] at c
  rw [axisPull]
  change signs i * signs j * (Mark.affine v (encode.symm (axisMap 0 signs x)) (basis i) (basis j)) = _
  rw [opposite_coordinate,mul_comm (signs i),mul_assoc]
  exact c

theorem mixed_image (h : Mark.Band v) : image (model v) 0 2 = 0 ∧ image (model v) 0 3 = 0 := by
  have u : axisMap 0 signs 0 = 0 := by funext a; simp [axisMap]
  have m : RegularAt (model v) (axisMap 0 signs 0) := regular h _
  have k (a : Fin 4) : signs a ≠ 0 := by fin_cases a <;> simp [signs]
  have b (a : Fin 4) (e : signs a = -1) : image (model v) 0 a = 0 := by
    have y := lowered_axisPull m k 0 a 0 1
    rw [opposite,u,e,show signs 0 = 1 from rfl,show signs 1 = 1 from rfl] at y
    unfold image
    linarith
  exact ⟨b 2 rfl,b 3 rfl⟩

end Ricci5.Cliff
