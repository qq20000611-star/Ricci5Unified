import Ricci5.EguchiHansonTensorModes
import Ricci5.EguchiHansonPeriodMass

/-! # Fixed-axis reading of the three Eguchi–Hanson period modes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
abbrev Spin := Fin 3 → ℝ

/-- Coefficients in the adapted orthonormal coframe, with the Hopf direction last. -/
def tensor (v : Spin) : Mat4 :=
  !![-v 2,-v 1,v 0,0; -v 1,v 2,0,-v 0; v 0,0,v 2,-v 1; 0,-v 0,-v 1,-v 2]

theorem tensor_eq (v : Spin) : tensor v = modeMatrix v := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [modeMatrix,generator,rightQuaternion,
    quaternionMatrix,Matrix.mul_apply, Fin.sum_univ_four,tensor]

def coefficient (A : Mat4) : Spin :=
  ![(A 0 2 + A 2 0 - A 1 3 - A 3 1)/4,
    -(A 0 1 + A 1 0 + A 2 3 + A 3 2)/4,
    (A 1 1 + A 2 2 - A 0 0 - A 3 3)/4]

theorem recover (v : Spin) : coefficient (tensor v) = v := by
  funext i
  fin_cases i <;> simp [tensor,coefficient] <;> ring

theorem pairing (v : Spin) (A : Mat4) :
    (∑ i, ∑ j, tensor v i j * A i j) = 4 * (v ⬝ᵥ coefficient A) := by
  simp only [Fin.sum_univ_four,tensor,coefficient,dotProduct,Fin.sum_univ_three]
  simp
  ring

theorem pairing_scaled (v : Spin) (m : ℝ) (A : Mat4) :
    (∑ i, ∑ j, (m • tensor v) i j * A i j) = 4*m * (v ⬝ᵥ coefficient A) := by
  simp only [Matrix.smul_apply,smul_eq_mul, mul_assoc,← Finset.mul_sum, pairing]
  ring

theorem coefficient_smul (m : ℝ) (A : Mat4) : coefficient (m • A) = m • coefficient A := by
  funext i
  fin_cases i <;> simp [coefficient] <;> ring

theorem coefficient_add (A B : Mat4) : coefficient (A+B) = coefficient A + coefficient B := by
  funext i
  fin_cases i <;> simp [coefficient] <;> ring

theorem coefficient_sub (A B : Mat4) : coefficient (A-B) = coefficient A - coefficient B := by
  funext i
  fin_cases i <;> simp [coefficient] <;> ring

end Ricci5.ALE
