import Ricci5.CoframeCurvature

/-! Curvature in the quaternionic three-dimensional summand of so(4). -/
noncomputable section
open Matrix Set
namespace Ricci5.LocalMetric
abbrev FourCovector := CoordinateSpace 4
abbrev ConnectionTriple := Fin 3 → FourCovector → FourCovector

def quaternionMatrix (v : Fin 3 → ℝ) : CoordinateMatrix 4 :=
  !![0,-v 0,-v 1,-v 2; v 0,0,-v 2,v 1; v 1,v 2,0,-v 0; v 2,-v 1,v 0,0]

def quaternionConnection (A : ConnectionTriple) (i : Fin 4) (x : FourCovector) :=
  quaternionMatrix fun n => A n x i

def crossProduct3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]

theorem quaternion_commutator (u v : Fin 3 → ℝ) :
    quaternionMatrix u*quaternionMatrix v-quaternionMatrix v*quaternionMatrix u=
      quaternionMatrix (fun n => 2*crossProduct3 u v n) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix,crossProduct3,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

private theorem quaternion_derivative (A : ConnectionTriple) (i j : Fin 4) (x : FourCovector) :
    matPartial (quaternionConnection A j) i x=
      quaternionMatrix (fun n => partialDeriv (fun y => A n y j) i x) := by
  funext b k
  fin_cases b <;> fin_cases k <;>
    simp [matPartial,quaternionConnection,quaternionMatrix,partialDeriv,fderiv_fun_neg]

theorem quaternion_curvature (A : ConnectionTriple) (x : FourCovector) (i j : Fin 4) :
    connectionCurvatureMatrix (quaternionConnection A) x i j=
      quaternionMatrix (fun n => partialDeriv (fun y => A n y j) i x-partialDeriv (fun y => A n y i) j x+
        2*crossProduct3 (fun l => A l x i) (fun l => A l x j) n) := by
  unfold connectionCurvatureMatrix
  rw [add_sub_assoc,quaternion_derivative,quaternion_derivative]
  rw [show quaternionConnection A i x*quaternionConnection A j x-
        quaternionConnection A j x*quaternionConnection A i x=_ from quaternion_commutator _ _]
  funext b k
  fin_cases b <;> fin_cases k <;> simp [quaternionMatrix] <;> ring

end Ricci5.LocalMetric
