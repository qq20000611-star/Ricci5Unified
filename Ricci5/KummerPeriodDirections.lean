import Ricci5.KummerPeriodPreimage
import Ricci5.KummerMarkedTriple

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Change of the actual imaginary quaternion directions in the closed triple. -/
noncomputable section
open Matrix Filter Set Topology Metric
open scoped Matrix.Norms.Operator Quaternion
namespace Ricci5.Kummer.Forms.IndependentMarking
open PeriodFrame PeriodChart
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

def axis (v : Period) := imaginary (v 0) (v 1) (v 2)

theorem axis_coord (q : ℍ) (v : Period) :
    (star q * axis v * q).imI =
      ∑ k, v k * (star q * component k * q).imI := by
  simp [Fin.sum_univ_three,axis,component,imaginary]
  ring

theorem axis_nonzero {A G : Mat} (h : A * G * Aᵀ = 1) {v : Period} (hv : v ≠ 0) :
    axis (Aᵀ *ᵥ v) ≠ 0 := by
  intro z
  have hz : Aᵀ *ᵥ v = 0 := by
    funext i
    fin_cases i
    · exact congrArg (fun e : ℍ => e.imI) z
    · exact congrArg (fun e : ℍ => e.imJ) z
    · exact congrArg (fun e : ℍ => e.imK) z
  apply hv
  have he := congrArg (fun B => B *ᵥ v) h
  simp only [←mulVec_mulVec,hz,mulVec_zero,one_mulVec] at he
  exact he.symm

theorem axis_mixed (q : ℍ) (d : ℝ) (A : Mat) (i j : Fin 3) :
    let S := fun e : ℍ => Quaternion.normSq e + (d-1)*(star q * e * q).imI^2
    let W : Mat := fun k l => (if k=l then 1 else 0) +
      (d-1)*(star q * component k * q).imI*(star q * component l * q).imI
    (S (axis (A i)+axis (A j)) - S (axis (A i)) - S (axis (A j)))/2 =
      (A * W * Aᵀ) i j := by
  intro S W
  unfold S
  simp only [Matrix.mul_apply,transpose_apply,Fin.sum_univ_three]
  unfold W
  rw [mul_add,add_mul,Quaternion.imI_add,axis_coord,axis_coord]
  simp (config := {decide:=true}) only [Quaternion.normSq_def',axis,imaginary,Quaternion.re_add,
    Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,ite_true,ite_false,
    Fin.sum_univ_three]
  generalize (star q * component 0 * q).imI = x
  generalize (star q * component 1 * q).imI = y
  generalize (star q * component 2 * q).imI = z
  ring

end Ricci5.Kummer.Forms.IndependentMarking
