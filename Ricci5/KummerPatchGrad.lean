import Ricci5.KummerPatchConnection
import Ricci5.FibreCovector

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The first covariant derivative of a pulled-back one-form is the
pullback of its covariant derivative. The derivative of the Jacobian
cancels exactly against the inhomogeneous connection term. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open Ricci5.LocalMetric (partialDeriv partial_sum_at partial_mul_at)
open Ricci5.LocalMetric.ShiftedSlice (gradOne connOne)

def pullForm (F : E → E) (v : E → E) (x : E) : E := (jac F x)ᵀ *ᵥ v (F x)

variable {g h : MetricField} {F : E → E} {x : E} {v : E → E}

theorem pullForm_partial (c : MetricChangeAt g h F x)
    (hv : ∀ j, DifferentiableAt ℝ (entries v j) (F x)) (i j : I) :
    partialDeriv (fun y => pullForm F v y j) i x =
      ((matD (jac F) i x)ᵀ *ᵥ v (F x)) j +
      ((jac F x)ᵀ *ᵥ fun k => ∑ a, jac F x a i * partialDeriv (entries v k) a (F x)) j := by
  have dF := c.smooth.differentiableAt (by norm_num)
  have jdiff (k : I) := (jac_smooth c.smooth k j).differentiableAt (by norm_num)
  have vdiff (k : I) : DifferentiableAt ℝ (fun y => entries v k (F y)) x :=
    (hv k).comp x dF
  change partialDeriv (fun y => ∑ k, jac F y k j * entries v k (F y)) i x = _
  rw [partial_sum_at (f:=fun k y => jac F y k j * entries v k (F y))
    (fun k => (jdiff k).mul (vdiff k))]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [partial_mul_at (jdiff k) (vdiff k),partial_comp (hv k) dF]
  rfl

theorem pullForm_connection (c : MetricChangeAt g h F x) (v : E → E) (i j : I) :
    connOne g (pullForm F v) x i j =
      ((matD (jac F) i x)ᵀ *ᵥ v (F x)) j +
      ((jac F x)ᵀ *ᵥ ((pulledConnection F h i x)ᵀ *ᵥ v (F x))) j := by
  change ((connectionMatrix g i x)ᵀ *ᵥ ((jac F x)ᵀ *ᵥ v (F x))) j = _
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,c.connection,frameDerivative,
    Matrix.transpose_add, Matrix.transpose_mul,Matrix.add_mulVec,← Matrix.mulVec_mulVec]
  rfl

theorem first (c : MetricChangeAt g h F x)
    (hv : ∀ j, DifferentiableAt ℝ (entries v j) (F x)) :
    gradOne g (pullForm F v) x = (jac F x)ᵀ * gradOne h v (F x) * jac F x := by
  ext i j
  rw [gradOne,pullForm_partial c hv,pullForm_connection c,add_sub_add_left_eq_sub]
  have row (k : I) :
      (∑ a, jac F x a i * partialDeriv (entries v k) a (F x)) -
      ((pulledConnection F h i x)ᵀ *ᵥ v (F x)) k =
        ((jac F x)ᵀ * gradOne h v (F x)) i k := by
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,pulledConnection,along_apply,
      connectionMatrix,Matrix.mul_apply,gradOne,connOne,mul_sub,Finset.sum_sub_distrib,
      Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm (f:=fun l a => jac F x a i * (_ * v (F x) l))]
    rfl
  rw [← Pi.sub_apply,← Matrix.mulVec_sub,Matrix.mul_apply]
  change (∑ k, jac F x k j * ((∑ a, jac F x a i * partialDeriv (entries v k) a (F x)) -
    ((pulledConnection F h i x)ᵀ *ᵥ v (F x)) k)) = _
  exact Finset.sum_congr rfl fun k _ => by rw [row,mul_comm]

end Ricci5.Kummer.Schauder.SecondOrder.Change
