import Ricci5.ShiftedSliceFamily
import Ricci5.KummerSitePolarization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transformation of the full five-dimensional bilinear form,
including the axial cross terms. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change
open LocalMetric LocalMetric.ShiftedSlice

def axialTransport (J : Square) (v : CoordinateSpace 5) :=
  insertSlice (v 0) (J *ᵥ tailCov (d:=4) v)

theorem transport_tilt {J : Square} {b c : E} (e : J *ᵥ b = c)
    (v : CoordinateSpace 5) : J *ᵥ tilt b v = tilt c (axialTransport J v) := by
  have h : tilt b v = tailCov (d:=4) v + v 0 • b := by
    funext i
    exact congrArg (_ + ·) (mul_comm _ _)
  rw [h,mulVec_add,mulVec_smul,e]
  funext i
  change _ + v 0 * c i = _ + c i * v 0
  rw [mul_comm (v 0)]
  rfl

theorem slice_pairing {A : Square} (a : A.PosDef) (b : E) (v w : CoordinateSpace 5) :
    v ⬝ᵥ (ShiftedSlice.assemble A b 1 *ᵥ w) =
    v 0 * w 0 + tilt b v ⬝ᵥ (A *ᵥ tilt b w) := by
  rw [dotProduct,Fin.sum_univ_succ,assemble_time a]
  simp only [assemble_times,one_pow,one_mul]
  have h : tilt b v = tailCov (d:=4) v + v 0 • b := by
    funext i
    exact congrArg (_ + ·) (mul_comm _ _)
  rw [h,add_dotProduct,smul_dotProduct,smul_eq_mul,mul_add,add_assoc,add_comm
    (v 0 * (b ⬝ᵥ (A *ᵥ tilt b w)))]
  rfl

theorem slice_pairing_transport {J A B : Square} {b c : E}
    (a : A.PosDef) (d : B.PosDef) (e : A = Jᵀ * B * J) (h : J *ᵥ b = c)
    (v w : CoordinateSpace 5) :
    v ⬝ᵥ (ShiftedSlice.assemble A b 1 *ᵥ w) =
    axialTransport J v ⬝ᵥ (ShiftedSlice.assemble B c 1 *ᵥ axialTransport J w) := by
  rw [slice_pairing a,slice_pairing d,← transport_tilt h,← transport_tilt h,
    e,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  rfl

theorem axialTransport_derivative {F : E → E} {x : E} (hd : DifferentiableAt ℝ F x)
    (v : CoordinateSpace 5) :
    axialTransport (jac F x) v = insertSlice (v 0) (fderiv ℝ F x (tailCov (d:=4) v)) := by
  unfold axialTransport
  congr 1
  let u := tailCov (d:=4) v
  have e : u = ∑ i, u i • (Pi.single i 1 : E) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change jac F x *ᵥ u = fderiv ℝ F x u
  conv_rhs => rw [e,map_sum]
  funext j
  simp only [Finset.sum_apply,map_smul,site_jac_column hd,Pi.smul_apply,smul_eq_mul]
  change (∑ i, jac F x j i * u i) = ∑ i, u i * jac F x j i
  exact Finset.sum_congr rfl fun i _ => mul_comm (jac F x j i) (u i)

end Ricci5.Kummer.RealGeometry
