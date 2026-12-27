import Ricci5.KummerPatchConnection
import Ricci5.KummerFrameTensor

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Covariant differentiation of an arbitrary covariant two-tensor
under a nonlinear change of the four real chart coordinates. Both
derivatives of the Jacobian cancel against connection terms. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open LocalMetric.ShiftedSlice

variable {g h A : MetricField} {F : E → E} {x : E}

/-- Fix the differentiating index and regard the remaining slots as a matrix. -/
def covRow (g A : MetricField) (i : I) (x : E) : Square :=
  matD A i x - (connectionMatrix g i x)ᵀ * A x - A x * connectionMatrix g i x

theorem covRow_apply (g A : MetricField) (i : I) (x : E) (j k : I) :
    covRow g A i x j k = nablaTensor g A x i j k := by
  simp only [covRow, matD, connectionMatrix, nablaTensor, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem covRow_along (h : MetricField) (hd : EntryDiff A (F x))
    (hF : DifferentiableAt ℝ F x) (i : I) :
    matD (fun y => A (F y)) i x - (pulledConnection F h i x)ᵀ * A (F x) -
      A (F x) * pulledConnection F h i x = along F (covRow h A) i x := by
  have d : matD (fun y => A (F y)) i x = along F (matD A) i x := by
    ext j k
    rw [along_apply]
    exact partial_comp (hd j k) hF i
  rw [d]
  simp only [along, covRow, pulledConnection, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, Finset.sum_sub_distrib]

theorem covRow_pull (c : MetricChangeAt g h F x) (hd : EntryDiff A (F x)) (i : I) :
    covRow g (fun y => (jac F y)ᵀ * A (F y) * jac F y) i x =
      (jac F x)ᵀ * along F (covRow h A) i x * jac F x := by
  have hF := c.smooth.differentiableAt (by norm_num)
  have hJ : EntryDiff (jac F) x := fun a b =>
    (jac_smooth c.smooth a b).differentiableAt (by norm_num)
  have hA : EntryDiff (fun y => A (F y)) x := fun a b => (hd a b).comp x hF
  have dJ : matD (jac F) i x =
      jac F x * connectionMatrix g i x - pulledConnection F h i x * jac F x :=
    eq_sub_iff_add_eq.mpr (c.connection i).symm
  rw [covRow, matD_mul (hJ.transpose.mul hA) hJ, matD_mul hJ.transpose hA,
    matD_transpose, ← covRow_along h hd hF i, dJ]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul]
  noncomm_ring

theorem nabla (c : MetricChangeAt g h F x) {A : MetricField}
    (hd : EntryDiff A (F x)) (i j k : I) :
    nablaTensor g (fun y => (jac F y)ᵀ * A (F y) * jac F y) x i j k =
      Frame.three (jac F x) (nablaTensor h A (F x)) i j k := by
  rw [← covRow_apply, covRow_pull c hd, Frame.matrix_at]
  simp only [Frame.two, along_apply, covRow_apply, Finset.mul_sum, Frame.three]
  rw [Frame.rotate]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Kummer.Schauder.SecondOrder.Change

