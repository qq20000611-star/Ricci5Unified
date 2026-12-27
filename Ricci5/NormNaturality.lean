import Ricci5.CurvatureChange
import Ricci5.TensorNormChange

/-! The four-slot curvature tensor and its Hilbert norm transform under a
general nonlinear coordinate change satisfying the metric overlap law. -/

noncomputable section
open Matrix
namespace Ricci5.LocalMetric
variable {g h : MetricField} {F : Space5 → Space5} {x : Space5}

private theorem lowered_matrix_change (c : MetricChangeAt g h F x) (i j : Index5) :
    g x * curvatureMatrix g i j x = ∑ a, ∑ b, (jac F x a i * jac F x b j) •
      ((jac F x)ᵀ * (h (F x) * curvatureMatrix h a b (F x)) * jac F x) := by
  let J := jac F x
  calc
    _ = Jᵀ*h (F x)*(J*curvatureMatrix g i j x) := by rw [c.metric.eq_of_nhds, Matrix.mul_assoc (Jᵀ*_)]
    _ = Jᵀ*h (F x)*(twoAlong F (curvatureMatrix h) i j x * J) := by rw [c.curvature i j]
    _ = _ := by
      simp only [twoAlong, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, J]

private theorem sandwich_entry (J B : MetricMatrix) (p k : Index5) :
    (Jᵀ*B*J) p k = ∑ v, ∑ u, J u p * B u v * J v k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

/-- Each of the four covariant curvature slots contributes a Jacobian. -/
theorem MetricChangeAt.lowered_tensor (c : MetricChangeAt g h F x) :
    (fun I : Fin 4 → Index5 => lowered g x (I 0) (I 1) (I 2) (I 3)) =
      (tensorPower 4 (jac F x))ᵀ *ᵥ
        (fun I => lowered h (F x) (I 0) (I 1) (I 2) (I 3)) := by
  funext I
  change (g x * curvatureMatrix g (I 2) (I 3) x) (I 0) (I 1) = _
  rw [lowered_matrix_change c]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sandwich_entry, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, tensorPower, Fin.prod_univ_four]
  rw [sum_curvature_slots]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  change (jac F x a (I 2)*jac F x b (I 3)) *
      (jac F x u (I 0)*(h (F x)*curvatureMatrix h a b (F x)) u v*jac F x v (I 1)) =
    (jac F x u (I 0)*jac F x v (I 1)*jac F x a (I 2)*jac F x b (I 3)) *
      (h (F x)*curvatureMatrix h a b (F x)) u v
  ring

set_option maxRecDepth 4096 in
theorem MetricChangeAt.riemannNorm (c : MetricChangeAt g h F x) :
    riemannNorm g x = riemannNorm h (F x) := by
  change covariantNorm 4 (g x) (fun I => lowered g x (I 0) (I 1) (I 2) (I 3)) =
    covariantNorm 4 (h (F x)) _
  rw [c.lowered_tensor, c.metric.eq_of_nhds]
  exact covariantNorm_pullback 4 _ _ c.jac_unit _

end Ricci5.LocalMetric
