import Ricci5.CurvatureChange
import Ricci5.TensorNormChange

/-! The Ricci and scalar contractions in the heat representation are the
contractions of the same coordinate-independent curvature tensor. -/

noncomputable section
open Matrix
namespace Ricci5.LocalMetric
variable {g h : MetricField} {F : Space5 → Space5} {x : Space5}

def ricciMatrix (g : MetricField) (x : Space5) : MetricMatrix := LocalMetric.ricci g x

/-- As an endomorphism of its first differentiating vector, the curvature
has trace Ricci. -/
private def curvatureEnd (g : MetricField) (x : Space5) (k j : Index5) : MetricMatrix :=
  fun p i => riemann g x p k i j

private theorem trace_of_intertwining {A B J : MetricMatrix} (hu : IsUnit J.det)
    (he : J*A=B*J) : A.trace = B.trace := by
  calc
    _ = (J⁻¹*(J*A)).trace := by rw [← Matrix.mul_assoc, J.nonsing_inv_mul hu, Matrix.one_mul]
    _ = (J⁻¹*(B*J)).trace := by rw [he]
    _ = B.trace := by rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, J.mul_nonsing_inv hu, Matrix.one_mul]

set_option maxRecDepth 4096 in
theorem MetricChangeAt.ricci (c : MetricChangeAt g h F x) :
    ricciMatrix g x = (jac F x)ᵀ * ricciMatrix h (F x) * jac F x := by
  let J := jac F x
  ext k j
  let B := ∑ b, ∑ d, (J b k*J d j) • curvatureEnd h (F x) b d
  have he : J*curvatureEnd g x k j = B*J := by
    ext p i
    change (J * curvatureMatrix g i j x) p k = _
    rw [show J*curvatureMatrix g i j x = _ from c.curvature i j]
    simp only [twoAlong, B, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, curvatureEnd, curvatureMatrix, J]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl fun d _ => by ring
  calc
    LocalMetric.ricci g x k j = B.trace := trace_of_intertwining c.jac_unit he
    _ = ∑ b, ∑ d, (J b k*J d j) * LocalMetric.ricci h (F x) b d := by
      simp only [B, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      rfl
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, J, ricciMatrix]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      change _=(∑ b, jac F x b k * LocalMetric.ricci h (F x) b d) * jac F x d j
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring

private theorem rank_two_pull (J B : MetricMatrix) :
    (fun I : Fin 2 → Index5 => (Jᵀ*B*J) (I 0) (I 1)) =
      (tensorPower 2 J)ᵀ *ᵥ (fun I => B (I 0) (I 1)) := by
  let e : (Index5 × Index5) ≃ (Fin 2 → Index5) :=
    { toFun := fun s => ![s.2,s.1]
      invFun := fun I => (I 1,I 0)
      left_inv := fun ⟨_,_⟩ => rfl
      right_inv := fun I => by ext i; fin_cases i <;> rfl }
  funext I
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Matrix.mulVec, dotProduct,
    tensorPower, Fin.prod_univ_two]
  rw [← e.sum_comp (fun K => (J (K 0) (I 0)*J (K 1) (I 1))*B (K 0) (K 1)), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by
    change J b (I 0)*B b d*J d (I 1) = (J b (I 0)*J d (I 1))*B b d
    ring

set_option maxRecDepth 4096 in
theorem MetricChangeAt.ricciNorm (c : MetricChangeAt g h F x) :
    LocalMetric.ricciNorm g x = LocalMetric.ricciNorm h (F x) := by
  change covariantNorm 2 (g x) (fun I => ricciMatrix g x (I 0) (I 1)) = _
  rw [c.ricci, rank_two_pull, c.metric.eq_of_nhds]
  exact covariantNorm_pullback 2 _ _ c.jac_unit _

set_option maxRecDepth 4096 in
theorem MetricChangeAt.scalar (c : MetricChangeAt g h F x) :
    LocalMetric.scalar g x = LocalMetric.scalar h (F x) := by
  let J := jac F x
  let H := h (F x)
  let B := ricciMatrix h (F x)
  change ((g x)⁻¹ * (ricciMatrix g x)ᵀ).trace = (H⁻¹ * Bᵀ).trace
  rw [c.ricci, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  change ((g x)⁻¹*(Jᵀ*(Bᵀ*J))).trace = _
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle', ← Matrix.mul_assoc J, ← Matrix.mul_assoc J (g x)⁻¹]
  have he : J*(g x)⁻¹*Jᵀ = H⁻¹ := c.metric.eq_of_nhds ▸ inverse_metric_push H J c.jac_unit
  rw [he]

end Ricci5.LocalMetric
