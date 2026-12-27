import Ricci5.SectionalNorm

/-! The Hilbert norm of a covariant tensor is unchanged when the metric and
all tensor slots are pulled back by the same invertible matrix. -/

noncomputable section
open Matrix
namespace Ricci5.LocalMetric

theorem tensorPower_transpose (n : ℕ) (A : MetricMatrix) :
    tensorPower n Aᵀ = (tensorPower n A)ᵀ := rfl

private theorem norm_as_pair (n : ℕ) (G : MetricMatrix) (a : (Fin n → Index5) → ℝ) :
    covariantNorm n G a = Real.sqrt (a ⬝ᵥ (tensorPower n G⁻¹ *ᵥ a)) := by
  unfold covariantNorm
  congr 1
  simp only [dotProduct, mulVec, tensorPower, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  exact Finset.sum_congr rfl fun K _ => by ring

theorem inverse_metric_push (H J : MetricMatrix) (hu : IsUnit J.det) :
    J * (Jᵀ*H*J)⁻¹ * Jᵀ = H⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc J, J.mul_nonsing_inv hu,
    Matrix.one_mul, Matrix.mul_assoc, Jᵀ.nonsing_inv_mul (J.isUnit_det_transpose hu), Matrix.mul_one]

set_option maxRecDepth 4096 in
theorem covariantNorm_pullback (n : ℕ) (H J : MetricMatrix) (hu : IsUnit J.det)
    (a : (Fin n → Index5) → ℝ) :
    covariantNorm n (Jᵀ*H*J) ((tensorPower n J)ᵀ *ᵥ a) = covariantNorm n H a := by
  let P := tensorPower n J
  let Q := tensorPower n (Jᵀ*H*J)⁻¹
  have he : tensorPower n H⁻¹ = P*Q*Pᵀ := by
    calc
      _ = tensorPower n (J * (Jᵀ*H*J)⁻¹ * Jᵀ) := congrArg (tensorPower n) (inverse_metric_push H J hu).symm
      _ = _ := by rw [tensorPower_mul, tensorPower_mul, tensorPower_transpose]
  rw [norm_as_pair, norm_as_pair, he]
  change Real.sqrt ((Pᵀ *ᵥ a) ⬝ᵥ (Q *ᵥ Pᵀ *ᵥ a)) = Real.sqrt (a ⬝ᵥ ((P*Q*Pᵀ) *ᵥ a))
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec a P, ← mulVec_transpose]

/-- Enumerate the four covariant slots in the order occurring in the
matrix formula for curvature, without enumerating the 625 components. -/
theorem sum_curvature_slots (f : (Fin 4 → Index5) → ℝ) :
    (∑ I, f I) = ∑ a, ∑ b, ∑ v, ∑ u, f ![u,v,a,b] := by
  let e : (Index5 × Index5 × Index5 × Index5) ≃ (Fin 4 → Index5) :=
    { toFun := fun s => ![s.2.2.2,s.2.2.1,s.1,s.2.1]
      invFun := fun I => (I 2,I 3,I 1,I 0)
      left_inv := fun ⟨_,_,_,_⟩ => rfl
      right_inv := fun I => by ext i; fin_cases i <;> rfl }
  calc
    _ = ∑ s, f (e s) := (e.sum_comp f).symm
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl

end Ricci5.LocalMetric
