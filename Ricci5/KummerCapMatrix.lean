import Ricci5.KummerWeightedComparison

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coercivity of the real part of the cap form near its diagonal
model. The entrywise estimate does not require Hermitian symmetry. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Wirtinger ChartCompactness

private theorem cap_entry {a b : ℂ} (h : ‖a - b‖ ≤ 1/64) (u v : ℂ) :
    (b * u * star v).re - (a * u * star v).re ≤
      (1/64) * (Complex.normSq u + Complex.normSq v) := by
  rw [← Complex.sub_re,← sub_mul,← sub_mul]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star,norm_sub_rev,mul_assoc,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  apply (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg u) (norm_nonneg v))).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  nlinarith only [sq_nonneg (‖u‖ - ‖v‖),sq_nonneg ‖u‖,sq_nonneg ‖v‖]

theorem cap_matrix_coercive {H : Fin 2 → Fin 2 → ℂ}
    (h : ∀ i j, ‖H i j - ![![(1:ℂ)/2,0],![0,2]] i j‖ ≤ 1/64) (w : C2) :
    realSquare w ≤ 4 * (∑ i, ∑ j, H i j * component w i * star (component w j)).re := by
  have diagonal (a : ℝ) (u : ℂ) :
      ((a : ℂ) * u * star u).re = a * Complex.normSq u := by
    rw [mul_assoc,Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]
  have d₀ := diagonal (1/2) w.1
  have d₁ := diagonal 2 w.2
  push_cast at d₀ d₁
  have h₀₀ := cap_entry (h 0 0) w.1 w.1
  have h₀₁ := cap_entry (h 0 1) w.1 w.2
  have h₁₀ := cap_entry (h 1 0) w.2 w.1
  have h₁₁ := cap_entry (h 1 1) w.2 w.2
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,Complex.zero_re] at h₀₀ h₀₁ h₁₀ h₁₁
  simp only [realSquare,Fin.sum_univ_two,component,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.add_re]
  linarith only [d₀,d₁,h₀₀,h₀₁,h₁₀,h₁₁,Complex.normSq_nonneg w.1,Complex.normSq_nonneg w.2]

end Ricci5.Kummer.RealGeometry
