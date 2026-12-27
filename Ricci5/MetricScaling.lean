import Mathlib.Analysis.Calculus.FDeriv.Add
import Ricci5.Coordinates

/-! Constant metric rescaling in a fixed spatial chart. The scale may vary
between slices; it is fixed while taking the spatial derivatives in a slice. -/

noncomputable section
open Matrix
namespace Ricci5.LocalMetric

variable {d : ℕ} {c : ℝ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)

private theorem inverse_scale (hc : c ≠ 0) (A : Matrix (Fin d) (Fin d) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · letI := invertibleOfNonzero hc
    simpa only [invOf_eq_inv] using Matrix.inv_smul A c h
  · have hn : ¬ IsUnit (c • A).det := by
      have hz : A.det = 0 := by simpa only [isUnit_iff_ne_zero, not_not] using h
      simp [hz]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hn, Matrix.nonsing_inv_apply_not_isUnit _ h, smul_zero]

theorem partial_scale (c : ℝ) (f : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun y => c*f y) i x = c*partialDeriv f i x := by
  change fderiv ℝ (c • f) x (Pi.single i 1) = _
  rw [fderiv_const_smul_field c]
  rfl

theorem christoffel_scale (hc : c ≠ 0) (x : Fin d → ℝ) (k i j : Fin d) :
    christoffel (fun y => c • g y) x k i j = christoffel g x k i j := by
  unfold christoffel
  simp only [inverse_scale hc, Matrix.smul_apply, smul_eq_mul, partial_scale]
  apply congrArg ((1/2 : ℝ)*·)
  apply Finset.sum_congr rfl
  intro l _
  field_simp

theorem riemann_scale (hc : c ≠ 0) (x : Fin d → ℝ) (l k i j : Fin d) :
    riemann (fun y => c • g y) x l k i j = riemann g x l k i j := by
  simp only [riemann, christoffel_scale g hc]

theorem sectional_scale (hc : c ≠ 0) (x : Fin d → ℝ) (i j : Fin d) :
    coordinateSectional (fun y => c • g y) x i j = coordinateSectional g x i j / c := by
  simp only [coordinateSectional, Matrix.smul_apply, smul_eq_mul, riemann_scale g hc, mul_assoc,
    ← Finset.mul_sum]
  have hden : c*(g x i i*(c*g x j j))-(c*g x i j)^2 =
      c^2*(g x i i*g x j j-(g x i j)^2) := by ring
  rw [hden]
  by_cases hplane : g x i i*g x j j-(g x i j)^2 = 0
  · simp [hplane]
  · field_simp

end Ricci5.LocalMetric
