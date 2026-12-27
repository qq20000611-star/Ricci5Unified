import Ricci5.SliceAlgebra

/-! Orthonormalization on a coordinate two-plane and polarization of a
quadratic strain bound. All formulas keep the off-diagonal entry. -/

noncomputable section
open Matrix
namespace Ricci5.LocalMetric

variable {n : Type*} [Fintype n] [DecidableEq n]

def formValue (M : Matrix n n ℝ) (u v : n → ℝ) : ℝ := u ⬝ᵥ (M *ᵥ v)

def coordinatePlane (i j : n) : Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ ({Pi.single i 1, Pi.single j 1} : Set (n → ℝ))

def planeFirst (G : Matrix n n ℝ) (i : n) : n → ℝ :=
  (Real.sqrt (G i i))⁻¹ • (Pi.single i 1 : n → ℝ)

def planeSecond (G : Matrix n n ℝ) (i j : n) : n → ℝ :=
  (Real.sqrt (G i i)/Real.sqrt (planeGram G i j)) •
    ((Pi.single j 1 : n → ℝ) - (G i j/G i i) • (Pi.single i 1 : n → ℝ))

omit [DecidableEq n] in
theorem formValue_symmetric {M : Matrix n n ℝ} (hs : ∀ i j, M i j = M j i) (u v : n → ℝ) :
    formValue M u v = formValue M v u := by
  unfold formValue
  rw [dotProduct_mulVec, dotProduct_comm]
  congr 1
  ext k
  apply Finset.sum_congr rfl
  intro j _
  change u j*M j k = M k j*u j
  rw [hs j k, mul_comm]

private theorem on_frame (M G : Matrix n n ℝ) (i j : n) (hs : M j i = M i j) :
    formValue M (planeFirst G i) (planeFirst G i) = (Real.sqrt (G i i))⁻¹^2 * M i i ∧
    formValue M (planeFirst G i) (planeSecond G i j) =
      ((Real.sqrt (G i i))⁻¹*(Real.sqrt (G i i)/Real.sqrt (planeGram G i j))) *
        (M i j - (G i j/G i i)*M i i) ∧
    formValue M (planeSecond G i j) (planeSecond G i j) =
      (Real.sqrt (G i i)/Real.sqrt (planeGram G i j))^2 *
        (M j j - 2*(G i j/G i i)*M i j + (G i j/G i i)^2*M i i) := by
  simp only [formValue, planeFirst, planeSecond, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_single_one,
    smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, single_one_dotProduct,
    Matrix.col_apply, smul_eq_mul, hs]
  constructor
  · ring
  constructor <;> ring

theorem plane_orthonormal {G : Matrix n n ℝ} (hg : G.PosDef) {i j : n} (hij : i ≠ j) :
    formValue G (planeFirst G i) (planeFirst G i) = 1 ∧
    formValue G (planeFirst G i) (planeSecond G i j) = 0 ∧
    formValue G (planeSecond G i j) (planeSecond G i j) = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := on_frame G G i j (real_metric_symm hg j i)
  have hi := metric_diag_pos hg i
  have hd := planeGram_pos hg hij
  have hi' := (Real.sqrt_pos.mpr hi).ne'
  have hd' := (Real.sqrt_pos.mpr hd).ne'
  rw [h₁,h₂,h₃]
  constructor
  · field_simp
    exact (Real.sq_sqrt hi.le).symm
  constructor
  · simp [hi.ne']
  · rw [div_pow, Real.sq_sqrt hi.le, Real.sq_sqrt hd.le]
    field_simp [hi.ne', hd.ne']
    unfold planeGram
    ring

theorem frame_determinant {G : Matrix n n ℝ} (hg : G.PosDef) (M : Matrix n n ℝ)
    {i j : n} (hij : i ≠ j) (hm : M j i = M i j) :
    formValue M (planeFirst G i) (planeFirst G i) * formValue M (planeSecond G i j) (planeSecond G i j) -
      (formValue M (planeFirst G i) (planeSecond G i j))^2 =
      (M i i*M j j-(M i j)^2)/planeGram G i j := by
  obtain ⟨h₁,h₂,h₃⟩ := on_frame M G i j hm
  have hi := metric_diag_pos hg i
  have hd := planeGram_pos hg hij
  rw [h₁,h₂,h₃]
  have factor : (Real.sqrt (G i i))⁻¹ * (Real.sqrt (G i i)/Real.sqrt (planeGram G i j)) =
      (Real.sqrt (planeGram G i j))⁻¹ := by field_simp [(Real.sqrt_pos.mpr hi).ne']
  rw [factor]
  simp only [mul_pow, div_pow, inv_pow, Real.sq_sqrt hi.le, Real.sq_sqrt hd.le]
  field_simp [hi.ne', hd.ne']
  ring

omit [DecidableEq n] in
private theorem quadratic_add (M : Matrix n n ℝ) (u v : n → ℝ) :
    formValue M (u+v) (u+v) =
      formValue M u u + formValue M u v + formValue M v u + formValue M v v := by
  simp only [formValue, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

omit [DecidableEq n] in
private theorem quadratic_sub (M : Matrix n n ℝ) (u v : n → ℝ) :
    formValue M (u-v) (u-v) =
      formValue M u u - formValue M u v - formValue M v u + formValue M v v := by
  simp only [formValue, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  ring

/-- A quadratic estimate controls the mixed entry in an orthonormal pair
with the same constant. -/
theorem plane_polarization {G S : Matrix n n ℝ} (hg : G.PosDef)
    (hs : ∀ i j, S i j = S j i) {a C : ℝ} {i j : n}
    (h : ∀ v ∈ coordinatePlane i j, |a*formValue S v v| ≤ C*formValue G v v) (hij : i ≠ j) :
    |a*formValue S (planeFirst G i) (planeFirst G i)| ≤ C ∧
    |a*formValue S (planeSecond G i j) (planeSecond G i j)| ≤ C ∧
    |a*formValue S (planeFirst G i) (planeSecond G i j)| ≤ C := by
  let u := planeFirst G i
  let v := planeSecond G i j
  let P := coordinatePlane i j
  have ei : (Pi.single i 1 : n → ℝ) ∈ P := Submodule.subset_span (by simp)
  have ej : (Pi.single j 1 : n → ℝ) ∈ P := Submodule.subset_span (by simp)
  have hu : u ∈ P := P.smul_mem _ ei
  have hv : v ∈ P := P.smul_mem _ (P.sub_mem ej (P.smul_mem _ ei))
  obtain ⟨h₁,h₂,h₃⟩ := plane_orthonormal hg hij
  refine ⟨by simpa only [h₁, mul_one] using h (planeFirst G i) hu,
    by simpa only [h₃, mul_one] using h (planeSecond G i j) hv, ?_⟩
  have hplus := h (u+v) (P.add_mem hu hv)
  have hminus := h (u-v) (P.sub_mem hu hv)
  have hG : formValue G v u = formValue G u v := formValue_symmetric (real_metric_symm hg) v u
  have hS := formValue_symmetric hs v u
  rw [quadratic_add G, hG, show formValue G u u = 1 from h₁,
    show formValue G u v = 0 from h₂, show formValue G v v = 1 from h₃] at hplus
  rw [quadratic_sub G, hG, show formValue G u u = 1 from h₁,
    show formValue G u v = 0 from h₂, show formValue G v v = 1 from h₃] at hminus
  have hid : 4*(a*formValue S u v) = a*formValue S (u+v) (u+v) - a*formValue S (u-v) (u-v) := by
    rw [quadratic_add, quadratic_sub, hS]
    ring
  have he := abs_sub (a*formValue S (u+v) (u+v)) (a*formValue S (u-v) (u-v))
  rw [← hid, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))] at he
  change |a*formValue S u v| ≤ C
  linarith

end Ricci5.LocalMetric
