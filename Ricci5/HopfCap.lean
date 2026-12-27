import Ricci5.KummerTips
import Mathlib.Analysis.Complex.Basic

/-! The real Hopf polynomial gives the complex-line direction of a pair of
complex coordinates. Keeping its three real components avoids choosing a
phase or a square root in the global replacement of an orbifold point. -/
noncomputable section
open Set Function
namespace Ricci5.Kummer.Hopf

abbrev Source := Fin 4 → ℝ
abbrev Ray := Fin 3 → ℝ
def mass (x : Source) : ℝ := x 0^2 + x 1^2 + x 2^2 + x 3^2
def size (v : Ray) : ℝ := v 0^2 + v 1^2 + v 2^2
def vector (x : Source) : Ray :=
  ![x 0^2+x 1^2-x 2^2-x 3^2, 2*(x 0*x 2+x 1*x 3), 2*(x 0*x 3-x 1*x 2)]

theorem size_vector (x : Source) : size (vector x) = mass x ^ 2 := by
  simp [size, vector, mass]
  ring

theorem vector_neg (x : Source) : vector (-x) = vector x := by
  ext i
  fin_cases i <;> simp [vector]

theorem mass_neg (x : Source) : mass (-x) = mass x := by simp [mass]
theorem mass_nonneg (x : Source) : 0 ≤ mass x := by unfold mass; positivity
theorem size_smul (r : ℝ) (v : Ray) : size (r • v) = r^2*size v := by
  simp only [size, Pi.smul_apply, smul_eq_mul]
  ring

theorem component_le_mass (x : Source) (i : Fin 4) : x i^2 ≤ mass x := by
  have h : x i^2 ≤ ∑ k : Fin 4, x k^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
  simpa only [Fin.sum_univ_four,mass,add_assoc] using h

theorem component_le_size (v : Ray) (i : Fin 3) : v i^2 ≤ size v := by
  have h : v i^2 ≤ ∑ k : Fin 3, v k^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)
  simpa only [Fin.sum_univ_three,size,add_assoc] using h

theorem mass_eq_zero_iff (x : Source) : mass x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    change x i = 0
    exact sq_eq_zero_iff.mp (le_antisymm ((component_le_mass x i).trans_eq h) (sq_nonneg _))
  · rintro rfl
    simp [mass]

theorem size_eq_zero_iff (v : Ray) : size v = 0 ↔ v=0 := by
  constructor
  · intro h
    ext i
    change v i = 0
    exact sq_eq_zero_iff.mp (le_antisymm ((component_le_size v i).trans_eq h) (sq_nonneg _))
  · rintro rfl
    simp [size]

theorem ray_norm_le_one {v : Ray} (hv : size v ≤ 1) : ‖v‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact (component_le_size v i).trans hv

@[fun_prop] theorem continuous_mass : Continuous mass := by unfold mass; fun_prop
@[fun_prop] theorem continuous_size : Continuous size := by unfold size; fun_prop
@[fun_prop] theorem continuous_vector : Continuous vector := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [vector] <;> fun_prop

abbrev Sphere := {v : Ray // size v = 1}
def north : Sphere := ⟨![1,0,0], by change (1:ℝ)^2+0^2+0^2=1; norm_num⟩
end Ricci5.Kummer.Hopf
