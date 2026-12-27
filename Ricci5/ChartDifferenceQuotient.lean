import Ricci5.LocalHolderCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic

/-! A two-point difference-quotient estimate for a continuously
differentiable field with Hölder derivative on a convex chart. -/
noncomputable section
open Set Metric Function
namespace Ricci5.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem translated_increment_oscillation {f : E → F} {U : Set E} (cv : Convex ℝ U)
    (df : ∀ x∈U, DifferentiableAt ℝ f x) {C α : ℝ}
    (hold : ∀ x∈U, ∀ y∈U, ‖fderiv ℝ f x-fderiv ℝ f y‖≤C*dist x y^α)
    (x y h : E) (hx : x∈U) (hy : y∈U) (xh : x+h∈U) (yh : y+h∈U) :
    ‖(f (x+h)-f x)-(f (y+h)-f y)‖ ≤ (C*dist x y^α)*‖h‖ := by
  let I := segment ℝ (0:E) h
  let g := fun v : E => f (v+x)-f (v+y)
  let D := fun v : E => fderiv ℝ f (v+x)-fderiv ℝ f (v+y)
  have along {v z : E} (hv : v∈I) (hz : z∈U) (hz' : z+h∈U) : v+z∈U := by
    have e : z+v∈(fun w => z+w) '' segment ℝ (0:E) h := ⟨v,hv,rfl⟩
    rw [segment_translate_image,add_zero] at e
    simpa [add_comm] using cv.segment_subset hz hz' e
  have dg (v : E) (hv : v∈I) : HasFDerivWithinAt g (D v) I v := by
    have a := (hasFDerivAt_comp_add_right x).mpr (df _ (along hv hx xh)).hasFDerivAt
    have b := (hasFDerivAt_comp_add_right y).mpr (df _ (along hv hy yh)).hasFDerivAt
    exact (a.sub b).hasFDerivWithinAt
  have bd (v : E) (hv : v∈I) : ‖D v‖≤C*dist x y^α := by
    simpa [D,dist_add_left] using hold _ (along hv hx xh) _ (along hv hy yh)
  have b := (convex_segment (0:E) h).norm_image_sub_le_of_norm_hasFDerivWithin_le dg bd
    (left_mem_segment ℝ (0:E) h) (right_mem_segment ℝ (0:E) h)
  simp only [g,zero_add,sub_zero] at b
  rw [add_comm h x,add_comm h y] at b
  convert b using 2 <;> abel

theorem quotient_oscillation {f : E → F} {U : Set E} (cv : Convex ℝ U)
    (df : ∀ x∈U, DifferentiableAt ℝ f x) {C α : ℝ}
    (hold : ∀ x∈U, ∀ y∈U, ‖fderiv ℝ f x-fderiv ℝ f y‖≤C*dist x y^α)
    (x y v : E) {r : ℝ} (hr : r≠0) (hx : x∈U) (hy : y∈U) (xh : x+r • v∈U) (yh : y+r • v∈U) :
    ‖r⁻¹ • (f (x+r • v)-f x)-r⁻¹ • (f (y+r • v)-f y)‖ ≤ (C*dist x y^α)*‖v‖ := by
  have b := translated_increment_oscillation cv df hold x y (r • v) hx hy xh yh
  rw [←smul_sub,norm_smul]
  have out := mul_le_mul_of_nonneg_left b (norm_nonneg r⁻¹)
  rw [norm_smul] at out
  calc
    _ ≤ _ := out
    _ = _ := by rw [norm_inv]; field_simp [norm_ne_zero_iff.mpr hr]

end Ricci5.Analysis
