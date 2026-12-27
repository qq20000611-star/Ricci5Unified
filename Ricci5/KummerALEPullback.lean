import Ricci5.KummerALEAffineTT
import Ricci5.KummerALETiltBounds

/-! # The actual shifted metric in the same coframe used in the thermal test -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate Quaternion
variable {p y j : C2} {c e : ℂ} {side : Bool}

variable [FlatShape]

open EguchiHanson.AngularForms.FrameJet

theorem metric_components (ha : 0 < a) (h : x ∈ chart a) (j : Space4) :
    let V := adaptedForm a x *ᵥ j
    metricSquare (a^2) (eulerPoint a x) (eulerTangent a x j) = V ⬝ᵥ V := by
  dsimp only
  rw [metric_euler_pullback ha h,coframe_values]
  simp only [dotProduct,Fin.sum_univ_four,cons_val_zero,cons_val_one,cons_val_two,
    cons_val_three,head_cons,tail_cons]
  unfold sphereSquare fibreSquareEuler
  linear_combination -(x 0)^2/4*((j 1)^2+(Real.sin (x 1)*j 2)^2)*(Real.sin_sq_add_cos_sq (x 3))

theorem pull_metric (ha : 0 < a) (h : x ∈ chart a) (j : Space4) :
    let V := eulerJac a x *ᵥ j
    V ⬝ᵥ (sym (a^2) (fromEuler a x) *ᵥ V) =
      metricSquare (a^2) (eulerPoint a x) (eulerTangent a x j) := by
  dsimp only
  rw [sym,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,coframe_change ha h]
  exact (metric_components ha h j).symm

omit [FlatShape] in
theorem angular_jac (b : ℝ) (x : Space4) (u : Spin) :
    eulerJac b x *ᵥ beta (b^2) u (fromEuler b x) = beta (b^2) u (fromEuler b x) := by
  funext i
  fin_cases i <;> simp [eulerJac,Matrix.mulVec_diagonal,beta_zero]

omit [FlatShape] in
theorem tangent_add (a z : ℝ) (x j k : Space4) :
    eulerTangent a x (j + z • k) = eulerTangent a x j + z • eulerTangent a x k := by
  apply Prod.ext <;> simp [eulerTangent,Complex.real_smul] <;> ring

theorem pull_shift (ha : 0 < a) (h : x ∈ chart a) (j : Space4) (u : Spin) (z : ℝ) :
    let V := eulerJac a x *ᵥ j + z • beta (a^2) u (fromEuler a x)
    V ⬝ᵥ (sym (a^2) (fromEuler a x) *ᵥ V) =
      shifted false (a^2) u (eulerPoint a x) (eulerTangent a x j) z := by
  have m := pull_metric ha h (j + z • beta (a^2) u (fromEuler a x))
  dsimp only at m
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,angular_jac,tangent_add,tangent_field ha h] at m
  exact m

end Ricci5.ALE
