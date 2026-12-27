import Ricci5.KummerKatoShell

/-! # A tunable shell error for the integrated divergence square -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

theorem square_pair (x y : Space4) (a b : ℝ) :
    0 ≤ 4*a^2 * (x ⬝ᵥ x) + 8*a*b * (y ⬝ᵥ x) + 4*(b^2 * (y ⬝ᵥ y)) := by
  simp only [dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => by nlinarith only [sq_nonneg (2*a*x i+2*b*y i)]

theorem young_pair (u : 0 < ε) (x y : Space4) {a : ℝ} (l : 0 ≤ a) (r : a ≤ 1) (b : ℝ) :
    0 ≤ (4*a^2 * (x ⬝ᵥ x) + 8*a*b * (y ⬝ᵥ x) + ε*(b^2 * (y ⬝ᵥ y))) +
      16/ε * (x ⬝ᵥ x) := by
  simp only [dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := mul_le_mul_of_nonneg_right (pow_le_one₀ l r (n:=2)) (sq_nonneg (4*x i))
  apply nonneg_of_mul_nonneg_right _ u
  field_simp
  nlinarith only [h,sq_nonneg (4*a*x i+ε*b*y i),mul_nonneg u.le (sq_nonneg (2*a*x i))]

theorem Static.positive (p : Static H C) (m : y ∈ regularBox 1) (n : ℕ) :
    0 ≤ work H n y + 4*radialCost H n y := by
  rw [p.work_value m]
  exact square_pair _ _ _ _

theorem Static.improved (p : Static H C) (m : y ∈ regularBox 1) (n : ℕ) (u : 0 < ε) :
    0 ≤ work H n y + ε*radialCost H n y + 16/ε * (far n).indicator (energy H) y := by
  rw [p.work_value m]
  by_cases h : y ∈ far n
  · rw [Set.indicator_of_mem h]
    exact young_pair u _ _ (cutoff_nonneg _) (cutoff_le_one _) _
  rw [Set.indicator_of_notMem h,radialCost,edge_zero (Or.inl (lt_of_not_ge h))]
  have := energy_nn H y
  simp
  positivity

end Ricci5.Kato
