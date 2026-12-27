import Ricci5.KummerClassicalJet
import Ricci5.KummerHolderMollify

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The ball and weight of a Hölder bound are unchanged by averaging.
Only translates in the support of the kernel have to obey the bound. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

open MeasureTheory
variable {s α J : ℝ} {S : Set E} {k : E → ℝ}

private theorem average_abs_le {μ : Measure E} (hk : Integrable k μ)
    (mass : (∫ t, k t ∂μ) = 1) (pos : ∀ t, 0 ≤ k t)
    {f : E → ℝ} {B : ℝ} (h : ∀ t ∈ Function.support k, |f t| ≤ B) :
    |∫ t, k t * f t ∂μ| ≤ B := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hk.mul_const B) ?_).trans_eq ?_
  · filter_upwards with t
    rw [norm_mul,Real.norm_of_nonneg (pos _),Real.norm_eq_abs]
    by_cases ht : k t = 0
    · simp [ht]
    exact mul_le_mul_of_nonneg_left (h _ ht) (pos _)
  · rw [integral_mul_const,mass,one_mul]

theorem jet_box_average {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {μ : Measure E} {a : E → Z →L[ℝ] ℝ} {g : E → Z}
    (hs : 0 < s) (hj : 0 ≤ J) (hk : Integrable k μ)
    (mass : (∫ t, k t ∂μ) = 1) (pos : ∀ t, 0 ≤ k t)
    (int : ∀ x ∈ S, Integrable (fun t => k t • g (x-t)) μ)
    (bounds : ∀ t ∈ Function.support k, Box S s α (fun x => a x (g (x-t))) J) :
    Box S s α (fun x => a x (∫ t, k t • g (x-t) ∂μ)) J := by
  have eq (x : E) (hx : x ∈ S) :
      a x (∫ t, k t • g (x-t) ∂μ) = ∫ t, k t * a x (g (x-t)) ∂μ := by
    rw [← (a x).integral_comp_comm (int x hx)]
    simp only [map_smul,smul_eq_mul]
  have it (x : E) (hx : x ∈ S) : Integrable (fun t => k t * a x (g (x-t))) μ := by
    simpa only [Function.comp_def,map_smul,smul_eq_mul] using
      (a x).integrable_comp (int x hx)
  refine ⟨hj,fun x hx => ?_,?_⟩
  · rw [eq _ hx]
    exact average_abs_le hk mass pos (fun t ht => (bounds t ht).sup x hx)
  intro x hx y hy
  rw [eq _ hx,eq _ hy,← integral_sub (it _ hx) (it _ hy)]
  simp only [← mul_sub]
  have sp := Real.rpow_pos_of_pos hs α
  apply (le_div_iff₀' sp).mp
  exact average_abs_le hk mass pos (fun t ht =>
    (le_div_iff₀' sp).mpr ((bounds t ht).osc x hx y hy))

end Ricci5.Kummer.Schauder.SecondOrder
