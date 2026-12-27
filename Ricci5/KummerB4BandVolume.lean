import Ricci5.KummerB4Annuli

/-! # Mode density times physical volume on each annulus -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {U : Type*} [MeasurableSpace U]
open MeasureTheory
variable {μ : Measure U} {p : Scale} {r : U → Scale} {K : ℝ}

namespace Annuli
variable (a : Annuli μ p r K)
def charge (p : Scale) (r : U → Scale) (n : ℕ) : U → ℝ :=
  (band p r n).indicator (fun _ => p.a^2/(p.dyadic n)^4*p.pairBudget)

omit [MeasurableSpace U] in
theorem charge_nn (n : ℕ) (x : U) : 0 ≤ charge p r n x := by
  exact indicator_nonneg (fun _ _ => mul_nonneg (div_nonneg (sq_nonneg _)
    (pow_nonneg (dyadic_pos p n).le _)) p.pair_pos.le) x

include a
theorem cover_bill {N : ℕ} (h : 1 < p.dyadic (N+1)) (x : U) :
    (r x).bill ≤ ∑ n ∈ Finset.range (N+1), charge p r n x := by
  obtain ⟨n,t,e⟩ := a.cover h x
  apply le_trans _ (Finset.single_le_sum (f:=fun n => charge p r n x)
    (fun m _ => charge_nn m x) t)
  rw [charge,indicator_of_mem e,Scale.bill,a.budget,Scale.mode,a.scale]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _)
    (pow_pos (dyadic_pos p n) 4) (pow_le_pow_left₀ (dyadic_pos p n).le e.1 4)) p.pair_pos.le

variable [IsFiniteMeasure μ]
theorem cost (n : ℕ) : Integrable (charge p r n) μ :=
  (integrable_const _).indicator (a.measurable n)

omit [IsFiniteMeasure μ] in
theorem paid (n : ℕ) :
    ∫ x, charge p r n x ∂μ ≤ K*(p.a^2*p.pairBudget) := by
  rw [charge,integral_indicator (a.measurable n),setIntegral_const,smul_eq_mul]
  have b := dyadic_pos p n
  apply (mul_le_mul_of_nonneg_right (a.volume n)
    (mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg b.le _)) p.pair_pos.le)).trans
  exact le_of_eq (by field_simp)
end Annuli
end Testing

end Ricci5.Kummer.Residual
