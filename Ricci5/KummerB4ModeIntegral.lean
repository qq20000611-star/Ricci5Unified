import Ricci5.KummerB4BandVolume

/-! # Dyadic integral bound with no logarithm in the higher-order term -/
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
def fee (K : ℝ) := 10*Scale.tally*K

theorem fee_nn (h : 1 ≤ K) : 0 ≤ fee K := by
  have := Scale.tally_pos
  have := zero_le_one.trans h
  unfold fee; positivity

variable [IsFiniteMeasure μ]
include a

theorem integrated {C : ℝ} (hC : 0 ≤ C) {f : U → ℝ}
    (e : ∀ x, ‖f x‖ ≤ C*(r x).bill) :
    ‖∫ x, f x ∂μ‖ ≤ C * fee K * p.pricePair := by
  obtain ⟨N,hN,z⟩ := exists_index p.a1
  have b := p.shell_count hN
  have hi := integrable_finsetSum (f:=charge p r) (Finset.range (N+1)) (fun n _ => a.cost n)
  have h := norm_integral_le_of_norm_le (f:=f) (hi.const_mul C)
    (Eventually.of_forall (fun x => (e x).trans
      (mul_le_mul_of_nonneg_left (a.cover_bill z x) hC)))
  rw [integral_const_mul,integral_finsetSum _ (fun n _ => a.cost n)] at h
  have hn := zero_le_one.trans a.positive
  apply h.trans
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ ≤ ∑ _i ∈ Finset.range (N+1), K*(p.a^2*p.pairBudget) :=
      Finset.sum_le_sum fun n _ => a.paid n
    _ ≤ Scale.tally*p.count*(K*(p.a^2*p.pairBudget)) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right b (mul_nonneg hn (mul_nonneg (sq_nonneg _) p.pair_pos.le))
    _ = Scale.tally*K*(p.a^2*p.pairBudget*p.count) := by ring
    _ ≤ Scale.tally*K*(10*p.pricePair) :=
      mul_le_mul_of_nonneg_left p.sum_price (mul_nonneg Scale.tally_pos.le hn)
    _ = fee K * p.pricePair := by unfold fee; ring
end Annuli
end Testing

end Ricci5.Kummer.Residual
