import Ricci5.KummerB4LogBudget
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Dyadic annuli of a fixed relative marking and control of their number -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {U : Type*} [MeasurableSpace U]
open MeasureTheory
variable {μ : Measure U} {p : Scale} {r : U → Scale} {K : ℝ}

def band (p : Scale) (r : U → Scale) (n : ℕ) :=
  {x : U | p.dyadic n ≤ (r x).s ∧ (r x).s < p.dyadic (n+1)}

structure Annuli (μ : Measure U) (p : Scale) (r : U → Scale) (K : ℝ) : Prop where
  scale : ∀ x, (r x).a = p.a
  length : ∀ x, (r x).L = p.L
  parameter : ∀ x, (r x).ε = p.ε
  measurable : ∀ n, MeasurableSet (band p r n)
  positive : 1 ≤ K
  volume : ∀ n, μ.real (band p r n) ≤ K*(p.dyadic n)^4

namespace Annuli
variable (a : Annuli μ p r K)
theorem dyadic_pos (p : Scale) (n : ℕ) : 0 < p.dyadic n := mul_pos p.pos (pow_pos (by norm_num) _)

theorem exists_index {s : ℝ} (h : p.a ≤ s) :
    ∃ n : ℕ, p.dyadic n ≤ s ∧ s < p.dyadic (n+1) := by
  obtain ⟨n,t,u⟩ := exists_nat_pow_near ((one_le_div p.pos).mpr h) (by norm_num : (1:ℝ)<2)
  exact ⟨n,by rw [Scale.dyadic,mul_comm]; exact (le_div_iff₀ p.pos).mp t,
    by rw [Scale.dyadic,mul_comm p.a]; exact (div_lt_iff₀ p.pos).mp u⟩

include a

theorem cover {N : ℕ} (h : 1 < p.dyadic (N+1)) (x : U) :
    ∃ n ∈ Finset.range (N+1), x ∈ band p r n := by
  obtain ⟨n,l,u⟩ := exists_index (p:=p) (s:=(r x).s) ((a.scale x).symm.le.trans (r x).radius)
  have e : p.a * 2^n < p.a * 2^(N+1) := (l.trans (r x).unit).trans_lt h
  have t := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (lt_of_mul_lt_mul_left e p.pos.le)
  exact ⟨n,Finset.mem_range.mpr t,l,u⟩

theorem budget (x : U) : (r x).pairBudget = p.pairBudget := by
  simp only [Scale.pairBudget,Scale.slack,a.scale,a.length,a.parameter]

theorem lower (x : U) : p.a ≤ (r x).s := (a.scale x).symm.le.trans (r x).radius
end Annuli
end Testing

end Ricci5.Kummer.Residual
