import Ricci5.KummerA2RestHolder

/-! # A single data-independent constant for the annular norm -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def secondCost (a : ℝ) := restSumCost a + parCost a * restCost
def velocityCost (B a θ : ℝ) := reducedCost B θ + 5 * secondCost a
def annularCost (B a θ : ℝ) :=
  velocityCost B a θ + restSumCost 2 + restSumCost (1+a) + timeCost (1+a)*restCost

variable {a θ : ℝ}

theorem secondCost_pos (p : Fraction a) : 0 < secondCost a :=
  add_pos (restSumCost_pos p.pos) (mul_pos p.par restCost_pos)

namespace Gap
variable (p : Gap a θ)
include p

theorem vel (B) : 0 < velocityCost B a θ :=
  add_pos (reducedCost_pos B p.theta) (mul_pos (by norm_num) (secondCost_pos p.alpha))

theorem second_vel (B) : secondCost a ≤ velocityCost B a θ := by
  unfold velocityCost; linarith [reducedCost_pos B p.theta,secondCost_pos p.alpha]

theorem annular (B) (C : ℝ)
    (j : C = velocityCost B a θ ∨ C = restSumCost 2 ∨
         C = restSumCost (1+a) ∨ C = timeCost (1+a)*restCost) :
    C ≤ annularCost B a θ := by
  have := p.vel B
  have := restSumCost_pos (by norm_num : (0:ℝ)<2)
  have := restSumCost_pos p.alpha.next
  have := mul_pos p.alpha.tick restCost_pos
  unfold annularCost
  rcases j with rfl|rfl|rfl|rfl <;> linarith

theorem price (B) : 0 < annularCost B a θ :=
  (p.vel B).trans_le (p.annular B _ (Or.inl rfl))

theorem second_price (B) : secondCost a ≤ annularCost B a θ :=
  (p.second_vel B).trans (p.annular B _ (.inl rfl))
end Gap

end Ricci5.Kummer.AxisHeat
