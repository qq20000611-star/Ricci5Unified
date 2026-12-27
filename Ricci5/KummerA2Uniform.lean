import Ricci5.KummerA2RegularSolution
import Ricci5.KummerA2Annular

/-! # One constant valid for all sources, both parities and all annular boxes -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Prices (r : Radius) (s : Collar) (B a θ C : ℝ) : Prop where
  pos : 0 < C
  regular : regularCost B a ≤ C
  rough : roughCost B a * exteriorCost r s a θ ≤ C
  rebuild : 2 * whitneyCost B θ * exteriorCost r s a θ ≤ C
  scaled : annularCost B a θ * exteriorCost r s a θ ≤ C
  corrected : reducedCost B θ * exteriorCost r s a θ ≤ C

variable {r : Radius} {s : Collar} {B a θ C M N : ℝ}

def commonCost (r : Radius) (s : Collar) (B a θ : ℝ) :=
  regularCost B a + (roughCost B a + 2 * whitneyCost B θ +
    annularCost B a θ + reducedCost B θ) * exteriorCost r s a θ

theorem prices (r s) (d : 0 < B) (p : Gap a θ) :
    Prices r s B a θ (commonCost r s B a θ) := by
  have t := exterior_pos r s a θ
  have u := regularCost_pos d p.alpha
  have v := zero_lt_one.trans_le (roughCost_one d p.alpha)
  have g := whitneyCost_pos B p.theta
  have h := p.price B
  have j := reducedCost_pos B p.theta
  unfold commonCost
  constructor <;> nlinarith [mul_pos v t,mul_pos g t,mul_pos h t,mul_pos j t]

theorem Prices.extension (c : Prices r s B a θ C) (p : Gap a θ) (m : 0 ≤ M) :
    whitneyCost B θ * (exteriorCost r s a θ*M) ≤ C*M := by
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ m
  exact le_trans (by nlinarith [mul_pos (whitneyCost_pos B p.theta) (exterior_pos r s a θ)])
    c.rebuild

theorem Prices.combined (c : Prices r s B a θ C) (m : 0 ≤ M) (n : 0 ≤ N) :
    regularCost B a*N + 2*(whitneyCost B θ*(exteriorCost r s a θ*M)) ≤ C*(N+M) := by
  rw [mul_add,←mul_assoc 2,←mul_assoc (2*whitneyCost _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_right c.regular n)
    (mul_le_mul_of_nonneg_right c.rebuild m)

end Ricci5.Kummer.AxisHeat
