import Ricci5.KummerAreaBalance

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Normalized tip losses lie in a compact simplex. Allowing zero weights
and zero complementary mass preserves the bounds on the radicand, even
at the boundary of the simplex. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

def massBody : Set (Tip → ℝ) := {w | (∀ b, 0 ≤ w b) ∧ ∑ b, w b ≤ 1}

def massWeights (P : BackgroundScale) (b : Tip) : ℝ := tipMass P b / referenceMass P

def massRad (w v : Tip → ℝ) : ℝ :=
  1 + ∑ b, ((1 + v b/Real.pi)^2 - 1) * w b

theorem massBody_compact : IsCompact massBody := by
  have closed : IsClosed massBody := by
    change IsClosed (Set.Ici (0 : Tip → ℝ) ∩ {w : Tip → ℝ | ∑ b, w b ≤ 1})
    exact isClosed_Ici.inter (isClosed_le (by fun_prop) continuous_const)
  apply (isCompact_Icc (a:=(0 : Tip → ℝ)) (b:=1)).of_isClosed_subset closed
  intro w hw
  exact ⟨hw.1,fun b => (Finset.single_le_sum (f:=w) (fun i _ => hw.1 i)
    (Finset.mem_univ b)).trans hw.2⟩

theorem massWeights_mem (P : BackgroundScale) : massWeights P ∈ massBody := by
  have hp := referenceMass_positive P
  refine ⟨fun b => (div_pos (tipMass_positive P b) hp).le,?_⟩
  unfold massWeights
  rw [← Finset.sum_div, tipMass_sum, div_le_iff₀ hp, one_mul]
  exact sub_le_self _ (actualVolume_positive P).le

theorem massRad_eq (P : BackgroundScale) (v : Tip → ℝ) :
    massRad (massWeights P) v = balanceRadicand P v := by
  simp only [massRad, massWeights, balanceRadicand, ← mul_div_assoc, Finset.sum_div]

theorem massRad_bounds {w v : Tip → ℝ} (hw : w ∈ massBody)
    (hv : v ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    (7/8:ℝ)^2 ≤ massRad w v ∧ massRad w v ≤ (9/8:ℝ)^2 := by
  have low : (7/8:ℝ)^2 * ∑ b, w b ≤ ∑ b, (1 + v b/Real.pi)^2 * w b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (balance_ratio_bounds hv b).1 2) (hw.1 b)
  have high : (∑ b, (1 + v b/Real.pi)^2 * w b) ≤ (9/8:ℝ)^2 * ∑ b, w b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (hw.1 b)
    have h := balance_ratio_bounds hv b
    exact pow_le_pow_left₀ (by linarith [h.1]) h.2 2
  simp only [massRad, sub_mul, one_mul, Finset.sum_sub_distrib]
  constructor <;> linarith only [hw.2, low, high]

theorem massRad_pos {w v : Tip → ℝ} (hw : w ∈ massBody)
    (hv : v ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) : 0 < massRad w v :=
  lt_of_lt_of_le (by norm_num) (massRad_bounds hw hv).1

end Ricci5.Kummer.RealGeometry
