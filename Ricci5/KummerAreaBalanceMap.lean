import Ricci5.KummerAreaBalance

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The common correction to the sixteen additive periods stays within
the polynomial regime for the density of every tip. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

def balanceMap (P : BackgroundScale) (u : Tip → ℝ) (b : Tip) : ℝ :=
  (Real.pi + u b) / balanceRoot P u - Real.pi

theorem balanceMap_zero (P : BackgroundScale) : balanceMap P 0 = 0 := by
  funext b
  simp [balanceMap,balance_zero]

theorem balanceMap_mem (P : BackgroundScale) {u : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    balanceMap P u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2) := by
  obtain ⟨lo,hi⟩ := balance_bounds P hu
  have pos : 0 < balanceRoot P u := lt_of_lt_of_le (by norm_num) lo
  rw [mem_closedBall,dist_zero_right] at hu ⊢
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ Real.pi / 2)).mpr
  intro b
  have hb := (norm_le_pi_norm u b).trans hu
  rw [Real.norm_eq_abs,abs_le] at hb
  rw [Real.norm_eq_abs,balanceMap,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ pos]
    linarith [Real.pi_pos,mul_le_mul_of_nonneg_left hi Real.pi_pos.le]
  · rw [sub_le_iff_le_add,div_le_iff₀ pos]
    linarith [Real.pi_pos,mul_le_mul_of_nonneg_left lo Real.pi_pos.le]

theorem balanceRoot_smoothAt (P : BackgroundScale) {u : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (balanceRoot P) u := by
  have pos : 0 < balanceRadicand P u :=
    lt_of_lt_of_le (by norm_num) (balance_radicand_bounds P hu).1
  have h : ContDiff ℝ (⊤ : ℕ∞) (balanceRadicand P) := by
    unfold balanceRadicand
    fun_prop (disch := first | exact (referenceMass_positive P).ne' | exact Real.pi_ne_zero)
  exact h.contDiffAt.sqrt pos.ne'

theorem balanceMap_smooth (P : BackgroundScale) :
    ContDiffOn ℝ (⊤ : ℕ∞) (balanceMap P) (ball (0 : Tip → ℝ) (Real.pi/8)) := by
  intro u hu
  have h := ball_subset_closedBall hu
  have pos : 0 < balanceRoot P u := lt_of_lt_of_le (by norm_num) (balance_bounds P h).1
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro b
  exact ((contDiffAt_const.add (contDiff_apply ℝ ℝ b).contDiffAt).div
    (balanceRoot_smoothAt P h) pos.ne').sub contDiffAt_const

end Ricci5.Kummer.RealGeometry
