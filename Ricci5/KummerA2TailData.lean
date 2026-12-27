import Ricci5.KummerA2Radius

/-! # From local annular size and an exterior bound to a uniform vanishing rate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def exterior (r : Radius) (s : Collar) (T : ℝ) :=
  {z ∈ slab T | s.δ₀/2 ≤ r.ρ z.2}

structure Tail (r : Radius) (s : Collar) (T a θ M : ℝ) (F : Field) : Prop where
  exp : Gap a θ
  nn : 0 ≤ M
  zero : ∀ z ∈ slab T, r.ρ z.2 = 0 → F z = 0
  localSup : ∀ z ∈ slab T, 0 < r.ρ z.2 → r.ρ z.2 ≤ s.δ₀ →
    Bdd (box T z (s.κ*r.ρ z.2)) F (M * (r.ρ z.2)^(1+θ))
  localOsc : ∀ z ∈ slab T, 0 < r.ρ z.2 → r.ρ z.2 ≤ s.δ₀ →
    Osc (box T z (s.κ*r.ρ z.2)) F a (M * (r.ρ z.2)^(1+θ-a))
  farSup : Bdd (exterior r s T) F M
  farOsc : Osc (exterior r s T) F a M

def wall (s : Collar) (a θ : ℝ) :=
  1 + (s.δ₀/2)^(-(1+θ)) + (s.δ₀/2)^(-(1+θ-a))

variable {r : Radius} {s : Collar} {T a θ M : ℝ} {F : Field}

theorem wall_one (s : Collar) (a θ : ℝ) : 1 ≤ wall s a θ := by
  have := s.outer
  unfold wall
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem wall_pos (s : Collar) (a θ : ℝ) : 0 < wall s a θ :=
  zero_lt_one.trans_le (wall_one _ _ _)

theorem pay {x y C p : ℝ} (d : 0 < x) (j : x ≤ y) (l : 0 < p)
    (q : x^(-p) ≤ C) (m : 0 ≤ M) : M ≤ C*M*y^p := by
  have u := Real.rpow_le_rpow_of_nonpos d j (neg_nonpos.mpr l.le)
  have v := d.trans_le j
  rw [Real.rpow_neg v.le] at u
  rw [mul_right_comm]
  exact le_mul_of_one_le_left m (by
    simpa only [inv_mul_cancel₀ (Real.rpow_pos_of_pos v p).ne'] using
      mul_le_mul_of_nonneg_right (u.trans q) (Real.rpow_pos_of_pos v p).le)

namespace Tail
variable (f : Tail r s T a θ M F)
include f

theorem center {z : Y} (t : z ∈ slab T) :
    |F z| ≤ wall s a θ * M * (r.ρ z.2)^(1+θ) := by
  have m := f.nn
  have n := r.nn z.2
  have v := wall_pos s a θ
  have b := s.outer
  rcases n.eq_or_lt with c|c
  · rw [f.zero z t c.symm,abs_zero]; positivity
  rcases le_total (r.ρ z.2) s.δ₀ with h|h
  · apply (f.localSup z t c h z ⟨t,Near.refl z (mul_pos s.width c).le⟩).trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left m (wall_one _ _ _)) (by positivity)
  have j : s.δ₀/2 ≤ r.ρ z.2 := by linarith
  apply (f.farSup z ⟨t,j⟩).trans
  apply pay (by positivity) j f.exp.source _ m
  unfold wall
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
end Tail

end Ricci5.Kummer.AxisHeat
