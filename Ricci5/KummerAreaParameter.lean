import Ricci5.KummerAreaCoordinate
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The additive period variable takes a fixed interval into any
prescribed relative scale neighbourhood. Every derivative is bounded
there by compactness of the same closed interval. -/
noncomputable section
open Metric Set Filter Topology
namespace Ricci5.Kummer.RealGeometry

theorem area_parameter {η : ℝ} (he : 0 < η) :
    ∃ (ρ : ℝ) (D : ℕ → ℝ), 0 < ρ ∧ ρ ≤ Real.pi/2 ∧
      MapsTo areaCoordinate (ball (0:ℝ) ρ) (ball (1:ℝ) η) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) areaCoordinate (ball (0:ℝ) ρ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (deriv areaCoordinate) (ball (0:ℝ) ρ) ∧
      (∀ n u, u ∈ ball (0:ℝ) ρ → ‖iteratedDeriv n areaCoordinate u‖ ≤ D n) ∧
      (∀ n u, u ∈ ball (0:ℝ) ρ → ‖iteratedDeriv n (deriv areaCoordinate) u‖ ≤ D (n+1)) := by
  have near : ∀ᶠ u in 𝓝 (0:ℝ), areaCoordinate u ∈ ball (1:ℝ) η :=
    areaCoordinate_deriv.continuousAt.eventually
      (by rw [areaCoordinate_zero]; exact ball_mem_nhds _ he)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  let ρ := min r (Real.pi/2)
  have hρ : 0 < ρ := lt_min hr (half_pos Real.pi_pos)
  have le : ρ ≤ Real.pi/2 := min_le_right _ _
  have inc : closedBall (0:ℝ) ρ ⊆ ball (0:ℝ) Real.pi :=
    closedBall_subset_ball (le.trans_lt (half_lt_self Real.pi_pos))
  have base : ContDiffOn ℝ (⊤ : ℕ∞) areaCoordinate (ball (0:ℝ) Real.pi) := by
    have sm : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => 1 + u / Real.pi) :=
      contDiff_const.add (contDiff_id.div_const _)
    apply sm.contDiffOn.sqrt
    intro u hu
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt] at hu
    have low : -1 < u / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by simpa using hu.1)
    exact ne_of_gt (by linarith only [low])
  have tower (n : ℕ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv n areaCoordinate) (ball (0:ℝ) Real.pi) := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; exact base
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_ball (by simp)
  choose D hD using fun n => (isCompact_closedBall (0:ℝ) ρ).exists_bound_of_continuousOn
    ((tower n).continuousOn.mono inc)
  have inner : ball (0:ℝ) ρ ⊆ ball (0:ℝ) Real.pi := ball_subset_closedBall.trans inc
  refine ⟨ρ,D,hρ,le,fun _ hu => sub (ball_subset_ball (min_le_left _ _) hu),
    base.mono inner,(base.deriv_of_isOpen isOpen_ball (by simp)).mono inner,?_,?_⟩
  · exact fun n u hu => hD n u (ball_subset_closedBall hu)
  · intro n u hu
    rw [← iteratedDeriv_succ']
    exact hD (n+1) u (ball_subset_closedBall hu)

end Ricci5.Kummer.RealGeometry
