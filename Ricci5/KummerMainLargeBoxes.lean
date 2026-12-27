import Ricci5.KummerMainSmallBoxes

/-! # Two-point Hölder bounds across changing cap sizes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

variable {E : Triple} {f : Fn} {M r : ℝ}

def Weighted (s : Setup) (D : Set Point) (f : Fn) (M : ℝ) : Prop :=
  (∀ u ∈ D, |f u| ≤ M*s.ρ u^s.p.γ) ∧
  ∀ u ∈ D, ∀ v ∈ D, |f v - f u| ≤
    M * (max (s.ρ u) (s.ρ v))^(s.p.γ-s.p.α) * (distP u v)^s.p.α

theorem change_scale (h : u ∈ s.domain) (m : 0 ≤ M) (d : s.ρ u ≤ r) :
    M*s.ρ u^(s.p.γ-s.p.α) ≤ M*r^(s.p.γ-s.p.α) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pos h).le d s.p.γ_gap.le) m

theorem CloseBound.pair (g : s.CloseBound l E f M)
    (j : s.Small l) (b : E ∈ s.ball l) (m : 0 ≤ M)
    (i : u ∈ s.domain) (k : v ∈ s.domain) (t : v.1 ≤ u.1)
    (rp : 0 < r) (hu : s.ρ u ≤ r) (hv : s.ρ v ≤ r) :
    |f v - f u| ≤ 9*M * r^(s.p.γ-s.p.α) * (distP u v)^s.p.α := by
  let d := distP u v
  have e : 0 ≤ d := (close_dist u v).nn
  have a := s.p.holder.pos
  have x := change_scale i m hu
  have y := change_scale k m hv
  have n : 0 ≤ M*r^(s.p.γ-s.p.α)*d^s.p.α := by positivity
  change _ ≤ _ * d^s.p.α
  rcases e.eq_or_lt with e|e
  · have z := close_dist u v
    rw [←show 0 = distP u v from e] at z
    have h : v = u := Prod.ext
      (sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using z.time)))
      (sub_eq_zero.mp (abs_nonpos_iff.mp z.space))
    rw [h,sub_self,abs_zero]; positivity
  rcases lt_or_ge d (s.actual l E u) with p|p
  · apply ((g u i).2 v k t d e p le_rfl).trans
    apply (mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ d^s.p.α)).trans
    linarith only [n]
  have t₁ := Real.rpow_le_rpow (actual_pos i j.pos b).le p a.le
  have t₂ := Real.rpow_le_rpow (actual_pos k j.pos b).le (other j b i k t p le_rfl) a.le
  rw [Real.mul_rpow (by norm_num) e.le] at t₂
  have t₃ : (8:ℝ)^s.p.α ≤ 8 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) s.p.holder.lt.le
  have g₁ := (g u i).1.trans (mul_le_mul x t₁ (by have := actual_pos i j.pos b; positivity)
    (by positivity))
  have g₂ := (g v k).1.trans (mul_le_mul y (t₂.trans
    (mul_le_mul_of_nonneg_right t₃ (by positivity))) (by have := actual_pos k j.pos b; positivity)
    (by positivity))
  apply (abs_sub _ _).trans
  linarith only [g₁,g₂]

theorem CloseBound.weighted (g : s.CloseBound l E f M)
    (j : s.Small l) (b : E ∈ s.ball l) (m : 0 ≤ M) : s.Weighted s.domain f (9*M) := by
  constructor
  · intro u h
    have z := pos h
    have p := Real.rpow_le_rpow (actual_pos h j.pos b).le (actual_weight j b h) s.p.holder.pos.le
    apply ((g u h).1.trans (mul_le_mul_of_nonneg_left p (by positivity))).trans
    rw [mul_assoc,←Real.rpow_add z,sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro u i v k
  rcases le_total v.1 u.1 with a|a
  · exact g.pair j b m i k a ((pos i).trans_le (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)
  rw [abs_sub_comm,distP_comm,max_comm]
  exact g.pair j b m k i a ((pos k).trans_le (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)

end Setup

end Ricci5.Kummer.Main
