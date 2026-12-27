import Ricci5.KummerA5Growth

/-! # Control of all Hölder pairs in terminal boxes, including pairs across scales -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {c M L A r h : ℝ} {f : Fn} {u y : Point}

def apertureCost (p : Params) := (2 * (1/p.κ + 1))^p.α * 2^(p.γ-p.α)
theorem apertureCost_pos (p : Params) : 0 < apertureCost p := by
  have := p.aperture.1; unfold apertureCost; positivity

theorem far_cost (a : Box p c r u) (b : p.κ * p.ρ c u ≤ h)
    (d : 0 < h) (k : 0 < r) (e : Close u y h) (s : Box p c r y) :
    p.ρ c y ^ p.γ ≤ apertureCost p * r^(p.γ-p.α) * h^p.α := by
  have l := p.aperture.1
  have v : p.ρ c u ≤ 1/p.κ*h := by
    rw [one_div,←div_eq_inv_mul,le_div_iff₀ l]; linarith
  have g : p.ρ c y ≤ (2*(1/p.κ+1))*h := by
    linarith [((Box.of_mem c a.mem).join e s.mem).rad]
  have z := p.ρ_nn c y
  have q := Real.rpow_le_rpow z g p.holder.pos.le
  rw [Real.mul_rpow (by positivity) d.le] at q
  have w : p.ρ c y ≤ 2*r := s.rad
  · have j := Real.rpow_le_rpow z w p.γ_gap.le
    rw [Real.mul_rpow (by norm_num) k.le] at j
    have t := mul_le_mul q j (Real.rpow_nonneg z _) (by positivity)
    rw [←Real.rpow_add_of_nonneg z p.holder.pos.le p.γ_gap.le,add_sub_cancel] at t
    exact t.trans_eq (by unfold apertureCost; ring)


def holderCost (p : Params) (M L A : ℝ) :=
  2*A*apertureCost p + L*2^(p.γ-p.α) + M/(p.R/2)^(p.γ-p.α)

theorem local_osc (a : LocalF p c f p.γ L) (g : GlobalF p f M)
    (m : 0 ≤ M) (l : 0 ≤ L) (n : 0 ≤ A)
    (v : ∀ u ∈ p.strip, |f u| ≤ A * p.ρ c u ^ p.γ)
    (k : 0 < r) (j : Box p c r u) (s : Box p c r y)
    (d : 0 < h) (e : distP u y ≤ h) (b : y.1 ≤ u.1) :
    |f y-f u| ≤ holderCost p M L A * r^(p.γ-p.α) * h^p.α := by
  have t := (close_dist u y).inc e
  have := p.radius.1
  have z := apertureCost_pos p
  unfold holderCost
  by_cases hh : p.κ * p.ρ c u ≤ h
  · apply (abs_sub _ _).trans
    have q := mul_le_mul_of_nonneg_left (far_cost j hh d k t s) n
    have w := mul_le_mul_of_nonneg_left (far_cost j hh d k (.refl u d.le) j) n
    apply (add_le_add ((v _ s.mem).trans q) ((v _ j.mem).trans w)).trans
    rw [←two_mul]
    calc
      _ = 2*A*apertureCost p * r^(p.γ-p.α) * h^p.α := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hu : h < p.κ * p.ρ c u := lt_of_not_ge hh
  have x := p.ρ_nn c u
  by_cases hr : p.ρ c u < p.R
  · have w : Centre p c u := ⟨j.mem,x.lt_of_ne (by intro y; rw [←y,mul_zero] at hu; linarith),hr⟩
    have i : y ∈ window p c u :=
      ⟨s.mem,t.space.trans_lt hu,sub_nonneg.mpr b,
       (le_abs_self _).trans (t.symm.time.trans (pow_le_pow_left₀ d.le hu.le _))⟩
    apply ((a w).osc w.self i d e).trans
    have u₁ := Real.rpow_le_rpow x j.rad p.γ_gap.le
    rw [Real.mul_rpow (by norm_num) k.le] at u₁
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (mul_le_mul_of_nonneg_left u₁ l).trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  apply (g.osc j.mem s.mem d e).trans
  have b₁ := Real.rpow_le_rpow (by positivity : 0 ≤ p.R/2) (show p.R/2 ≤ r by
    linarith [j.rad]) p.γ_gap.le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    M = M / (p.R/2)^(p.γ-p.α) * (p.R/2)^(p.γ-p.α) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity)) b₁ (by positivity) (by positivity)

end Ricci5.Kummer.Terminal
