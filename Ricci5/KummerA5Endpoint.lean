import Ricci5.KummerA5Radial

/-! # All four pointwise estimates including both terminal events -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {u : Point} {c : ℝ}

theorem Params.event_of_zero (s : u ∈ p.strip) (e : p.ρ c u = 0) : u = event p c := by
  have h := Params.ρ_sq c s
  rw [e] at h
  exact Prod.ext (by change u.1=p.T; nlinarith [sq_nonneg (u.2-c),s.2])
    (by change u.2=c; nlinarith [s.2])

theorem deg_lt (p : Params) (i : Slot) : deg i < p.w := by
  cases i <;> simp only [deg] <;> linarith [p.large]

theorem X.at_event (w : X p b) (a : b.atEvent c) (i : Slot) :
    w.raw i (event p c) = 0 := by
  have h : ∃ K, Osc p.strip (w.raw i) p.α K := by
    cases i with
    | v => exact ⟨_,(Full.value w.global zero_lt_one (norm_nonneg _) (rect_strip p) w.deriv).osc⟩
    | z => exact ⟨_,(Full.first w.global zero_lt_one (norm_nonneg _) (rect_strip p) w.deriv).osc⟩
    | zz => exact ⟨_,w.global.hess⟩
    | t => exact ⟨_,w.global.rate⟩
  obtain ⟨K,l⟩ := h
  exact at_tip (c:=c) (L:=‖w‖) l p.holder.pos (sub_pos.mpr (deg_lt p i))
    fun v m => (w.near c a m).sup i v m.self

theorem X.radial (w : X p b) (a : b.atEvent c) (s : u ∈ p.strip) (e : p.ρ c u < p.R)
    (i : Slot) : |w.raw i u| ≤ ‖w‖ * p.ρ c u ^ (p.w-deg i) := by
  rcases (p.ρ_nn c u).eq_or_lt with d|d
  · rw [Params.event_of_zero s d.symm,w.at_event a i,abs_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (p.ρ_nn _ _) _)
  have h : Centre p c u := ⟨s,d,e⟩
  exact (w.near c a h).sup i u h.self

theorem J_pointwise (a : b.atEvent c) (v : Y p b) (s : u ∈ p.strip) (e : p.ρ c u < p.R)
    (i : Slot) : |(J p b v).raw i u| ≤ ‖J p b‖ * ‖v‖ * p.ρ c u ^ (p.w-deg i) :=
  ((J p b v).radial a s e i).trans (mul_le_mul_of_nonneg_right (J_bound v)
    (Real.rpow_nonneg (p.ρ_nn _ _) _))

end Ricci5.Kummer.Terminal
