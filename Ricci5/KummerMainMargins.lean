import Ricci5.KummerMainPower

/-! # Strict power margins in the period right hand side -/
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

structure Margin (s : Setup) (δ d e : ℝ) : Prop where
  power : 0 ≤ d-s.p.α
  spatial : 2*e + (s.p.γ-s.p.α) < (s.p.m:ℝ)*(d-s.p.α)
  amplitude : 0 < δ+(d-s.p.α)-2

theorem m_large (s : Setup) : 1000 ≤ (s.p.m:ℝ) := by exact_mod_cast s.pars.large

theorem alpha (s : Setup) : s.p.α < 1/100000 := by
  nlinarith [s.pars.small,s.m_large,s.p.holder.pos]

theorem weight (s : Setup) : s.p.γ = 2*(s.p.m:ℝ) - 1 + s.p.β := by
  simp [Params.γ,Params.w,Params.k,Params.n]
  ring

theorem regular_margin (s : Setup) : s.Margin (1/200) (2-s.p.α) 0 := by
  constructor
  · linarith [s.alpha]
  · rw [weight]
    linarith [s.pars.small,s.pars.gain,s.p.holder.pos]
  · linarith [s.alpha]

theorem inner_margin (s : Setup) : s.Margin 0 (5/2) 4 := by
  constructor
  · linarith [s.alpha]
  · rw [weight]
    linarith [s.pars.small,s.pars.gain,s.p.holder.pos,s.m_large]
  · linarith [s.alpha]

theorem intrinsic_margin (s : Setup) : s.Margin 0 4 2 := by
  constructor
  · linarith [s.alpha]
  · rw [weight]
    linarith [s.pars.small,s.pars.gain,s.p.holder.pos,s.m_large]
  · linarith [s.alpha]

def allowance (s : Setup) (δ d e l : ℝ) :=
  s.coef (2*s.U) (d-s.p.α) e (s.p.γ-s.p.α) * l^(δ+(d-s.p.α)-2)

theorem allowance_zero {δ d e : ℝ} (m : s.Margin δ d e) :
    Tendsto (s.allowance δ d e) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  unfold allowance
  simpa only [Real.zero_rpow m.amplitude.ne',mul_zero] using
    (t.rpow_const (Or.inr m.amplitude.le)).const_mul
      (s.coef (2*s.U) (d-s.p.α) e (s.p.γ-s.p.α))

theorem scale_margin {δ d e y : ℝ} (m : s.Margin δ d e)
    (h : u ∈ s.domain) (a : 0 < l) (hp : 0 < y) (hi : y ≤ 2*s.ref l u) :
    (s.ρ u/y)^s.p.α * (l^δ * y^d / s.L u^e) / (l^2 * s.ρ u^s.p.γ) ≤
      s.allowance δ d e l := by
  have q := pos h
  have b : y ≤ 2*s.U*l*s.ρ u ^ s.p.m := by
    apply hi.trans
    rw [mul_assoc,mul_assoc]
    simpa only [U,mul_assoc] using mul_le_mul_of_nonneg_left (reference_upper h a.le)
      (by norm_num : (0:ℝ) ≤ 2)
  have z := rate h a (by have := s.U_pos; positivity : 0 < 2*s.U) hp.le b m.power m.spatial.le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right z
    (show 0 ≤ l^δ/l^2 by positivity)).trans ?_)
  · rw [Real.div_rpow q.le hp.le,Real.rpow_sub hp,Real.rpow_sub q]
    apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · unfold allowance
    rw [Real.rpow_sub a (δ+(d-s.p.α)) 2,Real.rpow_add a,Real.rpow_two]
    apply le_of_eq
    ring

end Setup

end Ricci5.Kummer.Main
