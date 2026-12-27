import Ricci5.KummerOuterDegree

/-! # Sharp truncation of the parabolic jet on the punctured ancient model -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

theorem Power.estimate (f : Power F d c M) (w : Word) :
    ∃ A : ℝ, ∀ {b : ℝ} {z : Y}, 0 < b → d + gauge z ≤ b →
      |lift b F w z| ≤ A * b ^ (c - (Kummer.AxisHeat.degree w : ℝ)) := by
  obtain ⟨n,h⟩ := exists_nat_gt (c+1)
  obtain ⟨C,u,e⟩ := (bandR.all w).rapid (n+8)
  refine ⟨C * (M * 2^(c+1)) * total / μ₀,?_⟩
  intro b z p g
  have j := Outer.bound (f.sampled p g h.le) (zero_le_one.trans u) e
  rw [lift,abs_div,abs_of_pos mass_pos,abs_mul,abs_of_pos (by positivity : 0 < (b^Kummer.AxisHeat.degree w)⁻¹)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j (by positivity))
    mass_pos.le).trans_eq ?_
  rw [Real.rpow_sub p,Real.rpow_natCast]
  ring

theorem Ancient.vanish (r : Ancient T F) (f : Power F d c M) (a : z.1 ≤ T)
    (w : Word) {L : Filter ℝ} [L.NeBot]
    (b : ∀ᶠ s in L, 0 < s ∧ d + gauge z ≤ s)
    (u : Tendsto (fun x => x ^ (c - (Kummer.AxisHeat.degree w : ℝ))) L (𝓝 0)) : lift 1 F w z = 0 := by
  obtain ⟨A,q⟩ := f.estimate w
  apply abs_nonpos_iff.mp
  have e : Tendsto (fun x => A * x ^ (c - (Kummer.AxisHeat.degree w : ℝ))) L (𝓝 0) := by
    simpa only [mul_zero] using! u.const_mul A
  apply le_of_tendsto_of_tendsto tendsto_const_nhds e
  filter_upwards [b] with x h
  rw [r.agreement one_pos h.1 w a]
  exact q h.1 h.2

theorem Ancient.high (r : Ancient T F) (f : Power F d c M) (a : z.1 ≤ T)
    (e : c < Kummer.AxisHeat.degree w) : lift 1 F w z = 0 := by
  refine r.vanish f a w ((eventually_gt_atTop 0).and (eventually_ge_atTop _)) ?_
  simpa only [neg_sub] using! tendsto_rpow_neg_atTop (sub_pos.mpr e)

theorem Ancient.low (r : Ancient 0 F) (f : Power F 0 c M)
    (e : (Kummer.AxisHeat.degree w:ℝ) < c) : lift 1 F w 0 = 0 := by
  refine r.vanish f (z:=0) le_rfl w (L:=𝓝[>] 0) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact ⟨h,by rw [gauge_zero,add_zero]; exact le_of_lt h⟩
  have q := sub_pos.mpr e
  have l : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [Real.zero_rpow q.ne'] using! l.rpow_const (Or.inr q.le)

end Ricci5.Outer
