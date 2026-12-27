import Ricci5.KummerMainReference

/-! # Uniform weighted power counting on the entire open slab -/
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

/-- Coefficient before multiplication by λ^d. A positive w measures the
extra decay available to the large-box source norm. -/
def coef (s : Setup) (M d e w : ℝ) : ℝ :=
  M^d / s.r^e * (3:ℝ)^((s.p.m:ℝ)*d - 2*e - w)

theorem rate {M d e w y : ℝ} (h : u ∈ s.domain) (a : 0 < l) (mp : 0 < M)
    (hp : 0 ≤ y) (bound_y : y ≤ M*l*s.ρ u ^ s.p.m)
    (dp : 0 ≤ d) (gap : 2*e+w ≤ (s.p.m:ℝ)*d) :
    y^d / (s.L u^e * s.ρ u^w) ≤ s.coef M d e w * l^d := by
  have q := pos h
  have r := s.ap.pos
  calc
    _ ≤ (M*l*s.ρ u ^ s.p.m)^d / (s.L u^e * s.ρ u^w) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hp bound_y dp)
        (by have := length h; positivity)
    _ = M^d / s.r^e * s.ρ u^((s.p.m:ℝ)*d - 2*e - w) * l^d := by
      rw [length_eq h,Real.mul_rpow (mul_pos mp a).le (pow_nonneg q.le _),
        Real.mul_rpow mp.le a.le,Real.mul_rpow r.le (sq_nonneg _),
        Real.rpow_sub q,Real.rpow_sub q,Real.rpow_natCast_mul q.le]
      rw [show (2:ℝ)*e = (↑(2:ℕ):ℝ)*e by norm_num,Real.rpow_natCast_mul q.le]
      ring
    _ ≤ _ := by
      unfold coef
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow q.le (bound h) (by linarith)) (by positivity)) (by positivity)

def U (s : Setup) := Real.sqrt (2*s.C)

theorem U_pos (s : Setup) : 0 < s.U := Real.sqrt_pos.mpr (by have := s.B.pos; positivity)

def price (s : Setup) (d e l : ℝ) := s.coef s.U d e 0 * l^d

theorem power (h : u ∈ s.domain) (a : 0 < l) {d e : ℝ}
    (dp : 0 ≤ d) (gap : 2*e ≤ (s.p.m:ℝ)*d) :
    s.ref l u^d / s.L u^e ≤ s.price d e l := by
  simpa only [price,Real.rpow_zero,mul_one] using
    rate (w:=0) h a s.U_pos (ref_pos h a).le (reference_upper h a.le) dp (by simpa using gap : 2*e+0 ≤ _)

theorem price_zero (s : Setup) {d : ℝ} (dp : 0 < d) (e : ℝ) :
    Tendsto (s.price d e) (𝓝[>] 0) (𝓝 0) := by
  have l : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  unfold price
  simpa only [Real.zero_rpow dp.ne',mul_zero] using
    (l.rpow_const (Or.inr dp.le)).const_mul (s.coef s.U d e 0)

theorem easy_gap (s : Setup) {e d : ℝ} (dp : 0 ≤ d) (h : 2*e ≤ 1000*d) :
    2*e ≤ (s.p.m:ℝ)*d :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast s.pars.large) dp)

theorem dstar (h : u ∈ s.domain) (a : 0 < l) :
    s.ref l u^((1:ℝ)/100) / s.L u^4 ≤ s.price (1/100) 4 l := by
  simpa using power (e:=4) (d:=1/100) h a (by norm_num) (s.easy_gap (by norm_num) (by norm_num))

theorem sixth (h : u ∈ s.domain) (a : 0 < l) :
    s.ref l u^((8:ℝ)/5) / s.L u^12 ≤ s.price (8/5) 12 l := by
  simpa using power (e:=12) (d:=8/5) h a (by norm_num) (s.easy_gap (by norm_num) (by norm_num))

end Setup

end Ricci5.Kummer.Main
