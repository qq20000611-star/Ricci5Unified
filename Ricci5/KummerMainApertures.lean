import Ricci5.KummerMainPower

/-! # The two prescribed moving powers and the order of choices -/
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

def I (s : Setup) (l : ℝ) (u : Point) := s.ref l u ^ ((43:ℝ)/100)
def outer (s : Setup) (l : ℝ) (u : Point) := s.ref l u ^ ((42:ℝ)/100)

structure Small (s : Setup) (l : ℝ) : Prop where
  pos : 0 < l
  unit : l ≤ 1
  narrow : s.price 1 0 l ≤ 1/2
  collar : s.price (1/100) 0 l ≤ 1/4
  length : s.price (42/100) 1 l ≤ 1

theorem eventually_small (s : Setup) : ∀ᶠ l in 𝓝[>] 0, s.Small l := by
  have t : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, t.eventually (ge_mem_nhds zero_lt_one),
    (s.price_zero (d:=1) zero_lt_one 0).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (s.price_zero (d:=1/100) (by norm_num) 0).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (s.price_zero (d:=42/100) (by norm_num) 1).eventually (ge_mem_nhds zero_lt_one)]
    with l a b c d e using ⟨a,b,c,d,e⟩

theorem unweighted (h : u ∈ s.domain) (a : 0 < l) {d : ℝ} (dp : 0 ≤ d) :
    s.ref l u^d ≤ s.price d 0 l := by
  simpa only [Real.rpow_zero,div_one] using power (e:=0) h a dp (by rw [mul_zero]; positivity)

namespace Small
variable (j : s.Small l) (h : u ∈ s.domain)
include j h

theorem half : s.ref l u ≤ 1/2 := by
  simpa using (unweighted h j.pos (d:=1) zero_le_one).trans j.narrow

theorem core : s.ref l u / s.I l u ≤ s.price (57/100) 0 l := by
  have e : s.ref l u / s.I l u = s.ref l u ^ ((57:ℝ)/100) := by
    rw [show (57:ℝ)/100 = 1-43/100 by norm_num,Real.rpow_sub (ref_pos h j.pos),Real.rpow_one]
    rfl
  rw [e]
  exact unweighted h j.pos (by norm_num)

theorem inner : s.ref l u ≤ s.I l u := by
  simpa [I] using Real.rpow_le_rpow_of_exponent_ge (ref_pos h j.pos)
    ((j.half h).trans (by norm_num)) (by norm_num : (43:ℝ)/100 ≤ 1)

theorem buffer : 4*s.I l u ≤ s.outer l u := by
  have i := (unweighted h j.pos (by norm_num : (0:ℝ) ≤ 1/100)).trans j.collar
  have k := mul_le_mul_of_nonneg_right i
    (Real.rpow_pos_of_pos (ref_pos h j.pos) ((42:ℝ)/100)).le
  rw [← Real.rpow_add (ref_pos h j.pos),show (1:ℝ)/100+42/100 = 43/100 by norm_num] at k
  unfold I outer
  linarith

theorem slow : s.outer l u / s.L u ≤ s.price (42/100) 1 l := by
  simpa [outer] using power (d:=42/100) (e:=1) h j.pos (by norm_num)
    (s.easy_gap (by norm_num) (by norm_num))

theorem long : s.outer l u ≤ s.L u := (div_le_one (Setup.length h)).mp ((j.slow h).trans j.length)

end Small

end Setup

end Ricci5.Kummer.Main
