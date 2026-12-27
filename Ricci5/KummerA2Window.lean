import Ricci5.KummerA2HeatIdentity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # An exact lag partition and its smooth compactly supported edge -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def edge : ContDiffBump (2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

theorem edge_zero {t : ℝ} (e : t ≤ 1 ∨ 3 ≤ t) : edge t = 0 := by
  apply edge.zero_of_le_dist
  rw [Real.dist_eq]
  change 1 ≤ _
  rcases e with h|h
  · linarith [neg_le_abs (t-2)]
  · linarith [le_abs_self (t-2)]

theorem edge_lag : Lag edge := by
  refine ⟨edge.contDiff,fun t p => edge_zero ?_⟩
  simp only [window,mem_Icc] at p
  by_contra! j
  exact p ⟨by linarith [j.1],by linarith [j.2]⟩

def primitive (t : ℝ) := ∫ s in (0:ℝ)..t, edge s
def cut (t : ℝ) := primitive (4*t)-primitive t

theorem prim_diff (t : ℝ) : HasDerivAt primitive (edge t) t :=
  intervalIntegral.integral_hasDerivAt_right (edge.continuous.intervalIntegrable _ _)
    edge.continuous.stronglyMeasurable.stronglyMeasurableAtFilter edge.continuous.continuousAt

theorem prim_smooth : ContDiff ℝ ∞ primitive := by
  rw [contDiff_infty_iff_deriv,show deriv primitive = ⇑edge from funext fun t => (prim_diff t).deriv]
  exact ⟨fun t => (prim_diff t).differentiableAt,edge.contDiff⟩

theorem cut_diff (t : ℝ) : deriv cut t = 4 * edge (4*t) - edge t := by
  have a := ((prim_diff (4*t)).scomp t ((hasDerivAt_id' t).const_mul 4)).sub (prim_diff t)
  simpa only [smul_eq_mul,mul_one] using! a.deriv

theorem cut_lag : Lag cut := by
  refine ⟨(prim_smooth.comp (contDiff_const.mul contDiff_id)).sub prim_smooth,fun t p => ?_⟩
  have a := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (edge.continuous.intervalIntegrable (0:ℝ) t) (edge.continuous.intervalIntegrable t (4*t))
  have z : (∫ x in t..4*t, edge x) = 0 := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ))]
    · simp
    intro x hx
    apply edge_zero
    simp only [window,mem_Icc] at p
    rw [mem_uIcc] at hx
    by_contra! h
    rcases hx with hx|hx <;> exact p ⟨by linarith,by linarith⟩
  rw [z,add_zero] at a
  exact sub_eq_zero.mpr a.symm

end Ricci5.Kummer.AxisHeat
