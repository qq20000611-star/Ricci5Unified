import Ricci5.KummerA2Jets
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Derivative signs at a spatial maximum and at a one-sided time maximum -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

theorem maximum_second {f g : ℝ → ℝ} {k : ℝ} (m : ∀ s, f s ≤ f 0)
    (u : ∀ s, HasDerivAt f (g s) s) (d : HasDerivAt g k 0) :
    k ≤ 0 := by
  have q : IsLocalMax f 0 := Eventually.of_forall m
  have a := q.hasDerivAt_eq_zero (u 0)
  by_contra! j
  have e := (d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (Ioi_mem_nhds j)
  obtain ⟨δ,b,h⟩ := Metric.mem_nhdsWithin_iff.mp e
  obtain ⟨v,t,p⟩ := exists_hasDerivAt_eq_slope f g (half_pos b)
    (fun x _ => (u x).continuousAt.continuousWithinAt) (fun x _ => u x)
  have y : v ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos t.1]; linarith [t.2]
  have l : 0 < slope g 0 v := h ⟨y,t.1⟩
  rw [slope_def_field,a,sub_zero,sub_zero,p] at l
  exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (m _)) (by linarith)) t.1.le)) l

theorem maximum_time {f : ℝ → ℝ} {t T k : ℝ} (p : 0 < t) (e : t ≤ T)
    (m : ∀ s ∈ Icc 0 T, f s ≤ f t) (u : HasDerivWithinAt f k (Icc 0 T) t) :
    0 ≤ k := by
  have j : 𝓝[<] t ≤ 𝓝[Icc 0 T \ {t}] t := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT p] with s h
    exact ⟨⟨h.1.le,h.2.le.trans e⟩,h.2.ne⟩
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp u).mono_left j)
  filter_upwards [Ioo_mem_nhdsLT p] with s h
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (m s ⟨h.1.le,h.2.le.trans e⟩))
    (sub_nonpos.mpr h.2.le)

end Ricci5.Kummer.AxisHeat
