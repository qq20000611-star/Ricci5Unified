import Ricci5.KummerA2Jets

/-! # Recovering the one-sided derivative from a bounded sequence of classical equations -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

theorem recover {T : ℝ} {v g : ℝ → ℝ} (a : ContinuousOn g (Icc 0 T))
    (h : ∀ s ∈ Icc 0 T, v s = ∫ t in (0:ℝ)..s, g t) {s : ℝ} (j : s ∈ Icc 0 T) :
    HasDerivWithinAt v (g s) (Icc 0 T) s := by
  let q := fun t => max 0 (min T t)
  have u : 0 ≤ T := j.1.trans j.2
  have e (t) : q t ∈ Icc 0 T := ⟨le_max_left _ _,max_le u (min_le_left _ _)⟩
  have b (t) (m : t ∈ Icc 0 T) : (g ∘ q) t = g t := by
    simp only [Function.comp_def,q,min_eq_right m.2,max_eq_right m.1]
  have c : Continuous (g ∘ q) := a.comp_continuous (by unfold q; fun_prop) e
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 s)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have f (r) (p : r ∈ Icc 0 T) : v r = ∫ t in (0:ℝ)..r, (g ∘ q) t := by
    rw [h r p]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le p.1]
    exact fun t x => (b t ⟨x.1,x.2.trans p.2⟩).symm
  rw [b s j] at d
  exact d.hasDerivWithinAt.congr f (f s j)

/-- Pointwise convergence of the derivative is only required on `(0,t]`. -/
theorem integrate_limit {v d : ℕ → ℝ → ℝ} {s C k : ℝ} {g : ℝ → ℝ}
    (h : 0 ≤ s) (a : ∀ n t, HasDerivAt (v n) (d n t) t) (j : ∀ n, v n 0 = 0)
    (c : ∀ n, Continuous (d n)) (b : ∀ n, ∀ t ∈ Ioc 0 s, |d n t| ≤ C)
    (l : ∀ t ∈ Ioc 0 s, Tendsto (fun n => d n t) atTop (𝓝 (g t)))
    (x : Tendsto (fun n => v n s) atTop (𝓝 k)) : k = ∫ t in (0:ℝ)..s, g t := by
  rw [intervalIntegral.integral_of_le h]
  have m : IntegrableOn (fun _ : ℝ => C) (Ioc 0 s) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  have y := tendsto_integral_of_dominated_convergence (F:=d) (f:=g)
    (fun _ => C) (fun n => (c n).aestronglyMeasurable) m
    (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun t r => by
      rw [Real.norm_eq_abs]; exact b n t r)
    ((ae_restrict_mem measurableSet_Ioc).mono l)
  have q (n) : (∫ t in Ioc 0 s, d n t) = v n s := by
    rw [←intervalIntegral.integral_of_le h,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => a n t) ((c n).intervalIntegrable _ _),j n,sub_zero]
  simp only [q] at y
  exact tendsto_nhds_unique x y

end Ricci5.Kummer.AxisHeat
