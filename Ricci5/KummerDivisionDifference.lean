import Ricci5.KummerDivisionRegular

/-! # An exact smooth extension of the first divided difference -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Division

open MeasureTheory Metric
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {t : ℝ} {f : E × ℝ → V}

theorem affine (s : ℝ) (h : DifferentiableAt ℝ f (x,s*t)) :
    HasDerivAt (fun r => f (x,r*t)) (t • kernel f ((x,t),s)) s := by
  have d : HasDerivAt (fun r => (x,r*t)) ((0:E),t) s :=
    (hasDerivAt_const s x).prodMk (by simpa using (hasDerivAt_id' s).mul_const t)
  have l := h.hasFDerivAt.comp_hasDerivAt s d
  unfold kernel
  rw [←map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
  exact l

theorem integral [CompleteSpace V] (h : ∀ s ∈ unit, ContDiffAt ℝ 1 f (x,s*t)) :
    f (x,t) - f (x,0) = t • split f (x,t) := by
  have d : ContinuousOn (fun s => t • kernel f ((x,t),s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s m
    have a : ContinuousAt (fderiv ℝ f) (x,s*t) :=
      ((h s m).fderiv_right (m:=0) (by simp)).continuousAt
    exact (continuousAt_const.smul ((a.comp (f:=fun r => (x,r*t))
      (by fun_prop)).clm_apply continuousAt_const)).continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun r => f (x,r*t)) (f':=fun s => t • kernel f ((x,t),s))
    (fun s m => affine _ ((h s (by rwa [uIcc_of_le zero_le_one] at m)).differentiableAt
      one_ne_zero)) (d.intervalIntegrable)
  rw [one_mul,zero_mul,intervalIntegral.integral_of_le zero_le_one,
    ←integral_Icc_eq_integral_Ioc,MeasureTheory.integral_smul] at e
  exact e.symm

theorem factor [CompleteSpace V] (h : ContDiffAt ℝ 1 f (x,0)) :
    ∀ᶠ q : E × ℝ in 𝓝 (x,0), f q - f (q.1,0) = q.2 • split f q := by
  have r := tube (x:=(x,(0:ℝ))) (P:=fun y =>
    ContDiffAt ℝ 1 f (y.1.1,y.2*y.1.2)) (by
      intro t _
      have d : Continuous (fun y : (E × ℝ) × ℝ => (y.1.1,y.2*y.1.2)) := by fun_prop
      exact (show Tendsto (fun y : (E × ℝ) × ℝ => (y.1.1,y.2*y.1.2))
        (𝓝 ((x,0),t)) (𝓝 (x,0)) by simpa using d.tendsto ((x,0),t)).eventually
          (h.eventually (by simp)))
  exact r.mono fun _ k => integral k

end Ricci5.Division
