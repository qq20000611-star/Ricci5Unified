import Ricci5.KummerA4Translated
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # An odd periodic smooth cutoff supported in two prescribed neighborhoods -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

open Metric

structure Cutoff (z r : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  odd : ∀ x, χ (-x) = -χ x
  periodic : Function.Periodic χ (2*Real.pi)
  one : χ =ᶠ[𝓝 z] fun _ => 1
  off : ∀ x ∈ Mirror.away z r, χ x = 0

theorem cutoff (hz : z ∈ Ioo 0 Real.pi) (d : 0 < r) : ∃ χ, Cutoff z r χ := by
  obtain ⟨l,i,h⟩ := Mirror.q_gap hz d
  have k := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  let f : ContDiffBump (0:ℝ) := ⟨l/2,l,half_pos i,half_lt_self i⟩
  let g : ContDiffBump (Real.sin z) :=
    ⟨Real.sin z/2,Real.sin z,half_pos k,half_lt_self k⟩
  let χ := fun x => f (Mirror.q z x)*(g (Real.sin x)-g (-Real.sin x))
  refine ⟨χ,?_,?_,?_,?_,?_⟩
  · exact (f.contDiff.comp (show ContDiff ℝ ∞ (Mirror.q z) by unfold Mirror.q; fun_prop)).mul
      ((g.contDiff.comp Real.contDiff_sin).sub (g.contDiff.comp Real.contDiff_sin.neg))
  · intro x; simp only [χ,Mirror.q_even,Real.sin_neg,neg_neg]; ring
  · intro x; simp only [χ,Mirror.q_period z x,Real.sin_add_two_pi]
  · have u : Tendsto (Mirror.q z) (𝓝 z) (𝓝 0) := by
      simpa only [show Mirror.q z z = 0 by simp [Mirror.q]] using!
        (show Continuous (Mirror.q z) by unfold Mirror.q; fun_prop).tendsto z
    filter_upwards [u.eventually f.eventuallyEq_one,
      (Real.continuous_sin.tendsto z).eventually g.eventuallyEq_one,
      (Real.continuous_sin.tendsto z).eventually (lt_mem_nhds k)] with x v w a
    have e : g (-Real.sin x) = 0 := g.zero_of_le_dist (by
      change Real.sin z ≤ dist (-Real.sin x) (Real.sin z)
      rw [Real.dist_eq,abs_of_nonpos (by linarith)]; linarith)
    simp only [χ,v,w,e,Pi.one_apply,sub_zero,one_mul]
  intro x y
  have t : f (Mirror.q z x) = 0 := f.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero]; exact h x y)
  simp [χ,t]

theorem Cutoff.negative (a : Cutoff z r χ) : χ =ᶠ[𝓝 (-z)] fun _ => -1 := by
  have h : Tendsto (fun x : ℝ => -x) (𝓝 (-z)) (𝓝 z) := by
    simpa using! continuous_neg.tendsto (-z)
  filter_upwards [h.eventually a.one] with x i
  change χ (-x) = 1 at i
  rw [a.odd] at i; linarith

theorem Cutoff.localization (a : Cutoff z r χ) :
    ∃ R : ℝ, 0 < R ∧ (∀ x, |x-z| < R → χ =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ x, |x-(-z)| < R → χ =ᶠ[𝓝 x] fun _ => -1) := by
  obtain ⟨i,u,k⟩ := Metric.mem_nhds_iff.mp a.one
  obtain ⟨j,v,l⟩ := Metric.mem_nhds_iff.mp a.negative
  refine ⟨min i j,by positivity,fun x h => mem_of_superset (isOpen_ball.mem_nhds ?_) k,
    fun x h => mem_of_superset (isOpen_ball.mem_nhds ?_) l⟩
  · rw [mem_ball,Real.dist_eq]; exact (lt_min_iff.mp h).1
  rw [mem_ball,Real.dist_eq]; exact (lt_min_iff.mp h).2

end Anchor

end Ricci5.Kummer.Terminal
