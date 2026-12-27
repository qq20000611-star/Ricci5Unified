import Ricci5.KummerChartTailCompactness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! Derivative bounds and convergence on an exhaustion. Regularity on a
fixed ball is only needed from a ball-dependent index onwards. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.ChartCompactness
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => fderiv ℝ


def TailDifferentiable (u : ℕ → E → V) : Prop :=
  ∀ p, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ y ∈ ball p r, DifferentiableAt ℝ (u n) y

theorem TailDifferentiable.subseq {u : ℕ → E → V} (h : TailDifferentiable u)
    {φ : ℕ → ℕ} (hm : StrictMono φ) : TailDifferentiable (u ∘ φ) := by
  intro x
  obtain ⟨r,hr,H⟩ := h x
  exact ⟨r,hr,hm.tendsto_atTop.eventually H⟩

theorem TailDifferentiable.identify [CompleteSpace V] {u : ℕ → E → V}
    {v : E → V} {d : E → E →L[ℝ] V} (hd : TailDifferentiable u)
    (hv : ConvergesAround u v) (hg : ConvergesAround (fun n => D (u n)) d) (p : E) :
    HasFDerivAt v (d p) p := by
  obtain ⟨r,hr,H⟩ := hd p
  obtain ⟨φ,hφ,reg⟩ := extraction_of_eventually_atTop H
  have conv : TendstoLocallyUniformlyOn (fun n => D (u (φ n))) d atTop (ball p r) :=
    (hg.subseq hφ).locallyUniform.tendstoLocallyUniformlyOn
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball conv
    (fun n z hz => (reg n z hz).hasFDerivAt)
    (fun z _ => (hv.subseq hφ).pointwise z) (mem_ball_self hr)

theorem tail_equi_of_bound {u : ℕ → E → V}
    (H : ∀ p, ∃ r C : ℝ, 0<r ∧ ∀ᶠ n in atTop, ∀ y ∈ ball p r,
      DifferentiableAt ℝ (u n) y ∧ ‖D (u n) y‖ ≤ C) :
    TailEquicontinuous u := by
  intro p ε he
  obtain ⟨r,C,hr,h⟩ := H p
  have cont : Continuous (fun t : ℝ => C*t) := continuous_const.mul continuous_id
  obtain ⟨δ,hδ,hc⟩ := Metric.continuous_iff.mp cont 0 ε he
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  filter_upwards [h] with n hn y hy
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  have e := (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hn z hz).1) (fun z hz => (hn z hz).2) (mem_ball_self hr) (mem_ball.mpr hy₁)
  have hs := hc (dist y p) (by simpa using! hy₂)
  rw [Real.dist_eq,mul_zero,sub_zero,dist_eq_norm] at hs
  rw [dist_eq_norm]
  exact e.trans_lt ((le_abs_self _).trans_lt hs)

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem tail_equi_of_holder {u : ℕ → E → V}
    (H : ∀ p, ∃ r C α : ℝ, 0<r ∧ 0<α ∧ ∀ᶠ n in atTop, ∀ y ∈ ball p r,
      dist (u n y) (u n p) ≤ C * dist y p ^ α) :
    TailEquicontinuous u := by
  intro p ε he
  obtain ⟨r,C,α,hr,ha,h⟩ := H p
  have cont : Continuous (fun t : ℝ => C*t^α) :=
    continuous_const.mul (Real.continuous_rpow_const ha.le)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuous_iff.mp cont 0 ε he
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  filter_upwards [h] with n hn y hy
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  have hs := hc (dist y p) (by simpa using! hy₂)
  rw [Real.dist_eq,Real.zero_rpow ha.ne',mul_zero,sub_zero] at hs
  exact (hn y (mem_ball.mpr hy₁)).trans_lt ((le_abs_self _).trans_lt hs)

end Ricci5.Kummer.ChartCompactness
