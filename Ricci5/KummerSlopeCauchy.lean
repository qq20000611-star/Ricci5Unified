import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A two-point bound on difference quotients yields a derivative in a
complete normed space. Both points vary in the same punctured neighbourhood. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.RealGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A : ℝ → F} {t : ℝ}

theorem hasDerivAt_of_cauchy_slopes
    (h : ∀ r : ℝ, 0 < r → ∃ U ∈ 𝓝[≠] t,
      ∀ a ∈ U, ∀ b ∈ U, ‖slope A t a - slope A t b‖ ≤ r) :
    ∃ v, HasDerivAt A v t := by
  simp_rw [hasDerivAt_iff_tendsto_slope]
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨U,hU,bound⟩ := h (ε/2) (half_pos he)
  refine ⟨slope A t '' U,image_mem_map hU,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [dist_eq_norm]
  exact (bound a ha b hb).trans_lt (half_lt_self he)

theorem hasDerivAt_of_slope_bound {q : ℝ → ℝ}
    (hq : Tendsto q (𝓝[≠] t) (𝓝 0))
    (h : ∃ U ∈ 𝓝[≠] t, ∀ a ∈ U, ∀ b ∈ U,
      ‖slope A t a - slope A t b‖ ≤ q a + q b) :
    ∃ v, HasDerivAt A v t := by
  obtain ⟨U,hU,bound⟩ := h
  apply hasDerivAt_of_cauchy_slopes
  intro r hr
  refine ⟨U ∩ {a | q a < r/2},inter_mem hU (hq.eventually_lt_const (half_pos hr)),?_⟩
  rintro a ⟨ha,sa⟩ b ⟨hb,sb⟩
  exact (bound a ha b hb).trans ((add_le_add sa.le sb.le).trans_eq (add_halves r))

end Ricci5.Kummer.RealGeometry
