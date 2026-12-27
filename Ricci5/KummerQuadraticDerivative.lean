import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A quadratic remainder in the target norm gives a genuine parameter
derivative. No completeness assumption on the target is needed. -/
open Filter Topology
namespace Ricci5.Kummer.RealGeometry

theorem quadratic_remainder_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {d : X} {b M : ℝ}
    (h : ∀ᶠ c in 𝓝 b, ‖f c - f b - (c-b) • d‖ ≤ M*‖c-b‖^2) : HasDerivAt f d b := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have lim : Tendsto (fun c => M * ‖c-b‖) (𝓝 b) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=M)).mul
      ((tendsto_id : Tendsto id (𝓝 b) (𝓝 b)).sub (tendsto_const_nhds (x:=b))).norm
  filter_upwards [h,lim.eventually_lt_const hε] with c hc bound
  apply hc.trans
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound.le (norm_nonneg _)

end Ricci5.Kummer.RealGeometry
