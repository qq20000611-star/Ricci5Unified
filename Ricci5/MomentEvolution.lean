import Ricci5.PeriodMoments
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Differentiated fibre moments after pullback to a fixed reference measure.
The density and contractions with the varying metric are included in the test. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Ricci5.PeriodMoments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First variation of a scalar test integral under pointwise differentiability.
The majorant only bounds products of the two fields and their first derivatives. -/
theorem hasDerivAt_integral_pairing {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (q w q' w' : ℝ → S → H) {t ε : ℝ} (hε : 0 < ε) (bound : S → ℝ)
    (hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => ⟪q s x, w s x⟫_ℝ) μ)
    (hi : Integrable (fun x => ⟪q t x, w t x⟫_ℝ) μ)
    (hm' : AEStronglyMeasurable (fun x => ⟪q t x, w' t x⟫_ℝ + ⟪q' t x, w t x⟫_ℝ) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t ε,
      ‖q s x‖*‖w' s x‖ + ‖q' s x‖*‖w s x‖ ≤ bound x)
    (hbi : Integrable bound μ)
    (hd : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun r => q r x) (q' s x) s ∧ HasDerivAt (fun r => w r x) (w' s x) s) :
    HasDerivAt (fun s => ∫ x, ⟪q s x, w s x⟫_ℝ ∂μ)
      (∫ x, ⟪q t x, w' t x⟫_ℝ + ⟪q' t x, w t x⟫_ℝ ∂μ) t := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x => ⟪q s x, w s x⟫_ℝ)
    (F' := fun s x => ⟪q s x, w' s x⟫_ℝ + ⟪q' s x, w s x⟫_ℝ)
    (Metric.ball_mem_nhds t hε) hm hi hm' ?_ hbi ?_).2
  · filter_upwards [hbound] with x hx
    intro s hs
    exact (norm_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _)).trans (hx s hs))
  · filter_upwards [hd] with x hx
    intro s hs
    exact (hx s hs).1.inner ℝ (hx s hs).2

/-- Second derivative along the axial coordinate, including both moving test terms. -/
theorem second_pairing {q w : ℝ → H} (hq : ContDiff ℝ 2 q) (hw : ContDiff ℝ 2 w) (z : ℝ) :
    iteratedDeriv 2 (fun y => ⟪q y, w y⟫_ℝ) z =
      ⟪q z, iteratedDeriv 2 w z⟫_ℝ + 2*⟪deriv q z, deriv w z⟫_ℝ +
      ⟪iteratedDeriv 2 q z, w z⟫_ℝ := by
  have dq := hq.differentiable (by norm_num)
  have dw := hw.differentiable (by norm_num)
  have eq : deriv (fun y => ⟪q y, w y⟫_ℝ) =
      fun y => ⟪q y, deriv w y⟫_ℝ + ⟪deriv q y, w y⟫_ℝ :=
    funext fun y => deriv_inner_apply ℝ (dq y) (dw y)
  have hdw := hw.differentiable_deriv_two
  have hdq := hq.differentiable_deriv_two
  have hsum := (((dq z).hasDerivAt.inner ℝ (hdw z).hasDerivAt).add
    ((hdq z).hasDerivAt.inner ℝ (dw z).hasDerivAt)).deriv
  simp only [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero, eq]
  change deriv (fun y => ⟪q y, deriv w y⟫_ℝ + ⟪deriv q y, w y⟫_ℝ) z = _
  exact hsum.trans (by ring)

/-- If the actual moment vanishes, its parabolic derivative gives the commutator
needed to compute the multipliers. Time is the first variable, the axis the second. -/
theorem heat_pairing_of_zero (q w : ℝ → ℝ → H) (c t z : ℝ)
    (hqt : DifferentiableAt ℝ (fun u => q u z) t)
    (hwt : DifferentiableAt ℝ (fun u => w u z) t)
    (hqz : ContDiff ℝ 2 (q t)) (hwz : ContDiff ℝ 2 (w t))
    (ht0 : (fun u => ⟪q u z, w u z⟫_ℝ) =ᶠ[𝓝 t] fun _ => 0)
    (hz0 : (fun y => ⟪q t y, w t y⟫_ℝ) =ᶠ[𝓝 z] fun _ => 0) :
    ⟪q t z, deriv (fun u => w u z) t - c • iteratedDeriv 2 (w t) z⟫_ℝ =
      -⟪deriv (fun u => q u z) t - c • iteratedDeriv 2 (q t) z, w t z⟫_ℝ +
      2*c*⟪deriv (q t) z, deriv (w t) z⟫_ℝ := by
  have time := deriv_inner_apply ℝ hqt hwt
  rw [ht0.deriv_eq] at time
  have axis := second_pairing hqz hwz z
  have hzconst : iteratedDeriv 2 (fun _ : ℝ => (0:ℝ)) z = 0 := by simp [iteratedDeriv_succ]
  rw [hz0.iteratedDeriv_eq 2, hzconst] at axis
  rw [deriv_const] at time
  simp only [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
  linear_combination -time + c * axis

end Ricci5.PeriodMoments
