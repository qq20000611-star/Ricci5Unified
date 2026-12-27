import Ricci5.KummerMarkedHessian

/-! B3 equation (5) along the fibre coordinates transported at a
fixed observation time. The second derivative is a true iterated
one-variable derivative of the period along the transported curve. -/
noncomputable section
open Matrix Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Harmonic.Diagonal
open Ricci5.PeriodMoments.KummerGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : X → ℝ} {g h : ℝ → X} {z t : ℝ} {S R T : X}

theorem axial_derivative
    (ax : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y)
    (sm : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ U (g y))
    (s : HasDerivAt g S z) (a : HasDerivAt (deriv g) R z)
    (d : DifferentiableAt ℝ (fun y => fderiv ℝ U (g y)) z) :
    deriv (deriv (U ∘ g)) z =
      deriv (fun y => fderiv ℝ U (g y) S) z + fderiv ℝ U (g z) R := by
  have first : deriv (U ∘ g) =ᶠ[𝓝 z] fun y => fderiv ℝ U (g y) (deriv g y) := by
    filter_upwards [ax,sm] with y dy du
    exact (du.hasFDerivAt.comp_hasDerivAt y dy.hasDerivAt).deriv
  have diff := (d.hasDerivAt.clm_apply a).congr_of_eventuallyEq first
  have fixed := d.hasDerivAt.clm_apply (hasDerivAt_const z S)
  rw [map_zero,add_zero] at fixed
  rw [diff.deriv,s.deriv,fixed.deriv]

theorem baseline
    (ax : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y)
    (sm : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ U (g y))
    (s : HasDerivAt g S z) (a : HasDerivAt (deriv g) R z)
    (d : DifferentiableAt ℝ (fun y => fderiv ℝ U (g y)) z)
    (time : HasDerivAt h T t) (same : h t=g z) (square : X) (c₀ : ℝ)
    {c : ℝ} {u v : Coeff} {i : Fin 3}
    (e : deriv (fun y => fderiv ℝ U (g y) S) z + fderiv ℝ U (g z) square =
      correction c u v i) :
    fderiv ℝ U (g z) (T - c₀ • (R-square)) =
      deriv (U ∘ h) t - c₀*deriv (deriv (U ∘ g)) z+c₀*correction c u v i := by
  have u₀ : DifferentiableAt ℝ U (g z) := sm.self_of_nhds
  have b := u₀.hasFDerivAt.comp_hasDerivAt_of_eq t time same.symm
  rw [b.deriv,axial_derivative ax sm s a d,← e,map_sub,map_smul,map_sub,smul_eq_mul]
  ring

end Ricci5.PeriodMoments.Harmonic.Diagonal
