import Ricci5.KummerCoreArithmetic
import Ricci5.KummerBackgroundCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Admissible scales contain every sufficiently small member of the
one-parameter family a = R⁸, S = R². -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer

def cutoffDerivativeBound : ℝ := Radial.exists_derivative_bound.choose

theorem cutoffDerivativeBound_spec : 0≤cutoffDerivativeBound ∧
    ∀ u, |deriv Radial.cutoff u|≤cutoffDerivativeBound := Radial.exists_derivative_bound.choose_spec

structure BackgroundScale where
  a : ℝ
  S : ℝ
  ha : 0<a
  hS : 0<S
  fit : 2*S<(coreRadius/2)^2
  small : a^4*cutoffDerivativeBound<2*S^2

theorem small_background_scales : ∃ ε : ℝ, 0<ε ∧ ∀ R∈Ioo 0 ε,
    ∃ P : BackgroundScale, P.a=R^8 ∧ P.S=R^2 := by
  have hf : Continuous (fun R : ℝ => 2*R^2) := by fun_prop
  have hg : Continuous (fun R : ℝ => cutoffDerivativeBound*R^28) := by fun_prop
  have h₁ : ∀ᶠ R : ℝ in 𝓝 0, 2*R^2<(coreRadius/2)^2 :=
    hf.continuousAt.eventually_lt continuousAt_const (by core_bound)
  have h₂ : ∀ᶠ R : ℝ in 𝓝 0, cutoffDerivativeBound*R^28<2 :=
    hg.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  refine ⟨ε,hε,fun R hR => ?_⟩
  have hm := hh (show R∈ball (0:ℝ) ε by simpa [Real.dist_eq,abs_of_pos hR.1] using hR.2)
  refine ⟨⟨R^8,R^2,pow_pos hR.1 _,sq_pos_of_pos hR.1,hm.1,?_⟩,rfl,rfl⟩
  calc
    (R^8)^4*cutoffDerivativeBound = (cutoffDerivativeBound*R^28)*(R^2)^2 := by ring
    _ < _ := mul_lt_mul_of_pos_right hm.2 (sq_pos_of_pos (sq_pos_of_pos hR.1))

end Ricci5.Kummer
