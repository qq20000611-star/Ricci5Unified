import Ricci5.KummerFirstQuadraticRate
import Ricci5.KummerMongePositivePath

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The first compact Poisson correction stays in the Kähler cone and
improves the uniform determinant residual from order R²⁸ to order R³². -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric RealGeometry Forms

theorem first_residual_eq_quadratic {P : BackgroundScale} [MeasurableSpace Resolved]
    (μ : Measure Resolved) [IsFiniteMeasure μ] [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ]
    {f : Resolved → ℝ} (eqn : ∀ z, mongeLinear P f z=scalarSeed P μ z) (y : Resolved) :
    mongeDensity P f 1 y-massConstant P μ*(P.relativeDensity y)⁻¹=mongeDensity P f 0 y := by
  have e := eqn y
  unfold mongeLinear scalarSeed at e
  linarith only [e]

theorem first_positive_with_residual :
    ∃ r K : ℝ, 0<r ∧ 0<K ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] {f : Resolved → ℝ},
        ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f → (∀ y, mongeLinear P f y=scalarSeed P μ y) →
        PositivePotential P f ∧ ∀ y, |P.relativeDensity y*mongeDensity P f 1 y-massConstant P μ|≤K*R^32 := by
  obtain ⟨r,K,hr,hK,quad⟩ := first_quadratic_rate (α:=1/2) (by norm_num) (by norm_num)
  let M := cutoffDerivativeBound
  have hM : 0≤M := cutoffDerivativeBound_spec.1
  have ct : Continuous (fun R : ℝ => 2*M*R^28+K*R^32) := by fun_prop
  have sm : ∀ᶠ R in 𝓝 (0:ℝ), 2*M*R^28+K*R^32<1 :=
    ct.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨r',hr',inc⟩ := Metric.mem_nhds_iff.mp sm
  refine ⟨min r r',2*K,lt_min hr hr',by positivity,?_⟩
  intro R hR P ha hS _ μ _ _ _ f hf eqn
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hR.2
  have pos := hR.1
  have small := inc (show R∈ball (0:ℝ) r' by simpa [Real.dist_eq,abs_of_pos pos] using hr₂)
  change 2*M*R^28+K*R^32<1 at small
  have se : seedError P=M/2*R^28 := seedError_eighth pos ha hS
  have half : seedError P≤1/2 := by
    rw [se]
    linarith only [small,show 0≤K*R^32 by positivity]
  have bd := quad R ⟨pos,hr₁⟩ P ha hS μ hf eqn
  refine ⟨positive_of_small_coefficients P hf (fun y => ?_),fun y => ?_⟩
  · rw [eqn]
    have amp := scalarSeed_amplitude P μ half y
    rw [se] at amp
    linarith only [amp,bd y,small]
  · have dpos := P.relativeDensity_positive y
    have du : P.relativeDensity y≤2 := by linarith [(abs_le.mp (background_density_error P y)).2]
    have e := congrArg (fun x : ℝ => P.relativeDensity y*x) (first_residual_eq_quadratic μ eqn y)
    have target : P.relativeDensity y*mongeDensity P f 1 y-massConstant P μ=P.relativeDensity y*mongeDensity P f 0 y := by
      rw [mul_sub,show P.relativeDensity y*(massConstant P μ*(P.relativeDensity y)⁻¹)=massConstant P μ by field_simp [dpos.ne']] at e
      exact e
    rw [target,abs_mul,abs_of_pos dpos,mul_assoc]
    exact mul_le_mul du (bd y) (abs_nonneg _) (by norm_num)

end Ricci5.Kummer.Variational
