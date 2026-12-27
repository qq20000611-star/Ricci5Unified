import Ricci5.KummerDensityLaplacian
import Ricci5.KummerGeometricPoisson

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth solvability for every mean-zero canonical density. The auxiliary
Riemannian mean disappears by the global divergence identity. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open RealCoordinates
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure

section
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem poisson_mod_constants (g : SmoothRiemannianMetric realModel Resolved)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) :
    ∃ (u : C^∞⟮realModel, Resolved; ℝ⟯) (c : ℝ), ∀ y, ΔG g u y = f y - c := by
  let μ := riemannianVolumeMeasure (I:=realModel) (M:=Resolved) g
  have hpos : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hfin : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hn : μ.real univ ≠ 0 := (ENNReal.toReal_pos
    (isOpen_univ.measure_ne_zero μ univ_nonempty) (measure_ne_top μ univ)).ne'
  let c : ℝ := (∫ x, f x ∂μ) / μ.real univ
  let q : C^∞⟮realModel, Resolved; ℝ⟯ := ⟨fun y => f y - c,hf.sub contMDiff_const⟩
  have hq : (∫ y, q y ∂μ) = 0 := by
    change (∫ y, f y - c ∂μ) = 0
    rw [integral_sub (hf.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const c),integral_const,smul_eq_mul,
      show μ.real univ * c = ∫ y, f y ∂μ from mul_div_cancel₀ _ hn,sub_self]
  letI : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩
  obtain ⟨u,⟨_,hu⟩,_⟩ := DifferentialGeometry.Analysis.Laplacian.existsUnique_meanZero_smooth_poisson
    (I:=realModel) g q hq
  exact ⟨u,c,hu⟩
end

theorem solve_density_flux (P : BackgroundScale) (g : SmoothRiemannianMetric realModel Resolved)
    {d : Resolved → ℝ} (hd : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ d)
    (hz : (∫ y, d y ∂flatMeasure) = 0) :
    ∃ u : C^∞⟮realModel, Resolved; ℝ⟯,
      IsFlatDivergence (densityFlux P g (scalarDifferential P u)) d := by
  let ρ := metricDensity P g
  have pos (y) : 0 < ρ y := metricDensity_pos P g y
  have hs : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ ρ := metricDensity_smooth P g
  obtain ⟨u,c,hu⟩ := poisson_mod_constants g (hd.div₀ hs fun y => (pos y).ne')
  let V := densityFlux P g (scalarDifferential P u)
  have hv : SmoothFlux V := densityFlux_smooth P g (scalarDifferential_smooth P u.contMDiff)
  have eq : flatDivergence P V = fun y => d y - c * ρ y := by
    funext y
    rw [show V = densityFlux P g (scalarDifferential P u) from rfl,
      densityLaplacian P g u.contMDiff,show (⟨u,u.contMDiff⟩ : C^∞⟮realModel, Resolved; ℝ⟯) = u from rfl,hu]
    change (d y / ρ y - c) * ρ y = _
    rw [sub_mul,div_mul_cancel₀ _ (pos y).ne']
  have z := integral_flat_divergence P hv (flatDivergence_spec P hv)
  have hi : Integrable ρ flatMeasure := hs.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hp : (∫ y, ρ y ∂flatMeasure) ≠ 0 := by
    intro bad
    have ae := (integral_eq_zero_iff_of_nonneg (fun y => (pos y).le) hi).mp bad
    have e := Measure.eq_of_ae_eq ae hs.continuous continuous_const
    obtain ⟨y⟩ := (inferInstance : Nonempty Resolved)
    exact (pos y).ne' (congrFun e y)
  rw [eq,integral_sub (hd.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hi.const_mul c),hz,integral_const_mul,
    zero_sub,neg_eq_zero,mul_eq_zero] at z
  have hc := z.resolve_right hp
  simp only [hc,zero_mul,sub_zero] at eq
  refine ⟨u,?_⟩
  have e : d = flatDivergence P V := eq.symm
  rw [e]
  intro y F
  exact flatDivergence_spec P hv F

theorem solve_dual_flux (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : SmoothRiemannianMetric realModel Resolved)
    {d : Resolved → ℝ} (hd : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ d)
    (hz : (∫ y, d y ∂flatMeasure) = 0) :
    ∃ u : C^∞⟮realModel, Resolved; ℝ⟯,
      IsFlatDivergence (M.dualFlux g (scalarDifferential M.atlas u)) d := by
  obtain ⟨G,e⟩ := M.conformal_flux_exists h g
  obtain ⟨u,hu⟩ := solve_density_flux M.atlas G hd hz
  rw [e] at hu
  exact ⟨u,hu⟩

end Ricci5.Kummer.Forms.IndependentMarking
