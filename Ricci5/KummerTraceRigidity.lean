import DifferentialGeometry.Analysis.Elliptic.HarmonicRigidity
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport

/-! Constant total volume and the integral of divergence remove
the constant mode on a closed connected Riemannian fibre. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal Bundle
namespace Ricci5.CompactFibre
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [I.Boundaryless] [T2Space X] [CompactSpace X] [SigmaCompactSpace X]

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable {G : ℝ → SmoothRiemannianMetric I X} {t : ℝ}

def volume (g : SmoothRiemannianMetric I X) :=
  (riemannianVolumeMeasure (I:=I) (M:=X) g).real Set.univ

omit [I.Boundaryless] in
theorem volume_rate (hg : MetricFamilyRegularAt (I:=I) G t) :
    HasDerivAt (fun s => volume (G s))
      (∫ x, (1/2 : ℝ)*traceTimeDerivMetric (I:=I) G t x
        ∂riemannianVolumeMeasure (I:=I) (M:=X) (G t)) t := by
  have hf : FunctionRegularAt (fun (_ : ℝ) (_ : X) => (1:ℝ)) t := by
    constructor
    · intro x s
      simpa only [deriv_const] using! (hasDerivAt_const s (1:ℝ))
    · exact continuous_const
    · simp only [deriv_const]
      exact continuous_const
  have a := first_variation_of_volume (I:=I) hg hf
  simpa only [volume,riemannianMeasureFamily_def,integral_const,smul_eq_mul,mul_one,
    deriv_const,zero_add] using! a

omit [I.Boundaryless] in
theorem fixed_volume_trace (hg : MetricFamilyRegularAt (I:=I) G t)
    (fix : ∀ᶠ s in 𝓝 t, volume (G s)=volume (G t)) :
    (∫ x, (1/2 : ℝ)*traceTimeDerivMetric (I:=I) G t x
        ∂riemannianVolumeMeasure (I:=I) (M:=X) (G t)) = 0 := by
  have e : (fun s => volume (G s)) =ᶠ[𝓝 t] (fun _ => volume (G t)) := fix
  exact (volume_rate hg).unique ((hasDerivAt_const t (volume (G t))).congr_of_eventuallyEq e)

theorem corrected_trace_zero [ConnectedSpace X]
    (hg : MetricFamilyRegularAt (I:=I) G t)
    (fix : ∀ᶠ s in 𝓝 t, volume (G s)=volume (G t))
    (V : Cₛ^∞⟮I; E, (TangentSpace I : X → Type _)⟯)
    (f : C^∞⟮I, X; ℝ⟯)
    (trace : ∀ x, f x=traceTimeDerivMetric (I:=I) G t x-2*divergenceG (I:=I) (G t) V x)
    (harm : ∀ x, ΔG (I:=I) (G t) f x=0) (x : X) : f x=0 := by
  let μ := riemannianVolumeMeasure (I:=I) (M:=X) (G t)
  haveI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (G t)
  haveI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (G t)
  have mu : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' (measure_ne_top μ Set.univ)
  obtain ⟨c,hc⟩ := exists_eq_const_of_laplacian_eq_zero (G t) f harm
  let a := fun x => (1/2 : ℝ)*traceTimeDerivMetric (I:=I) G t x
  have integr : Integrable a μ :=
    (continuous_const.mul (traceTimeDerivMetric_continuous hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace a)
  have e : (∫ y, a y-c/2 ∂μ)=0 := by
    refine Eq.trans ?_ (integral_divergence_eq_zero_of_compact (G t) V)
    apply integral_congr_ae
    filter_upwards with y
    unfold a
    linarith only [trace y,hc y]
  have zero : (∫ y, a y ∂μ)=0 := fixed_volume_trace hg fix
  rw [integral_sub integr (integrable_const _),zero,integral_const,smul_eq_mul,
    zero_sub,neg_eq_zero] at e
  rw [hc]
  linarith only [(mul_eq_zero.mp e).resolve_left mu.ne']

end Ricci5.CompactFibre
