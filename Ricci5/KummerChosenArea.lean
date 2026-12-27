import Ricci5.KummerLocalMetricChoice
import Ricci5.KummerPeriodVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The area of a marked exceptional curve is computed from the real Gram
determinant in the affine parametrization. On each Hermitian background
the two coordinate tangents are orthogonal and have equal lengths. -/
noncomputable section
open Filter Topology MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm DifferentialGeometry DifferentialGeometry.Geometry

def markedTangent (b : Tip) (side : Bool) (z v : ℂ) :
    TangentSpace realModel (exceptionalLine b side z) :=
  (complexTangent (exceptionalLine b side z)).symm
    (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) z v)

def markedAreaDensity (g : SmoothRiemannianMetric realModel Resolved)
    (b : Tip) (side : Bool) (z : ℂ) : ℝ :=
  let G := g.inner (exceptionalLine b side z)
  let v := markedTangent b side z 1
  let w := markedTangent b side z Complex.I
  Real.sqrt (G v v * G w w - G v w ^ 2)

def markedArea (g : SmoothRiemannianMetric realModel Resolved) (b : Tip) (side : Bool) : ℝ :=
  ∫ z : ℂ, markedAreaDensity g b side z

theorem markedAreaDensity_of_pairing (g : SmoothRiemannianMetric realModel Resolved)
    (P : BackgroundScale) (b : Tip) (side : Bool) (z : ℂ)
    (e : ∀ v w, g.inner (exceptionalLine b side z) v w =
      pairing P (exceptionalLine b side z) v w) :
    markedAreaDensity g b side z = P.energy (exceptionalLine b side z)
      (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) z (1:ℂ)) := by
  let D : ℂ →L[ℂ] SurfaceTangent (exceptionalLine b side z) :=
    mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) z
  have hI : D Complex.I = Complex.I • D (1:ℂ) := by
    rw [← map_smul]
    exact congrArg D (mul_one Complex.I).symm
  have cross : g.inner (exceptionalLine b side z) (markedTangent b side z 1)
      (markedTangent b side z Complex.I) = 0 := by
    rw [e]
    simp only [pairing, markedTangent, ContinuousLinearEquiv.apply_symm_apply]
    change (P.metric _ (D (1:ℂ)) (D Complex.I)).re = 0
    rw [hI, (P.metric_hermitian _ _ _ 0 Complex.I).2.1, P.metric_diagonal]
    simp
  have diag (v : ℂ) : g.inner (exceptionalLine b side z) (markedTangent b side z v)
      (markedTangent b side z v) = P.a^2 / (CapMetric.weight z)^2 * Complex.normSq v := by
    simp only [e, pairing, markedTangent, ContinuousLinearEquiv.apply_symm_apply,
      P.metric_diagonal, Complex.ofReal_re, exceptionalLine_length]
  simp only [markedAreaDensity, cross, diag, exceptionalLine_length, map_one, Complex.normSq_I,
    mul_one, zero_pow (by decide : 2 ≠ 0), sub_zero, ← sq]
  exact Real.sqrt_sq (by positivity)

theorem markedArea_eq (P : BackgroundScale) (u : ℝ) (Q : Resolved → BackgroundScale)
    (h : ∀ y : Resolved, ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace realModel z,
      pairing (Q z) z v w = pairing (Q y) z v w) (b : Tip) (side : Bool)
    (e : ∀ z, Q (exceptionalLine b side z) = periodBackground P u) :
    markedArea (smoothChosenMetric Q h) b side = capAreaPeriod P b side (areaCoordinate u) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun z => markedAreaDensity_of_pairing _ (periodBackground P u) b side z ?_
  intro v w
  rw [smoothChosenMetric_pair, e]

theorem markedArea_base (P : BackgroundScale) (b : Tip) (side : Bool) :
    markedArea (smoothMetric P) b side = capAreaPeriod P b side 1 := by
  unfold capAreaPeriod capAreaDensity
  rw [capScaleChange_one]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    markedAreaDensity_of_pairing _ P b side z (smoothMetric_pair P _))

end Ricci5.Kummer.RealGeometry
