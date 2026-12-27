import Ricci5.KummerOrbitB1Kernel
import Ricci5.KummerOrbitB1Uniform

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instOrbitB1PhysicalMetricTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! Physical volume, periods, and orthonormal tangent bases. -/
open scoped ENNReal
namespace Length

variable {P : BackgroundScale} {R l : ℝ}

def physicalMetric (l : ℝ) (t : ModeSlice P R) (y : Resolved) :=
  l^2 • t.M.limitMetric t.A t.seq y

theorem physicalMetric_eval (l : ℝ) (t : ModeSlice P R) (y : Resolved) (v w : RTangent y) :
    physicalMetric l t y v w = l^2 * t.M.limitMetric t.A t.seq y v w := rfl

def fundamental (l : ℝ) (t : ModeSlice P R) (j : Fin 3) (y : Resolved) (v w : RTangent y) :=
  physicalMetric l t y (t.M.limitOperator t.A t.seq j y v) w

def density (l : ℝ) (t : ModeSlice P R) (j : Fin 3) (b : Tip) (side : Bool) (z : ℂ) :=
  let L := mfderiv 𝓘(ℝ,ℂ) realModel (exceptionalLine b side) z
  fundamental l t j (exceptionalLine b side z) (L (1:ℂ)) (L Complex.I)

theorem period_rescale {t : ModeSlice P R} {ξ : Labels} (h : B1Slice t ξ)
    (l : ℝ) (b : Tip) (side : Bool) (j : Fin 3) :
    Integrable (density l t j b side) ∧
    (∫ z : ℂ, density l t j b side z) = (l^2 • ξ) b j := by
  obtain ⟨hi,e⟩ := h.periods b side j
  refine ⟨hi.const_mul (l^2),?_⟩
  change (∫ z : ℂ, l^2 * t.M.fundamentalDensity t.A t.seq j b side z) = l^2 * ξ b j
  rw [integral_const_mul,e]

def measure (l : ℝ) : Measure Resolved := ENNReal.ofReal (l^4) • kummerVolume

def volumeDensity (l : ℝ) (t : ModeSlice P R) {y : Resolved} (F : SurfaceFrame y) :=
  Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin 4 =>
    physicalMetric l t y ((realFrame F).symm (tangentBasis i)) ((realFrame F).symm (tangentBasis j)))))

theorem volume_density (l : ℝ) (t : ModeSlice P R) {y : Resolved} (F : SurfaceFrame y) :
    volumeDensity l t F = l^4 * t.M.surfaceDensity t.A t.seq F := by
  let e := fun i => (realFrame F).symm (tangentBasis i)
  let G := Matrix.of (fun i j => t.M.limitMetric t.A t.seq y (e i) (e j))
  change Real.sqrt (l^2 • G).det = l^4 * Real.sqrt G.det
  rw [Matrix.det_smul,Fintype.card_fin,show (l^2)^4 = (l^4)^2 by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ l^4)]

theorem metric_volume (l : ℝ) (t : ModeSlice P R) {y : Resolved} (F : SurfaceFrame y)
    (hf : y ∈ F.index.active t.M.atlas.S) :
    (measure l).restrict F.chart.source = ENNReal.ofReal (volumeDensity l t F) •
      (windowHaar.restrict F.chart.target).map F.chart.symm := by
  rw [measure,Measure.restrict_smul,t.sol.metricVolume F hf,volume_density,
    ENNReal.ofReal_mul (by positivity : 0 ≤ l^4),mul_smul]

def isFrame (l : ℝ) (t : ModeSlice P R) (E : TangentBases) :=
  ∀ y i j, physicalMetric l t y (E y i) (E y j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j

def scaleBasis {l : ℝ} (hl : 0 < l) (E : TangentBases) : TangentBases :=
  fun y => (E y).unitsSMul fun _ => Units.mk0 l hl.ne'

theorem scaleBasis_apply (hl : 0 < l) (E : TangentBases) (y : Resolved) (i : Fin 4) :
    scaleBasis hl E y i = l • E y i := by
  rw [scaleBasis,Module.Basis.unitsSMul_apply]
  rfl

theorem frame_iff (hl : 0 < l) (t : ModeSlice P R) (E : TangentBases) :
    isFrame l t E ↔ t.orthonormal (scaleBasis hl E) := by
  unfold isFrame ModeSlice.orthonormal MetricBasis
  simp only [scaleBasis_apply,physicalMetric_eval,map_smul,LinearMap.smul_apply,smul_eq_mul,
    sq,mul_assoc]

theorem exists_frame (hl : 0 < l) (t : ModeSlice P R) : ∃ E, isFrame l t E := by
  obtain ⟨E,hE⟩ := t.exists_orthonormal
  refine ⟨scaleBasis (inv_pos.mpr hl) E,(frame_iff hl t _).mpr ?_⟩
  intro y i j
  rw [scaleBasis_apply,scaleBasis_apply,scaleBasis_apply,scaleBasis_apply,
    smul_inv_smul₀ hl.ne',smul_inv_smul₀ hl.ne']
  exact hE y i j

end Length

end Ricci5.Kummer.Forms.IndependentMarking
