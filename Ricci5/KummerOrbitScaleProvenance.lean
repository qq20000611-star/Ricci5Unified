import Ricci5.KummerOrbitGridOrbit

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
local instance instScaleProvenanceTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-- Uniform constants retained when passing from a natural solution to its period chart. -/
structure ScaleParameters where
  d : ℝ
  K : ℝ
  L : ℝ
  Z : ℝ
  dp : 0 < d
  lp : 0 ≤ L

def ScaleParameters.domain (e : ScaleParameters) (c : ℝ) :=
  ball (0:Labels) (min (e.d/8) (c/4))

def scaleNormalizer (R : ℝ) (p v : Labels) := normalizer (R^8) (p+v)

structure NaturalScaleData (e : ScaleParameters) (R : ℝ) (p : Labels) (P : BackgroundScale)
    (σ : Tip → Bool) (M : Labels → IndependentMarking) (T : CorrectionMap) : Prop where
  atlas : ∀ v, (M v).atlas = P
  data : VariationData M (scaleNormalizer R p) T P (closedBall 0 (e.d/4))
  smooth : JointSmoothFamily M (scaleNormalizer R p) T (e.d/4)
  law : ∀ l, l ≠ [] → ResponseLaw M (scaleNormalizer R p) T (e.d/4)
    (relativeField T l) (relativeSource M (scaleNormalizer R p) T l)
  model : ∀ v ∈ ball (0:Labels) (e.d/2), JointModel M (scaleNormalizer R p) v
  sol : ∀ v ∈ ball (0:Labels) e.d, ∃ H τ J B F W Y N,
    (M v).NaturalSolution P σ p v R e.K e.L H τ J B e.Z F W Y N (T v)

def MarkedScaleData (e : ScaleParameters) (c : ℝ) (Z : ℕ → ℝ)
    {P : BackgroundScale} {R : ℝ} (p : Labels) (s : Labels → ModeSlice P R)
    (S : Set Labels) : Prop :=
  ∃ σ M T, NaturalScaleData e R p P σ M T ∧
    ∀ u ∈ S, let v := preimageShift (R^8) p u
      v ∈ e.domain c ∧ ContDiffAt ℝ ∞ (preimageShift (R^8) p) u ∧
      (∀ n, ‖iteratedFDeriv ℝ n (preimageShift (R^8) p) u‖ ≤ Z n) ∧
      (s u).M = M v ∧ (s u).A = scaleNormalizer R p v ∧ (s u).seq = correctionOrbit T v

theorem MarkedScaleData.mono {e : ScaleParameters} {c : ℝ} {Z : ℕ → ℝ}
    {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R} {S U : Set Labels}
    (h : MarkedScaleData e c Z p s S) (sub : U ⊆ S) : MarkedScaleData e c Z p s U := by
  obtain ⟨σ,M,T,a,f⟩ := h
  exact ⟨σ,M,T,a,fun u hu => f u (sub hu)⟩

end Ricci5.Kummer.Forms.IndependentMarking
