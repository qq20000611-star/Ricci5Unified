import Ricci5.KummerA6IntegralForm

/-! # Spatial test and value fields over a compact measured base -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Spatial
open Young Divergence
open scoped RealInnerProductSpace
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure X}

variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
  {a b η : ℝ} {u v : ℝ → J}

structure Data (X J E F : Type*) [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  val : J →L[ℝ] C(X,E)
  inj : Function.Injective val
  grad : J →L[ℝ] C(X,F)
  A : ℝ → C(X,F →L[ℝ] F)
  B : ℝ → C(X,F →L[ℝ] E)
  D : ℝ → C(X,E →L[ℝ] E)
  source : ℝ → C(X,E)

variable (d : Data X J E F)

structure ContinuousCoefficients (a b : ℝ) : Prop where
  A : ContinuousOn d.A (Icc a b)
  B : ContinuousOn d.B (Icc a b)
  D : ContinuousOn d.D (Icc a b)
  source : ContinuousOn d.source (Icc a b)

def Positive (a b η : ℝ) : Prop :=
  ∀ t ∈ Ioo a b, ∀ x z, η * ‖z‖^2 ≤ ⟪d.A t x z,z⟫

variable (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

def Data.system : System J (Lp E 2 μ) (Lp F 2 μ) where
  inc := (ContinuousMap.toLp 2 μ ℝ).comp d.val
  inj := (ContinuousMap.toLp_injective μ).comp d.inj
  grad := (ContinuousMap.toLp 2 μ ℝ).comp d.grad
  principal := fun t => action μ (d.A t)
  drift := fun t => action μ (d.B t)
  potential := fun t => action μ (d.D t)
  source := fun t => dual ((ContinuousMap.toLp 2 μ ℝ).comp d.val)
    (ContinuousMap.toLp 2 μ ℝ (d.source t))

variable {d}

theorem ContinuousCoefficients.regular (h : ContinuousCoefficients d a b) :
    Regular (d.system μ) a b := by
  constructor
  · exact (action μ).continuous.comp_continuousOn h.A
  · exact (action μ).continuous.comp_continuousOn h.B
  · exact (action μ).continuous.comp_continuousOn h.D
  · exact (dual ((ContinuousMap.toLp 2 μ ℝ).comp d.val)).continuous.comp_continuousOn
      ((ContinuousMap.toLp 2 μ ℝ).continuous.comp_continuousOn h.source)

theorem Positive.elliptic (h : Positive d a b η) (p : 0 < η) :
    Elliptic (d.system μ) a b η :=
  ⟨p,fun t i w => coercive (h t i) (ContinuousMap.toLp 2 μ ℝ (d.grad w))⟩

end Spatial

end Ricci5.A6
