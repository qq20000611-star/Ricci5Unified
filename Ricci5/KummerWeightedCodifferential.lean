import Ricci5.KummerDivergenceGluing
import Ricci5.KummerAugmentedUniqueness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Scalar component of the augmented operator, in the marked volume. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open DifferentialGeometry

theorem markedVolume_pos (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) : 0 < M.volumeFactor y := by
  obtain ⟨l,b,_⟩ := M.volume_point h y
  exact l.trans_le b

def weightedCodifferential (M : IndependentMarking) (g : SmoothRiemannianMetric realModel Resolved)
    (a : RealCovector) (y : Resolved) :=
  -flatDivergence M.atlas (M.dualFlux g a) y / M.volumeFactor y

theorem weightedCodifferential_smooth (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) :
    ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (M.weightedCodifferential g a) := by
  have hd := flatDivergence_smooth M.atlas (M.dualFlux_smooth h g ha)
  intro y
  have inv : ContDiffAt ℝ ∞ (fun t : ℝ => t⁻¹) (M.volumeFactor y) :=
    contDiffAt_inv ℝ (M.markedVolume_pos h y).ne'
  unfold weightedCodifferential
  simp only [div_eq_mul_inv]
  exact (hd.neg y).mul (inv.contMDiffAt.comp y (M.volumeFactor_smooth h y))

theorem scalarEquation_iff (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) (f : Resolved → ℝ) (c : ℝ) :
    M.ScalarEquation (M.dualFlux g a) f c ↔
      ∀ y, M.weightedCodifferential g a y + c = f y := by
  have hd : IsFlatDivergence (M.dualFlux g a) (flatDivergence M.atlas (M.dualFlux g a)) := flatDivergence_spec M.atlas (M.dualFlux_smooth h g ha)
  constructor
  · intro eq y
    rw [weightedCodifferential,hd (M.atlas.frame y),←eq (M.atlas.frame y),
      ←neg_mul, mul_div_cancel_right₀ _ (M.markedVolume_pos h y).ne']
    ring
  · intro eq y F
    have e := eq y
    rw [weightedCodifferential,hd F] at e
    have hz := (div_eq_iff (M.markedVolume_pos h y).ne').mp (eq_sub_of_add_eq e)
    linear_combination hz

theorem weightedCodifferential_mean (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) :
    (∫ y, M.weightedCodifferential g a y * M.volumeFactor y ∂flatMeasure) = 0 := by
  have hv : SmoothFlux (M.dualFlux g a) := M.dualFlux_smooth h g ha
  simp only [weightedCodifferential,div_mul_cancel₀ _ (M.markedVolume_pos h _).ne']
  rw [integral_neg,integral_flat_divergence M.atlas hv (flatDivergence_spec M.atlas hv),neg_zero]

end Ricci5.Kummer.Forms.IndependentMarking
