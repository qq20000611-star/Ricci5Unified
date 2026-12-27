import Ricci5.KummerOrbitModeParameters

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
local instance instModeSecantTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} (s t : ModeSlice P R)

def ModeSlice.projection (b : Tip) (y : Resolved) : Period :=
  fun j => s.M.comparisonProjection b s.A s.seq j y

def ModeSlice.projectionCost (a : ℝ) (b : Tip) (y : Resolved) :=
  rowSquare (a • (s.projection b y - t.projection b y))

theorem ModeSlice.projection_Ltwo (b : Tip) (j : Fin 3) :
    MemLp (fun y => s.projection b y j) 2 flatMeasure := by
  apply (memLp_two_iff_integrable_sq (s.sol.comparison_measurable (s.shell b) j)).mpr
  exact (s.sol.comparison_integral_bound s.pos s.realises s.det s.normed (s.shell b)
    (s.realises b).2.2.1 j).1

theorem ModeSlice.projection_integrable (a : ℝ) (b : Tip) :
    Integrable (s.projectionCost t a b) flatMeasure := by
  have h (j : Fin 3) := ((s.projection_Ltwo b j).sub (t.projection_Ltwo b j)).const_mul a
  have eq : s.projectionCost t a b =
      fun y => ∑ j, (a * (s.projection b y j - t.projection b y j))^2 := by
    funext y
    simp only [projectionCost,rowSquare,dotProduct,sq,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  rw [eq]
  exact integrable_finsetSum _ fun j _ =>
    (memLp_two_iff_integrable_sq (h j).aestronglyMeasurable).mp (h j)

variable {s t} {p u v : Labels} {L : ℝ}

theorem ModeSlice.AtPeriod.source_bound
    (hs : s.AtPeriod (relativePeriod (R^8) p u) L)
    (ht : t.AtPeriod (relativePeriod (R^8) p v) L) {a : ℝ}
    (ha : ‖a • (u-v)‖ ≤ 1) (b : Tip) (y : Resolved) :
    rowSquare (a • (s.source b y - t.source b y)) ≤
      2 * s.projectionCost t a b y + 3/2 * (R^8)^4 := by
  change rowSquare (a • ((s.projection b y - s.M.seedMoment s.A s.seq b) -
    (t.projection b y - t.M.seedMoment t.A t.seq b))) ≤ _
  rw [sub_sub_sub_comm,smul_sub]
  apply (rowSquare_sub _ _).trans
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hs.moment_bound ht ha b)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- The only varying inputs on the right are the exact triple and the
projection of the explicit cutoff form. Both occur at the same secant scale. -/
theorem ModeSlice.AtPeriod.secant_estimate
    (hs : s.AtPeriod (relativePeriod (R^8) p u) L)
    (ht : t.AtPeriod (relativePeriod (R^8) p v) L) {a B : ℝ}
    (ha : ‖a • (u-v)‖ ≤ 1) (b : Tip) (bp : 0 ≤ B)
    (cost : ∀ᵐ y ∂flatMeasure, s.tripleCost t a y ≤ B) :
    Integrable (s.energy (a • (s.error b - t.error b))) flatMeasure ∧
      7 * (∫ y, s.energy (a • (s.error b - t.error b)) y ∂flatMeasure) ≤
        128 * (2 * (∫ y, s.projectionCost t a b y ∂flatMeasure) +
          (3/2 + B * L) * (R^8)^4) := by
  obtain ⟨iv,ev⟩ := ht.2.2.2.2.2.2 b
  have i := (s.projection_integrable t a b).const_mul 2
  have k := integrable_const (μ:=flatMeasure) (3/2 * (R^8)^4)
  obtain ⟨j,h⟩ := s.error_difference t a b iv (i.add k) cost
    (Eventually.of_forall (hs.source_bound ht ha b))
  refine ⟨j,h.trans ?_⟩
  rw [integral_add' i k,integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left ev bp]


/-- On prescribed period coordinates a bound on the two explicit differences
gives the scale-sharp squared L² bound for the normalized error difference. -/
theorem ModeSlice.AtPeriod.unit_secant
    (hs : s.AtPeriod (relativePeriod (R^8) p u) L)
    (ht : t.AtPeriod (relativePeriod (R^8) p v) L) (b : Tip) {B D : ℝ} (bp : 0 ≤ B)
    (cost : ∀ᵐ y ∂flatMeasure, s.tripleCost t ‖u-v‖⁻¹ y ≤ B)
    (proj : (∫ y, s.projectionCost t ‖u-v‖⁻¹ b y ∂flatMeasure) ≤ D * (R^8)^4) :
    Integrable (s.energy (‖u-v‖⁻¹ • (s.error b - t.error b))) flatMeasure ∧
    (∫ y, s.energy (‖u-v‖⁻¹ • (s.error b - t.error b)) y ∂flatMeasure) ≤
      (128/7 * (2*D + 3/2 + B*L)) * (R^8)^4 := by
  have ha : ‖‖u-v‖⁻¹ • (u-v)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    by_cases h : ‖u-v‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  obtain ⟨i,h⟩ := hs.secant_estimate ht ha b bp cost
  exact ⟨i,by linarith only [h,proj]⟩

end Ricci5.Kummer.Forms.IndependentMarking
