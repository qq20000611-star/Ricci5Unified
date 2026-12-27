import Ricci5.KummerOrbitModeSpan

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
local instance instModeDifferenceTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} (s t : ModeSlice P R)

def ModeSlice.source (b : Tip) (y : Resolved) : Period :=
  (fun j => s.M.comparisonProjection b s.A s.seq j y) - s.M.seedMoment s.A s.seq b

theorem ModeSlice.equation (b : Tip) :
    s.rows (s.error b) =ᵐ[flatMeasure] s.source b := by
  filter_upwards [(s.data.weak b).equation] with y hy
  funext j
  simp only [rows,error,comparisonError,Pi.sub_apply,framePair_sub,
    s.sol.comparison_transfer,hy,source]

def ModeSlice.triple (j : Fin 3) (y : Resolved) : Two :=
  s.M.limitTriple s.A s.seq (s.M.atlas.frame y) j

def ModeSlice.tripleCost (a : ℝ) (y : Resolved) : ℝ :=
  ∑ j, t.energy (a • (s.triple j - t.triple j)) y

def ModeSlice.mixedRows (a : ℝ) (V : Resolved → Two) (y : Resolved) : Period :=
  fun j => framePair (t.M.atlas.frame y) (V y) ((a • (s.triple j - t.triple j)) y)

theorem ModeSlice.mixed_bound (a : ℝ) (V : Resolved → Two) (y : Resolved) :
    rowSquare (s.mixedRows t a V y) ≤ t.energy V y * s.tripleCost t a y := by
  rw [rowSquare,dotProduct,tripleCost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [←sq]
  exact formEnergy_cauchy t.realises (t.M.atlas.frame_active y) _ _

theorem ModeSlice.difference_rows (a : ℝ) (U V : Resolved → Two) (y : Resolved) :
    s.rows (a • (U-V)) y =
      a • (s.rows U y - t.rows V y) - s.mixedRows t a V y := by
  funext j
  have eq : s.M.atlas.frame y = t.M.atlas.frame y := by rw [s.same_atlas t]
  change framePair (s.M.atlas.frame y) (a • (U y - V y)) (s.triple j y) =
    a * (framePair (s.M.atlas.frame y) (U y) (s.triple j y) -
         framePair (t.M.atlas.frame y) (V y) (t.triple j y)) -
    framePair (t.M.atlas.frame y) (V y) (a • (s.triple j y - t.triple j y))
  rw [eq,framePair_smul,framePair_sub,framePair_swap _ (V y) (a • _),
    framePair_smul,framePair_sub,framePair_swap _ (s.triple j y),framePair_swap _ (t.triple j y)]
  ring

theorem rowSquare_sub (v w : Period) :
    rowSquare (v-w) ≤ 2 * rowSquare v + 2 * rowSquare w := by
  rw [sub_eq_add_neg]
  have h := rowSquare_add v (-w)
  rw [show rowSquare (-w) = rowSquare w by
    rw [rowSquare,neg_dotProduct,dotProduct_neg,neg_neg];rfl] at h
  exact h

theorem ModeSlice.difference_estimate {U V : Resolved → Two}
    (hu : U ∈ modeErrorSpan P R) (hv : V ∈ modeErrorSpan P R)
    (a : ℝ) {L : ℝ} {f : Resolved → ℝ}
    (iv : Integrable (t.energy V) flatMeasure) (i : Integrable f flatMeasure)
    (cost : ∀ᵐ y ∂flatMeasure, s.tripleCost t a y ≤ L)
    (src : ∀ᵐ y ∂flatMeasure, rowSquare (a • (s.rows U y - t.rows V y)) ≤ f y) :
    Integrable (s.energy (a • (U-V))) flatMeasure ∧
      7 * (∫ y, s.energy (a • (U-V)) y ∂flatMeasure) ≤
        128 * ((∫ y, f y ∂flatMeasure) + L * ∫ y, t.energy V y ∂flatMeasure) := by
  have sub := (modeErrorSpan P R).smul_mem a ((modeErrorSpan P R).sub_mem hu hv)
  have k := (i.add (iv.const_mul L)).const_mul 2
  have e : ∀ᵐ y ∂flatMeasure, rowSquare (s.rows (a • (U-V)) y) ≤
      2 * (f y + L * t.energy V y) := by
    filter_upwards [src,cost] with y hy cy
    rw [s.difference_rows t, mul_add]
    apply (rowSquare_sub _ _).trans
    apply add_le_add (mul_le_mul_of_nonneg_left hy (by norm_num))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [mul_comm L]
    exact (s.mixed_bound t a V y).trans (mul_le_mul_of_nonneg_left cy (t.energy_nonneg V y))
  obtain ⟨j,l⟩ := s.span_estimate sub k e
  refine ⟨j,l.trans_eq ?_⟩
  rw [integral_const_mul,integral_add' i (iv.const_mul L),integral_const_mul]
  ring

theorem ModeSlice.error_difference (a : ℝ) (b : Tip) {L : ℝ} {f : Resolved → ℝ}
    (iv : Integrable (t.energy (t.error b)) flatMeasure) (i : Integrable f flatMeasure)
    (cost : ∀ᵐ y ∂flatMeasure, s.tripleCost t a y ≤ L)
    (src : ∀ᵐ y ∂flatMeasure, rowSquare (a • (s.source b y - t.source b y)) ≤ f y) :
    Integrable (s.energy (a • (s.error b - t.error b))) flatMeasure ∧
      7 * (∫ y, s.energy (a • (s.error b - t.error b)) y ∂flatMeasure) ≤
        128 * ((∫ y, f y ∂flatMeasure) + L * ∫ y, t.energy (t.error b) y ∂flatMeasure) := by
  apply s.difference_estimate t (s.error_mem b) (t.error_mem b) a iv i cost
  filter_upwards [src,s.equation b,t.equation b] with y h l r
  rwa [l,r]

end Ricci5.Kummer.Forms.IndependentMarking
