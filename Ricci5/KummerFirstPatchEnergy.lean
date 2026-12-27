import Ricci5.KummerCutEnergyFlux

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Control of the first linear correction outside the cutoff radius and on inner tests. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


theorem first_positive_sharp (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    {g : GaugeMetric} {β : SmoothPotentialTriple} (step : M.SolvesBalanceStep g A originTriple β)
    {a K : ℝ} (ha : 0 < a) (ax : M.AxisBudget A a K) (y : Resolved) :
    (physicalWeight a y)^2 * M.positiveTotal β y ≤ 9/128*(K*errorSize a)^2 := by
  have bd (i j) := pow_le_pow_left₀ (mul_nonneg (physicalWeight_pos ha y).le (abs_nonneg _))
    (ax y i j) 2
  simp only [mul_pow,sq_abs] at bd
  have row (i) : (physicalWeight a y)^2 * M.positiveEnergy (β.val i) y ≤
      3/128*(K*errorSize a)^2 := by
    have z := (M.energy_window h (β.val i) y (det y) le_rfl).2.trans
      (mul_le_mul_of_nonneg_left (step.first_row hn i y) (by norm_num))
    have e := mul_le_mul_of_nonneg_left z (sq_nonneg (physicalWeight a y))
    rw [Fin.sum_univ_three] at e
    linarith only [e,bd i 0,bd i 1,bd i 2]
  rw [positiveTotal,Fin.sum_univ_three]
  linarith only [row 0,row 1,row 2]

theorem outer_scale_energy (M : IndependentMarking) {R L : ℝ} (hr : 0 < R) (hl : 0 ≤ L)
    {β : SmoothPotentialTriple} (base : M.energyGap β originTriple ≤ L*R^60)
    (y : Resolved) (hy : R ≤ radiusAt (R^8) y) :
    (physicalWeight (R^8) y)^2 * M.energyGap β originTriple ≤
      L * (radiusAt (R^8) y)^4 * (errorSize (R^8))^2 := by
  have id : R^60 = R^(3/2:ℝ) * (errorSize (R^8))^2 := by
    rw [errorSize,←Real.rpow_natCast_mul hr.le,←Real.rpow_mul_natCast hr.le,←Real.rpow_add hr]
    norm_num
  have rp := hr.trans_le hy
  have fac : (physicalWeight (R^8) y)^2 * (radiusAt (R^8) y)^(3/2:ℝ) =
      (radiusAt (R^8) y)^4 := by
    rw [physicalWeight,←Real.rpow_mul_natCast rp.le,←Real.rpow_add rp]
    norm_num
  rw [id,←mul_assoc] at base
  have e := base.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr.le hy (by norm_num : (0:ℝ) ≤ 3/2)) hl) (sq_nonneg _))
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg (physicalWeight (R^8) y))).trans
  rw [←fac]
  exact le_of_eq (by ring)

theorem negative_integrable (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (β : SmoothPotentialTriple) :
    Integrable (M.negativeTotal β) flatMeasure :=
  integrable_finsetSum _ fun i _ => (M.paired_energy_identity h (β.property i)).2.1

theorem test_negative_le (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (β : SmoothPotentialTriple)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    (bounds : ∀ z, f z ∈ Icc (0:ℝ) 1) :
    Integrable (fun z => f z * M.negativeTotal β z) flatMeasure ∧
    (∫ z, f z * M.negativeTotal β z ∂flatMeasure) ≤ M.energyGap β originTriple := by
  have ig : Integrable (fun z => f z * M.negativeTotal β z) flatMeasure :=
    (M.negative_integrable h β).bdd_mul hf.continuous.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (bounds z).1).le.trans (bounds z).2)
  refine ⟨ig,integral_mono ig (M.energyGap_integrable h β originTriple) ?_⟩
  intro z
  rw [show originTriple.val = 0 from rfl,sub_zero]
  unfold negativeTotal tripleEnergy
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_of_le_one_left (M.energy_signs h _ _).2 (bounds z).2).trans
      (le_add_of_nonneg_left (M.energy_signs h _ _).1)

end Ricci5.Kummer.Forms.IndependentMarking
