import Ricci5.KummerPolarLink

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The sharp absorption uses only the integrated estimate on almost every regular slice. -/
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


open Ricci5.EguchiHanson

def angularBound (M : IndependentMarking) (β : SmoothPotentialTriple) : Prop :=
  ∀ᵐ i ∂M.radialSum, integralLink (M.tipLength i) i.2 (M.tipPull β i)

theorem polar_flux_bound {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {k A R : ℝ} (reg : M.ShiftRegion k A R) (ha : 0 < A)
    {β : SmoothPotentialTriple} (loc : M.LocalTangential β) (ang : M.angularBound β) :
    |M.shiftedFlux k A R β| ≤ 3/4 * M.weightedTotal A β := by
  obtain ⟨ic,area⟩ := cost_global h loc ha
  rw [shifted_change reg β]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left area (by norm_num : (0:ℝ) ≤ 3/4))
  rw [← integral_const_mul]
  apply integral_mono_ae (flux_radial_sum reg β).1.abs (ic.const_mul _)
  filter_upwards [ang,ae_restrict_mem M.radii_measurable,capFlux_ae reg β] with i hi hr eq
  have hp : 0 < M.tipLength i := (M.tip i.1.1).scale.ha
  have hd : 0 ≤ A^4-(M.tipLength i)^4 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hp.le (reg.2.1 i.1.1).1 4)
  rw [eq,trimIntegrand,neg_one_mul,abs_neg,capCost,←mul_assoc]
  exact integralLink_rate (hp.trans hr.1) hd _ hi

theorem polar_absorption {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {R k D B L : ℝ} (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D)
    (reg : M.ShiftRegion k (D*R^8) R)
    {β : SmoothPotentialTriple} (base : M.energyGap β originTriple ≤ L*R^60)
    (pos : (∫ y, criticalWeight (R^8) y * M.positiveTotal β y ∂flatMeasure) ≤
      B*(errorSize (R^8))^2)
    (loc : M.LocalTangential β) (ang : M.angularBound β) :
    M.criticalNegative (D*R^8) β ≤ (7*B+8*k^(-(3/8):ℝ)*L)*(errorSize (R^8))^2 ∧
    M.criticalNegative (R^8) β ≤ shiftBudget D k B L * (errorSize (R^8))^2 := by
  have ap := mul_pos (one_pos.trans_le hd) (pow_pos hr 8)
  have f := (le_abs_self _).trans (polar_flux_bound h reg ap loc ang)
  have total := weightedTotal_bound h hd hr pos
  have win := shifted_window h hr hk hd reg.1 base pos
  have bound : M.criticalNegative (D*R^8) β ≤
      (7*B+8*k^(-(3/8):ℝ)*L)*(errorSize (R^8))^2 := by
    linarith only [win, f, total]
  refine ⟨bound,(shifted_negative_compare h hr hd β).trans ?_⟩
  rw [shiftBudget, mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg (zero_le_one.trans hd) _)



end Ricci5.Kummer.Forms.IndependentMarking
