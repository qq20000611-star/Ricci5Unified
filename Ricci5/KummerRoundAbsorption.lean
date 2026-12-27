import Ricci5.KummerRoundSlice

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The round helicity inequality alone suffices for the three-quarter absorption. -/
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


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}

theorem round_patch (h : M.Realizes p s) {k A R : ℝ} (reg : M.ShiftRegion k A R) (ha : 0 < A)
    {β : SmoothPotentialTriple} (ang : M.roundAngular β) (b : Tip) (j : Fin 3) :
    |∫ y in corePatch b (M.tip b).scale.S,
      M.cutEnergyFlux (shiftedCut k A R) (β.val j) y ∂flatMeasure| ≤
      3/4 * ∫ y in corePatch b (M.tip b).scale.S, M.weightedRow β A j y ∂flatMeasure := by
  let P := (M.tip b).scale
  obtain ⟨fi,fe⟩ := patch_integral P b (cut_integrable reg β j)
  obtain ⟨gi,ge⟩ := patch_integral P b (row_int h ha β j)
  rw [fe,ge,←integral_const_mul,←integral_const_mul,←integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (fi.const_mul _).abs ((gi.const_mul _).const_mul _)
  filter_upwards [ang b j,M.round_slice h β ha b j,ae_restrict_mem (radial_cell_meas P.a P.S)]
    with r hr hs hm
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ P.ha.le (reg.2.1 b).1 4)
  rw [←patch_slice M β k A R b j hm]
  change |Link.integral (M.eulerFluxDensity k A R P.a r b false (β.val j))| ≤ _
  rw [M.eulerFlux_integral P (reg.2.1 b).1 hm.1 hm.2 reg.1 b false (β.property j),
    neg_mul,abs_neg]
  exact (round_rate (P.ha.trans hm.1) hd _ hr).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num))

theorem round_flux_bound (h : M.Realizes p s) {k A R : ℝ} (reg : M.ShiftRegion k A R)
    (ha : 0 < A) {β : SmoothPotentialTriple} (ang : M.roundAngular β) :
    |M.shiftedFlux k A R β| ≤ 3/4 * M.weightedTotal A β := by
  rw [shifted_change reg β,(flux_radial_sum reg β).2]
  apply le_trans _ (mul_le_mul_of_nonneg_left (patch_energy_sum h β ha)
    (by norm_num : (0:ℝ) ≤ 3/4))
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    round_patch h reg ha ang b j)

theorem round_absorption (h : M.Realizes p s) {R k D B L : ℝ} (hr : 0 < R)
    (hk : 0 < k) (hd : 1 ≤ D) (reg : M.ShiftRegion k (D*R^8) R)
    {β : SmoothPotentialTriple} (base : M.energyGap β originTriple ≤ L*R^60)
    (pos : (∫ y, criticalWeight (R^8) y * M.positiveTotal β y ∂flatMeasure) ≤
      B*(errorSize (R^8))^2) (ang : M.roundAngular β) :
    M.criticalNegative (D*R^8) β ≤ (7*B+8*k^(-(3/8):ℝ)*L)*(errorSize (R^8))^2 ∧
    M.criticalNegative (R^8) β ≤ shiftBudget D k B L * (errorSize (R^8))^2 := by
  have ap := mul_pos (one_pos.trans_le hd) (pow_pos hr 8)
  have f := (le_abs_self _).trans (round_flux_bound h reg ap ang)
  have total := weightedTotal_bound h hd hr pos
  have win := shifted_window h hr hk hd reg.1 base pos
  have bound : M.criticalNegative (D*R^8) β ≤
      (7*B+8*k^(-(3/8):ℝ)*L)*(errorSize (R^8))^2 := by
    linarith only [win,f,total]
  refine ⟨bound,(shifted_negative_compare h hr hd β).trans ?_⟩
  rw [shiftBudget,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg (zero_le_one.trans hd) _)

end Ricci5.Kummer.Forms.IndependentMarking
