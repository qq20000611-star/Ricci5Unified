import Ricci5.KummerOrbitPrescribedCap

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


def criticalEnergy (M : IndependentMarking) (a : ℝ) (b : SmoothPotentialTriple) :=
  ∫ y, criticalWeight a y * M.tripleEnergy b.val y ∂flatMeasure

theorem total_split (M : IndependentMarking) (b : SmoothPotentialTriple) :
    M.tripleEnergy b.val = M.positiveTotal b + M.negativeTotal b := by
  funext y
  simp only [tripleEnergy,exactEnergy,Finset.sum_add_distrib,positiveTotal,negativeTotal,Pi.add_apply]

theorem total_continuous (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (b : SmoothPotentialTriple) : Continuous (M.tripleEnergy b.val) := by
  rw [total_split]
  exact (continuous_finsetSum _ (fun j _ => M.positiveEnergy_continuous h (b.property j))).add
    (M.negative_continuous h b)

theorem critical_split (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {a : ℝ} (ap : 0 < a) (b : SmoothPotentialTriple) :
    M.criticalEnergy a b =
      (∫ y, criticalWeight a y * M.positiveTotal b y ∂flatMeasure) + M.criticalNegative a b := by
  have cp : Continuous (M.positiveTotal b) :=
    continuous_finsetSum _ fun j _ => M.positiveEnergy_continuous h (b.property j)
  simp only [criticalEnergy,total_split,Pi.add_apply,mul_add,criticalNegative]
  exact integral_add (((criticalWeight_cont ap).mul cp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    (((criticalWeight_cont ap).mul (M.negative_continuous h b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem total_le_gap (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (b a : SmoothPotentialTriple) (y : Resolved) :
    M.tripleEnergy b.val y ≤ 2*M.tripleEnergy a.val y + 2*M.tripleEnergy (b.val-a.val) y := by
  rw [tripleEnergy,tripleEnergy,tripleEnergy,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have pos := M.positive_triangle h (show SmoothCovector (0:RealCovector) from originTriple.property j)
    (a.property j) (b.property j) y
  rw [sub_zero,sub_zero] at pos
  simp only [Pi.sub_apply,exactEnergy]
  linarith only [pos,M.negative_triangle h (a.property j) (b.property j) y]

variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
  {R K : ℝ} {T : SmoothPotentialTriple → SmoothPotentialTriple}

theorem critical_total_transfer (h : M.Realizes p s) (hr : 0 < R)
    (step : ∀ α β, M.WeightedEnergyBall (R^8) K α → M.WeightedEnergyBall (R^8) K β →
      M.energyGap (T β) (T α) ≤ 4*(K*gain (R^8))^2 * M.energyGap β α)
    {α : SmoothPotentialTriple} (w : M.WeightedEnergyBall (R^8) K α) :
    M.criticalEnergy (R^8) (T α) ≤ 2*M.criticalEnergy (R^8) (T originTriple) +
      8*K^4*R^(13/2:ℝ)*(errorSize (R^8))^2 := by
  let a := R^8
  have ap : 0 < a := pow_pos hr 8
  let c := a^(-(3/2):ℝ)
  have cp : 0 < c := Real.rpow_pos_of_pos ap _
  let b := T originTriple
  let d := (T α).val-b.val
  have le : M.energyGap (T α) b ≤ 4*K^4*gain a^4 := by
    apply (step originTriple α (M.origin_ball h _ _) w).trans
    apply (mul_le_mul_of_nonneg_left (w.integral_le h ap)
      (by positivity : (0:ℝ) ≤ 4*(K*gain a)^2)).trans
    exact le_of_eq (by ring)
  have pow : c * gain a^4 = R^(13/2:ℝ)*(errorSize a)^2 := by
    unfold c a
    rw [(scale_factor R hr).1,Real.rpow_neg ap.le]
    change (a^(3/2:ℝ))⁻¹ * (R^(13/2:ℝ) * a^(3/2:ℝ) * (errorSize a)^2) = _
    have nz := (Real.rpow_pos_of_pos ap (3/2:ℝ)).ne'
    field_simp
    rfl
  have ii (v : SmoothPotentialTriple) :
      Integrable (fun y => criticalWeight a y * M.tripleEnergy v.val y) flatMeasure :=
    ((criticalWeight_cont ap).mul (M.total_continuous h v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have id : Integrable (M.tripleEnergy d) flatMeasure := M.energyGap_integrable h _ _
  have point (y) : criticalWeight a y * M.tripleEnergy (T α).val y ≤
      2*(criticalWeight a y * M.tripleEnergy b.val y) + (2*c)*M.tripleEnergy d y := by
    have lo : criticalWeight a y ≤ c :=
      Real.rpow_le_rpow_of_nonpos ap (radius_lower ap y) (by norm_num)
    have e : M.tripleEnergy (T α).val y ≤ 2*M.tripleEnergy b.val y + 2*M.tripleEnergy d y :=
      M.total_le_gap h _ _ _
    linarith only [mul_le_mul_of_nonneg_left e (criticalWeight_pos ap y).le,
      mul_le_mul_of_nonneg_right lo (M.tripleEnergy_nonneg h d y)]
  have z := integral_mono (ii (T α)) (((ii b).const_mul 2).add (id.const_mul (2*c))) point
  simp only [Pi.add_apply] at z
  rw [integral_add ((ii b).const_mul 2) (id.const_mul (2*c)),integral_const_mul,integral_const_mul] at z
  apply z.trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2*c)).trans
  change 2*c*(4*K^4*gain a^4) ≤ 8*K^4*R^(13/2:ℝ)*(errorSize a)^2
  exact le_of_eq (by linear_combination 8*K^4*pow)


end Ricci5.Kummer.Forms.IndependentMarking
