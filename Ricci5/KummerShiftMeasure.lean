import Ricci5.KummerShiftRate

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Compare the signed radial integrals to the true weighted triple energy. Orientations and multiplicities can be included in the measure and a bounded sign. -/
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

def weightedTotal (M : IndependentMarking) (A : ℝ) (β : SmoothPotentialTriple) :=
  ∫ y, criticalWeight A y * M.tripleEnergy β.val y ∂flatMeasure

theorem weightedTotal_bound {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {D R B : ℝ} (hd : 1 ≤ D) (hr : 0 < R)
    {β : SmoothPotentialTriple}
    (pos : (∫ y, criticalWeight (R^8) y * M.positiveTotal β y ∂flatMeasure) ≤
      B*(errorSize (R^8))^2) :
    M.weightedTotal (D*R^8) β ≤ B*(errorSize (R^8))^2 + M.criticalNegative (D*R^8) β := by
  let A := D*R^8
  have dp : 0 < D := by linarith
  have ap : 0 < A := by unfold A; positivity
  have cp : Continuous (M.positiveTotal β) :=
    continuous_finsetSum _ fun i _ => M.positiveEnergy_continuous h (β.property i)
  have cn := M.negative_continuous h β
  have pn (y) : 0 ≤ M.positiveTotal β y := Finset.sum_nonneg fun i _ => (M.energy_signs h _ _).1
  have bp := (weighted_test_le (criticalWeight_cont ap) cp hr pn (fun y =>
    (weight_sandwich hd (pow_pos hr _) y).1)).trans pos
  have ip := ((criticalWeight_cont ap).mul cp).integrable_of_hasCompactSupport
    (μ := flatMeasure) (HasCompactSupport.of_compactSpace _)
  have ineg := ((criticalWeight_cont ap).mul cn).integrable_of_hasCompactSupport
    (μ := flatMeasure) (HasCompactSupport.of_compactSpace _)
  have eq (y) : M.tripleEnergy β.val y = M.positiveTotal β y + M.negativeTotal β y := by
    unfold tripleEnergy positiveTotal negativeTotal exactEnergy
    rw [Finset.sum_add_distrib]
  have t := integral_add ip ineg
  simp only [Pi.mul_apply] at t
  change (∫ y, criticalWeight A y * M.tripleEnergy β.val y ∂flatMeasure) ≤ _
  simp_rw [eq,mul_add]
  rw [t]
  exact add_le_add bp le_rfl

variable {I : Type*} [MeasurableSpace I]

def trimIntegrand (a r σ : I → ℝ) (u : I → Link.Form) (A l : ℝ) (i : I) :=
  σ i * (deriv (trimPower l (A^4-(a i)^4)) (r i) * Link.integral (Link.Mode.wedge (u i)))

def LinkComparison (M : IndependentMarking) (β : SmoothPotentialTriple) (k A R : ℝ)
    (μ : Measure I) (a r σ : I → ℝ) (u : I → Link.Form) : Prop :=
  (∀ᵐ i ∂μ, 0 < a i ∧ a i ≤ A ∧ a i < r i ∧ |σ i| ≤ 1 ∧ linkAdmissible (u i)) ∧
  Integrable (trimIntegrand a r σ u A (clipLevel k R)) μ ∧
  Integrable (linkCost a r (fun i => A^4-(a i)^4) u) μ ∧
  M.shiftedFlux k A R β = ∫ i, trimIntegrand a r σ u A (clipLevel k R) i ∂μ ∧
  (∫ i, linkCost a r (fun j => A^4-(a j)^4) u i ∂μ) ≤ M.weightedTotal A β

theorem shifted_flux_bound {M : IndependentMarking} {β : SmoothPotentialTriple} {k A R : ℝ}
    {μ : Measure I} {a r σ : I → ℝ} {u : I → Link.Form}
    (h : M.LinkComparison β k A R μ a r σ u) :
    |M.shiftedFlux k A R β| ≤ 3/4 * M.weightedTotal A β := by
  obtain ⟨reg,ift,ic,eq,area⟩ := h
  rw [eq]
  apply (abs_integral_le_integral_abs).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left area (by norm_num : (0:ℝ) ≤ 3/4))
  rw [← integral_const_mul]
  apply integral_mono_ae ift.abs (ic.const_mul _)
  filter_upwards [reg] with i hi
  obtain ⟨ha,hA,hr,hs,hu⟩ := hi
  unfold trimIntegrand linkCost
  rw [abs_mul, ← mul_assoc]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans
    (trim_weighted_link ha hr (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hA 4)) _ _ hu)

end Ricci5.Kummer.Forms.IndependentMarking
