import Ricci5.KummerShiftRegion

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Transfer the bound for the clipped energy to the original weight, after absorbing at the enlarged scale. -/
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

def HasLinkRepresentation (M : IndependentMarking) (β : SmoothPotentialTriple) (k A R : ℝ) : Prop :=
  ∃ (I : Type) (_ : MeasurableSpace I) (μ : Measure I) (a r σ : I → ℝ) (u : I → Link.Form),
    M.LinkComparison β k A R μ a r σ u

def shiftBudget (D k B L : ℝ) := D^(3/2:ℝ) * (7*B+8*k^(-(3/8):ℝ)*L)

theorem shiftBudget_nonneg {D k B L : ℝ} (hd : 1 ≤ D) (hk : 0 < k)
    (hb : 0 ≤ B) (hl : 0 ≤ L) : 0 ≤ shiftBudget D k B L := by
  have dp : 0 < D := by linarith
  unfold shiftBudget
  positivity

theorem shifted_absorption {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {R k D B L : ℝ} (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D)
    (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k (D*R^8) R))
    {β : SmoothPotentialTriple} (base : M.energyGap β originTriple ≤ L*R^60)
    (pos : (∫ y, criticalWeight (R^8) y * M.positiveTotal β y ∂flatMeasure) ≤
      B*(errorSize (R^8))^2)
    (repr : M.HasLinkRepresentation β k (D*R^8) R) :
    M.criticalNegative (D*R^8) β ≤ (7*B+8*k^(-(3/8):ℝ)*L)*(errorSize (R^8))^2 ∧
    M.criticalNegative (R^8) β ≤ shiftBudget D k B L * (errorSize (R^8))^2 := by
  obtain ⟨I,inst,μ,a,r,σ,u,rep⟩ := repr
  have f := (le_abs_self _).trans (shifted_flux_bound rep)
  have total := weightedTotal_bound h hd hr pos
  have win := shifted_window h hr hk hd sm base pos
  have bound : M.criticalNegative (D*R^8) β ≤
      (7*B+8*k^(-(3/8):ℝ)*L)*(errorSize (R^8))^2 := by
    linarith only [win, f, total]
  refine ⟨bound,(shifted_negative_compare h hr hd β).trans ?_⟩
  rw [shiftBudget, mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg (zero_le_one.trans hd) _)

end Ricci5.Kummer.Forms.IndependentMarking
