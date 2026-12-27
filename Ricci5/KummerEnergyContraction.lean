import Ricci5.KummerEnergyDifference

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Uniform contraction in integrated energy on a pointwise small set.
This does not assume that the set is invariant. -/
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


def energyGap (M : IndependentMarking) (b a : SmoothPotentialTriple) :=
  ∫ y, M.tripleEnergy (b.val-a.val) y ∂flatMeasure

def densityClose (M : IndependentMarking) : Prop :=
  ∀ y, |(M.wedgeDensity y).det-1| ≤ 1/2

theorem rowEnergy_cont (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a) :
    Continuous (M.rowEnergy a) := by
  have ca (i) : Continuous (fun y => M.pairedDerivative a y i) :=
    M.wedgeMoment_continuous ha (e:=component i) rfl
  exact continuous_finsetSum Finset.univ fun i _ => (ca i).mul (ca i)

theorem exactEnergy_le_rows (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {a : RealCovector} (ha : SmoothCovector a) :
    (∫ y, M.exactEnergy a y ∂flatMeasure) ≤ 4 * ∫ y, M.rowEnergy a y ∂flatMeasure := by
  obtain ⟨ip,_,eq⟩ := M.paired_energy_identity h ha
  have ir := (M.rowEnergy_cont ha).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have cmp : (∫ y, M.positiveEnergy a y ∂flatMeasure) ≤
      (1+2*(1/2:ℝ)) * ∫ y, M.rowEnergy a y ∂flatMeasure := by
    rw [← integral_const_mul]
    exact integral_mono ip (ir.const_mul _) fun y => (M.energy_window h a y (det y) le_rfl).2
  rw [(M.exactEnergy_integral h ha).2,eq]
  linarith only [cmp]

theorem energyGap_integrable (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (b a : SmoothPotentialTriple) :
    Integrable (M.tripleEnergy (b.val-a.val)) flatMeasure :=
  integrable_finsetSum _ fun i _ =>
    (M.exactEnergy_integral h (smoothCovector_sub (b.property i) (a.property i))).1

theorem rowGap_cont (M : IndependentMarking) (b a : SmoothPotentialTriple) :
    Continuous (M.tripleRowEnergy (b.val-a.val)) :=
  continuous_finsetSum _ fun i _ =>
    M.rowEnergy_cont (smoothCovector_sub (b.property i) (a.property i))

theorem energyGap_le_rows (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) (b a : SmoothPotentialTriple) :
    M.energyGap b a ≤ 4 * ∫ y, M.tripleRowEnergy (b.val-a.val) y ∂flatMeasure := by
  have sm (i) : SmoothCovector ((b.val-a.val) i) :=
    smoothCovector_sub (b.property i) (a.property i)
  have ir (i) : Integrable (M.rowEnergy ((b.val-a.val) i)) flatMeasure :=
    (M.rowEnergy_cont (sm i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold energyGap tripleEnergy tripleRowEnergy
  rw [integral_finsetSum _ (fun i _ => (M.exactEnergy_integral h (sm i)).1),
    integral_finsetSum _ (fun i _ => ir i),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => M.exactEnergy_le_rows h det (sm i)

theorem SolvesBalanceStep.energy_contraction {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {a b u v : SmoothPotentialTriple} (ea : M.SolvesBalanceStep g A a u)
    (eb : M.SolvesBalanceStep g A b v) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1) (det : M.densityClose)
    {t : ℝ} (ha : ∀ y, M.tripleEnergy a.val y ≤ t^2) (hb : ∀ y, M.tripleEnergy b.val y ≤ t^2) :
    M.energyGap v u ≤ 4*t^2 * M.energyGap b a := by
  apply (M.energyGap_le_rows h det v u).trans
  rw [mul_assoc,energyGap,← integral_const_mul (t^2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono ((M.rowGap_cont v u).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((M.energyGap_integrable h b a).const_mul _)
  intro y
  apply (ea.triple_difference eb h hn y).trans
  change _ ≤ t^2 * M.tripleEnergy (b.val-a.val) y
  rw [mul_comm (t^2)]
  exact mul_le_mul_of_nonneg_left (by linarith only [ha y,hb y]) (M.tripleEnergy_nonneg h _ _)


end Ricci5.Kummer.Forms.IndependentMarking
