import Ricci5.KummerSumConstant
import Ricci5.KummerSingleTipOperator
import Ricci5.KummerTipOperatorSum

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On fixed weighted spaces the full operator splits into the sum
of single-tip operators, with a constant correction for the common
exterior. Thus all Fréchet derivatives have scale-independent bounds. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 2400000 in
theorem tipwise_operator_smooth {ν α δ : ℝ} (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ (r : ℝ) (M : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < M n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∃ A : (Tip → ℝ) → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α,
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (1:Tip → ℝ) (1/2)) ∧
        ∀ b ∈ ball (1:Tip → ℝ) (1/2),
          (∀ f u, MetricEquation (tipwisePath P p b) u f ↔ A b u = f) ∧
          ∀ n, ‖iteratedFDeriv ℝ n A b‖ ≤ M n := by
  obtain ⟨r,M,hr,pos,get⟩ := single_tip_operator lo ha hb hd le
  refine ⟨r,fun n => (2 * (Fintype.card Tip : ℝ) + 1) * M n,hr,
    fun n => mul_pos (by positivity) (pos n),?_⟩
  intro P p small valid
  choose B sm act bd using get small valid
  obtain ⟨joint,bound⟩ := sum_constant_bounds (0:Tip) sm bd
  refine ⟨_,joint,?_⟩
  intro b hit
  exact ⟨tip_operator_sum valid hd B act hit 0, fun n => bound n b hit⟩

end Ricci5.Kummer.RealGeometry
