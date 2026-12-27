import Ricci5.KummerShortTransitions
import Ricci5.KummerNearbySolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The size of the perturbation is chosen before the background and
the reference solver. Uniformity of transitions only concerns short
pairs. No chart identification across different backgrounds is used. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

theorem uniform_nearby_solver {ν α δ B K H θ : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1) (hB : 0 ≤ B)
    (hk : 0 ≤ K) (hH : 0 ≤ H) (ht : 0 < θ) (ht' : θ ≤ 1) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ {P : BackgroundScale} (L : PhysicalSolver P ν α δ B),
      P.a ≤ 1 → ShortTransitions P L.patch ν (δ/2) θ H →
      ∀ {ε : ℝ} {m : ChartMetrics}, 0 ≤ ε → ε ≤ η →
      NearbyMetric P L.patch α δ ε K m → DriftCompatible P L.patch ν α δ m →
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*ε ∧ ∀ f u, MetricEquation m u f ↔ u = T f := by
  obtain ⟨C,hC,comp⟩ := uniform_comparison_of_transitions hd lo ha hb ht ht' hk hH
  have dc := driftCost_nonneg (show 0 ≤ 2*K by positivity)
  let a := C * driftCost (2*K) * B
  have a0 : 0 ≤ a := by unfold a; positivity
  refine ⟨(1/2)/(a+1),2*B^2*(C*driftCost (2*K))+1,by positivity,by positivity,?_⟩
  intro P L scale frame e g he small h law
  have cmp : PatchComparison P L.patch ν α (δ/2) C := comp scale L.valid_patch
    (fun y i j => h.reference y _ (mem_closedBall_self (half_pos hd).le) i j) (half_pos hd) frame
  have size : C * driftCost (2*K) * e * B ≤ 1/2 := by
    rw [show C * driftCost (2*K) * e * B = e*a by unfold a; ring]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he).trans
      ((le_div_iff₀ (by positivity : 0 < a+1)).mp small)
  obtain ⟨T,b,d,eq⟩ := L.metric_inverse_of_comparison hd (half_pos hd)
    (half_lt_self hd) ((half_lt_self hd).le.trans le) ha hb hC.le cmp he
    (show 0 ≤ 2*K by positivity) (h.control L.valid_patch hd le ha hb he) law size
  refine ⟨T,b,d.trans ?_,eq⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he

end Ricci5.Kummer.RealGeometry
