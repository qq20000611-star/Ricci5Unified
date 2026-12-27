import Ricci5.KummerAreaDescent
import Ricci5.KummerAreaSolve
import Ricci5.KummerRelativeOperator

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform inverse and variation along the actual simultaneous
relative area path. No chart compatibility hypothesis remains. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem area_inverse {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B η M : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < B ∧ 0 < η ∧ 0 < M ∧
      ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∀ b ∈ closedBall (1:ℝ) η,
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*dist b 1 ∧
        ∀ f u, MetricEquation (areaPath P L.patch b) u f ↔ u = T f :=
  area_solve_of_regular (fun valid hd reg => area_compatible valid hd reg) lo hi ha hb

theorem area_variation {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B N : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < B ∧ 0 < N ∧
      ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∃ T D, MetricVariation P L.patch ν α δ B (areaPath P L.patch) (areaJet P L.patch 1) 1 T D ∧
        ‖D‖ ≤ N ∧ ‖deriv T 1‖ ≤ 4*B^2*N := by
  obtain ⟨r,δ,B,N,hr,hd,le,hB,hN,solve⟩ := area_inverse_variation lo hi ha hb
  obtain ⟨s,K,_,hs,_,_,bound⟩ := area_metric_bounds ha hb hd le
  refine ⟨min r s,δ,B,N,lt_min hr hs,hd,le,hB,hN,?_⟩
  intro P small
  have red {e : ℝ} (h : min r s ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  obtain ⟨L,H⟩ := solve P (red (min_le_left _ _))
  refine ⟨L,H ?_⟩
  filter_upwards [closedBall_mem_nhds (1:ℝ) (by norm_num : (0:ℝ) < 1/2)] with b hit
  have near := (bound (red (min_le_right _ _)) L.valid_patch).1 b hit (dist b 1) le_rfl
  exact area_compatible L.valid_patch hd near.regular

end Ricci5.Kummer.RealGeometry
