import Ricci5.KummerRelativeBounds
import Ricci5.KummerSmallPatchSolver
import Ricci5.KummerScaleInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single reference atlas and a uniform perturbation radius for the
relative area path. The bound is in operator norm between the original
geometric source and target spaces. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration Concentration.Physical Concentration.Physical.CutMetric

set_option maxHeartbeats 1000000 in
theorem area_solve_of_regular
    (law : ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ b : ℝ},
      (∀ y, (p y).valid P y δ) → 0 < δ →
      (∀ y, ∀ x ∈ ball (p y).center δ, LocalMetric.RegularAt (areaPath P p b y) x) →
      DriftCompatible P p ν α δ (areaPath P p b))
    {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B η M : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < B ∧ 0 < η ∧ 0 < M ∧
      ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∀ b ∈ closedBall (1:ℝ) η,
      ∃ T : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖T‖ ≤ 2*B ∧ ‖T - L.solve‖ ≤ M*dist b 1 ∧
        ∀ f u, MetricEquation (areaPath P L.patch b) u f ↔ u = T f := by
  obtain ⟨r,δ,B,hr,hd,le,hB,get⟩ := cut_small_patch_solver lo hi ha hb
  obtain ⟨s,K,_,hs,hk,_,bounds⟩ := area_metric_bounds ha hb hd le
  obtain ⟨θ,A,ht,_,trans⟩ := cut_overlap lo hd (half_pos hd)
  have d1 : δ ≤ 1 := le.trans (by norm_num)
  obtain ⟨η,M,hη,hM,solve⟩ :=
    overlap_nearby_solver (H:=A) lo ha hb hd d1 hB.le hk.le ht
  refine ⟨min r (min s 1),δ,B,min η (1/2),M,lt_min hr (lt_min hs one_pos),hd,le,hB,
    lt_min hη (by norm_num),hM,?_⟩
  intro P small
  have reduce {e : ℝ} (le : min r (min s 1) ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le le,small.2.1.trans_le le,small.2.2.trans_le le⟩
  obtain ⟨L⟩ := get P (reduce (min_le_left _ _))
  have ps := reduce ((min_le_right _ _).trans (min_le_left _ _))
  have a1 : P.a ≤ 1 := small.1.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨L,?_⟩
  intro b hit
  have near := (bounds ps L.valid_patch).1 b (closedBall_subset_closedBall (min_le_right _ _) hit)
    (dist b 1) le_rfl
  exact solve L a1 (trans L.valid_patch) dist_nonneg ((mem_closedBall.mp hit).trans (min_le_left _ _))
    near (law L.valid_patch hd near.regular)

end Ricci5.Kummer.RealGeometry
