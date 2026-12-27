import Ricci5.KummerRelativeBounds
import Ricci5.KummerSmallPatchSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The operator difference for actual deformations of all sixteen
exceptional areas. The local estimate is independent of descent. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric Annular

open LocalMetric.ShiftedSlice

theorem area_operator_difference {α δ : ℝ} (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ b ∈ closedBall (1:ℝ) (1/2), ∀ {ν : ℝ} (u : WeightedC2 P p ν α δ) (y : Resolved) (j : I),
        Box (closedBall (p y).center (δ/2)) (δ/2) α
          (fun x => driftRows P p ν (areaPath P p b) (WeightedC2.toForm u) y x j)
          (C * dist b 1 * ‖u‖) := by
  obtain ⟨r,K,_,hr,hk,_,bounds⟩ := area_metric_bounds ha hb hd le
  refine ⟨r,driftCost (2*K),hr,driftCost_nonneg (by positivity),?_⟩
  intro P p small valid b hit ν u y j
  have d1 : δ ≤ 1 := le.trans (by norm_num)
  have near := (bounds small valid).1 b hit (dist b 1) le_rfl
  have h := near.control valid hd d1 ha hb dist_nonneg y
  have lt := half_lt_self hd
  exact h.connection.rough_difference (u.bound.localBound y _ lt) (half_pos hd) (lt.le.trans d1)
    ha hb h.regLeft h.regRight j

set_option maxHeartbeats 1200000 in
theorem area_inverse_variation {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B N : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < B ∧ 0 < N ∧
      ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      (∀ᶠ b in 𝓝 (1:ℝ), DriftCompatible P L.patch ν α δ (areaPath P L.patch b)) →
      ∃ T D, MetricVariation P L.patch ν α δ B (areaPath P L.patch) (areaJet P L.patch 1) 1 T D ∧
        ‖D‖ ≤ N ∧ ‖deriv T 1‖ ≤ 4*B^2*N := by
  obtain ⟨r,δ,B,hr,hd,le,hB,get⟩ := cut_small_patch_solver lo hi ha hb
  obtain ⟨s,K,M,hs,hk,hm,bounds⟩ := area_metric_bounds ha hb hd le
  obtain ⟨θ,A,ht,_,trans⟩ := cut_overlap lo hd (half_pos hd)
  have d1 : δ ≤ 1 := le.trans (by norm_num)
  obtain ⟨η,C,hη,hC,vary⟩ := overlap_regular_variation (H:=A) lo ha hb hd d1 hB.le hk.le ht
  refine ⟨min r (min s 1),δ,B,4*C*M,lt_min hr (lt_min hs one_pos),hd,le,hB,by positivity,?_⟩
  intro P small
  have sr : SmallScale P r := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  have ps : SmallScale P s := ⟨(lt_min_iff.mp (lt_min_iff.mp small.1).2).1,
    (lt_min_iff.mp (lt_min_iff.mp small.2.1).2).1,(lt_min_iff.mp (lt_min_iff.mp small.2.2).2).1⟩
  obtain ⟨L⟩ := get P sr
  refine ⟨L,?_⟩
  intro law
  obtain ⟨near,jet,size,osc⟩ := bounds ps L.valid_patch
  have close : ∀ᶠ b in 𝓝 (1:ℝ), NearbyMetric P L.patch α δ η K (areaPath P L.patch b) ∧
      DriftCompatible P L.patch ν α δ (areaPath P L.patch b) := by
    filter_upwards [closedBall_mem_nhds (1:ℝ) (by norm_num : (0:ℝ) < 1/2),
      closedBall_mem_nhds (1:ℝ) hη,law] with b hit eps compat
    exact ⟨near b hit η (mem_closedBall.mp eps),compat⟩
  obtain ⟨T,D,var,est⟩ := vary L (lt_min_iff.mp (lt_min_iff.mp small.1).2).2.le
    (trans L.valid_patch) close jet
  obtain ⟨op,inverse⟩ := est M hm.le size osc
  exact ⟨T,D,var,op,inverse.trans_eq (by ring)⟩

end Ricci5.Kummer.RealGeometry
