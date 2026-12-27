import Ricci5.KummerTipwiseDescent
import Ricci5.KummerTipwiseImage
import Ricci5.KummerAreaSolve

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single actual atlas and a two-sided bounded isomorphism for
the complete cube of independent relative cap scales. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 2600000 in
theorem tipwise_isomorphism {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B η M C : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < B ∧ 0 < η ∧ 0 < M ∧ 0 < C ∧
      ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∀ b ∈ closedBall (1 : Tip → ℝ) η,
      ∃ U : TestSource P ν α ≃L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖U.toContinuousLinearMap‖ ≤ 2*B ∧ ‖U.symm.toContinuousLinearMap‖ ≤ C ∧
        ‖U.toContinuousLinearMap - L.solve‖ ≤ M*dist b 1 ∧
        ∀ f u, MetricEquation (tipwisePath P L.patch b) u f ↔ u = U f := by
  obtain ⟨r,δ,B,hr,hd,le,hB,get⟩ := cut_small_patch_solver lo hi ha hb
  obtain ⟨s,K,_,hs,hk,_,bounds⟩ := area_metric_bounds ha hb hd le
  obtain ⟨t,C,ht,hC,img⟩ := tipwise_image lo ha hb hd le
  obtain ⟨θ,A,hθ,_,trans⟩ := cut_overlap lo hd (half_pos hd)
  have d1 : δ ≤ 1 := le.trans (by norm_num)
  obtain ⟨η,M,hη,hM,solve⟩ :=
    overlap_nearby_solver (H:=A) lo ha hb hd d1 hB.le hk.le hθ
  let R := min (min r s) (min t (min capScaleThreshold 1))
  refine ⟨R,δ,B,min η (1/2),M,C,lt_min (lt_min hr hs)
    (lt_min ht (lt_min capScaleThreshold_pos one_pos)),hd,le,hB,
    lt_min hη (by norm_num),hM,hC,?_⟩
  intro P small
  have red {e : ℝ} (h : R ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  obtain ⟨L⟩ := get P (red ((min_le_left _ _).trans (min_le_left _ _)))
  have ps := red ((min_le_left _ _).trans (min_le_right _ _))
  have pt := red ((min_le_right _ _).trans (min_le_left _ _))
  have zz : R ≤ min capScaleThreshold 1 := (min_le_right _ _).trans (min_le_right _ _)
  have sm := red (zz.trans (min_le_left _ _))
  have a1 : P.a ≤ 1 := small.1.le.trans (zz.trans (min_le_right _ _))
  refine ⟨L,?_⟩
  intro b hit
  have size (k : Tip) : dist (b k) 1 ≤ dist b 1 := by
    simpa only [Pi.one_apply] using dist_le_pi_dist b (1 : Tip → ℝ) k
  have hits (k : Tip) : b k ∈ closedBall (1:ℝ) (1/2) :=
    mem_closedBall.mpr ((size k).trans ((mem_closedBall.mp hit).trans (min_le_right _ _)))
  have near := (bounds ps L.valid_patch).1
  have comp : DriftCompatible P L.patch ν α δ (tipwisePath P L.patch b) :=
    tipwise_compatible sm L.valid_patch hd le hits fun k =>
      (near (b k) (hits k) (dist b 1) (size k)).regular
  obtain ⟨T,norm,dist,eq⟩ := solve L a1 (trans L.valid_patch) dist_nonneg
    ((mem_closedBall.mp hit).trans (min_le_left _ _)) (tipwise_near hits size near) comp
  obtain ⟨U,e,inv⟩ := equation_equivalence L.valid_patch hd hC.le T eq
    (img pt L.valid_patch hits comp)
  refine ⟨U,e.symm ▸ norm,inv,?_,?_⟩
  · rw [e]
    exact dist
  · rw [← e] at eq
    exact eq

end Ricci5.Kummer.RealGeometry
