import Ricci5.KummerAreaInverse
import Ricci5.KummerAreaCoefficients
import Ricci5.KummerRoughImage
import Ricci5.KummerEquationEquivalence
import Ricci5.KummerAtlasInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Both sides of the bounded isomorphism. Every element of the
weighted domain has a genuine global right-hand side, with a bound
uniform over the cut backgrounds and the allowed relative areas. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open LocalMetric.ShiftedSlice

set_option maxHeartbeats 1600000 in
theorem area_image {ν α δ : ℝ} (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ b ∈ closedBall (1:ℝ) (1/2),
      ∀ u : WeightedC2 P p ν α δ, ∃ f : TestSource P ν α,
        MetricEquation (areaPath P p b) u f ∧ ‖f‖ ≤ C * ‖u‖ := by
  obtain ⟨r,M,hr,hm,coeff⟩ := area_coefficients ha hb hd le
  obtain ⟨s,K,_,hs,_,_,near⟩ := area_metric_bounds ha hb hd le
  have lt := half_lt_self hd
  obtain ⟨t,C,ht,hC,comp⟩ := cut_atlas_comparison lo ha hb hd (half_pos hd) lt.le
  refine ⟨min r (min s t),C*(4*M),lt_min hr (lt_min hs ht),by positivity,?_⟩
  intro P p small valid b hit u
  have red {e : ℝ} (h : min r (min s t) ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have reg := ((near (red ((min_le_right _ _).trans (min_le_left _ _))) valid).1 b hit
    (dist b 1) le_rfl).regular
  let F := assemble valid hd (ν+2)
    (areaRows P (capScaleChange P b) p ν (WeightedC2.toForm u))
  have read (y) (x) (hx : x ∈ ball (p y).center δ) :
      (p y).read P (ν+2) F x =
        roughOne (areaPath P p b y) ((p y).read P ν (WeightedC2.toForm u)) x :=
    area_read_assembled (capScaleChange_S P b) valid hd reg u y x hx
  have bound : PatchBound P p ν α (δ/2) (4*M*‖u‖) F := by
    intro y j
    obtain ⟨size,osc⟩ := coeff (red (min_le_left _ _)) valid b hit y j
    have d1 : δ/2 ≤ 1 := lt.le.trans (le.trans (by norm_num))
    have est := (u.bound.localBound y _ lt).rough_image_box (m:=areaPath P p b y)
      (half_pos hd) d1 ha hb (fun x hx => reg y x (closedBall_subset_ball lt hx))
      j hm.le size osc
    apply est.of_eqOn
    intro x hx
    exact congrFun (read y x (closedBall_subset_ball lt hx)).symm j
  have tst := comp (red ((min_le_right _ _).trans (min_le_right _ _))) valid (by positivity) bound
  refine ⟨TestSource.ofBound tst,fun y x hx => (read y x hx).symm,?_⟩
  rw [mul_assoc C]
  exact TestSource.ofBound_norm_le tst

theorem area_isomorphism {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ B η M C : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < B ∧ 0 < η ∧ 0 < M ∧ 0 < C ∧
      ∀ P : BackgroundScale, SmallScale P r → ∃ L : PhysicalSolver P ν α δ B,
      ∀ b ∈ closedBall (1:ℝ) η,
      ∃ U : TestSource P ν α ≃L[ℝ] WeightedC2 P L.patch ν α δ,
        ‖U.toContinuousLinearMap‖ ≤ 2*B ∧ ‖U.symm.toContinuousLinearMap‖ ≤ C ∧
        ‖U.toContinuousLinearMap - L.solve‖ ≤ M*dist b 1 ∧
        ∀ f u, MetricEquation (areaPath P L.patch b) u f ↔ u = U f := by
  obtain ⟨r,δ,B,η,M,hr,hd,le,hB,hη,hM,solve⟩ := area_inverse lo hi ha hb
  obtain ⟨s,C,hs,hC,img⟩ := area_image lo ha hb hd le
  refine ⟨min r s,δ,B,min η (1/2),M,C,lt_min hr hs,hd,le,hB,
    lt_min hη (by norm_num),hM,hC,?_⟩
  intro P small
  have red {e : ℝ} (h : min r s ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  obtain ⟨L,H⟩ := solve P (red (min_le_left _ _))
  refine ⟨L,?_⟩
  intro b hit
  obtain ⟨T,norm,dist,spec⟩ := H b (closedBall_subset_closedBall (min_le_left _ _) hit)
  obtain ⟨U,e,inv⟩ := equation_equivalence L.valid_patch hd hC.le T spec
    (img (red (min_le_right _ _)) L.valid_patch b (closedBall_subset_closedBall (min_le_right _ _) hit))
  refine ⟨U,e.symm ▸ norm,inv,?_,?_⟩
  · rw [e]
    exact dist
  · rw [← e] at spec
    exact spec

end Ricci5.Kummer.RealGeometry
