import Ricci5.KummerTipwisePath
import Ricci5.KummerAreaIsomorphism

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! An overlap law for the drift suffices for descent of the full rough
operator. The coefficient bound on each patch uses only the parameter
chosen at its center, so there is no loss from the number of tips. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder LocalMetric.ShiftedSlice

theorem rough_frame_of_drift {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ : ℝ} {m : ChartMetrics} (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (law : DriftCompatible P p ν α δ m) (u : WeightedC2 P p ν α δ) :
    FrameLaw P p (ν+2) δ (fun y x =>
      roughOne (m y) ((p y).read P ν (WeightedC2.toForm u)) x) := by
  have ref (y) (x) (hx : x ∈ ball (p y).center δ) :
      LocalMetric.RegularAt (areaPath P p 1 y) x := by
    rw [areaPath_one]
    exact (valid y).regular (ball_subset_closedBall hx)
  intro y x hx z T e
  have base := area_frame (capScaleChange_S P 1) valid hd ref u y x hx z T e
  change roughOne (areaPath P p 1 y) _ x = T (roughOne (areaPath P p 1 z) _ (p z).center) at base
  rw [areaPath_one,areaPath_one] at base
  have drift := law u y x hx z T e
  unfold driftRows at drift
  rw [map_sub] at drift
  simpa only [sub_add_cancel] using congrArg₂ (· + ·) drift base

set_option maxHeartbeats 1600000 in
theorem tipwise_image {ν α δ : ℝ} (lo : 0 < ν) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ {b : Tip → ℝ},
      (∀ t, b t ∈ closedBall (1:ℝ) (1/2)) →
      DriftCompatible P p ν α δ (tipwisePath P p b) →
      ∀ u : WeightedC2 P p ν α δ, ∃ f : TestSource P ν α,
        MetricEquation (tipwisePath P p b) u f ∧ ‖f‖ ≤ C * ‖u‖ := by
  obtain ⟨r,M,hr,hm,coeff⟩ := area_coefficients ha hb hd le
  obtain ⟨s,K,_,hs,_,_,near⟩ := area_metric_bounds ha hb hd le
  have lt := half_lt_self hd
  obtain ⟨t,C,ht,hC,comp⟩ := cut_atlas_comparison lo ha hb hd (half_pos hd) lt.le
  refine ⟨min r (min s t),C*(4*M),lt_min hr (lt_min hs ht),by positivity,?_⟩
  intro P p small valid b hits law u
  have red {e : ℝ} (h : min r (min s t) ≤ e) : SmallScale P e :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have reg := (tipwise_near hits (fun j => mem_closedBall.mp (hits j))
    (near (red ((min_le_right _ _).trans (min_le_left _ _))) valid).1).regular
  let rows : PatchRows := fun y x => roughOne (tipwisePath P p b y)
    ((p y).read P ν (WeightedC2.toForm u)) x
  let F := assemble valid hd (ν+2) rows
  have read (y) (x) (hx : x ∈ ball (p y).center δ) :
      (p y).read P (ν+2) F x = rows y x :=
    (rough_frame_of_drift valid hd law u).assemble_eq valid hd y x hx
  have bound : PatchBound P p ν α (δ/2) (4*M*‖u‖) F := by
    intro y j
    obtain ⟨size,osc⟩ := coeff (red (min_le_left _ _)) valid _ (hits (tipAt y)) y j
    have d1 : δ/2 ≤ 1 := lt.le.trans (le.trans (by norm_num))
    have est := (u.bound.localBound y _ lt).rough_image_box (m:=tipwisePath P p b y)
      (half_pos hd) d1 ha hb (fun x hx => reg y x (closedBall_subset_ball lt hx))
      j hm.le size osc
    apply est.of_eqOn
    intro x hx
    exact congrFun (read y x (closedBall_subset_ball lt hx)).symm j
  have tst := comp (red ((min_le_right _ _).trans (min_le_right _ _))) valid (by positivity) bound
  refine ⟨TestSource.ofBound tst,fun y x hx => (read y x hx).symm,?_⟩
  rw [mul_assoc C]
  exact TestSource.ofBound_norm_le tst

end Ricci5.Kummer.RealGeometry
