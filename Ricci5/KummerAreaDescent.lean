import Ricci5.KummerAreaSite
import Ricci5.KummerSiteTransition
import Ricci5.KummerSiteWeights
import Ricci5.KummerScaledChange
import Ricci5.KummerSiteCenter
import Ricci5.KummerMetricDrift
import Ricci5.KummerPatchRegular

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Descent at full weighted C² regularity, for every cut scale Q
having the same outer cutoff. The center at which to compare jets
is obtained directly from the real parametrization of the surface. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice

def areaRows (P Q : BackgroundScale) (p : Resolved → SchauderPatch) (ν : ℝ)
    (u : OneForm) : PatchRows :=
  fun y x => roughOne (areaMatrix P Q (p y)) ((p y).read P ν u) x

variable {P Q : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

set_option maxHeartbeats 1500000 in
theorem area_read_assembled (hs : Q.S = P.S) (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (reg : ∀ y, ∀ x ∈ ball (p y).center δ, LocalMetric.RegularAt (areaMatrix P Q (p y)) x)
    (w : WeightedC2 P p ν α δ) (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    (p y).read P (ν+2) (assemble valid hd (ν+2) (areaRows P Q p ν (WeightedC2.toForm w))) x =
      areaRows P Q p ν (WeightedC2.toForm w) y x := by
  obtain ⟨s⟩ := area_site hs (valid y) hx (reg y x hx).positive
  obtain ⟨a,ha,_⟩ := s.data.self_of_nhds
  let z := s.index.param a
  have hz : (p z).center ∈ ball (p z).center δ := mem_ball_self hd
  obtain ⟨t⟩ := area_site hs (valid z) hz (reg z _ hz).positive
  obtain ⟨b,hb,_⟩ := t.data.self_of_nhds
  have meet : t.index.param b = z :=
    center_site_eq (valid z) hd (site_read_point t b hb)
  obtain ⟨F,hit,sm,metric,read⟩ := site_transition s t a b ha hb meet
  have inside : F x ∈ ball (p z).center δ := by rw [hit]; exact hz
  have ry := (valid y).scale_pos
  have rz := (valid z).scale_pos
  have c := weighted_metric_transition ry rz (reg y x hx) (reg z _ inside) sm metric
  have e := weighted_read_transition ry rz read
  let v := WeightedC2.toForm w
  let rhs := assemble valid hd (ν+2) (areaRows P Q p ν v)
  have hv : ∀ j, ContDiffAt ℝ 2 (entries ((p z).read P ν v) j) (F x) :=
    contDiffAt_pi.mp (w.patch_regular z inside)
  have source := (e (ν+2) rhs).eq_of_nhds
  have target := weighted_rough (div_pos ry rz) c hv (e ν v)
  change (p y).read P (ν+2) rhs x = roughOne (areaMatrix P Q (p y)) ((p y).read P ν v) x
  rw [source,target]
  simp only [Pi.smul_apply,pullForm,hit,rhs,assemble_center,areaRows]

theorem area_frame (hs : Q.S = P.S) (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (reg : ∀ y, ∀ x ∈ ball (p y).center δ, LocalMetric.RegularAt (areaMatrix P Q (p y)) x)
    (w : WeightedC2 P p ν α δ) :
    FrameLaw P p (ν+2) δ (areaRows P Q p ν (WeightedC2.toForm w)) := by
  intro y x hx z T e
  rw [← area_read_assembled hs valid hd reg w y x hx,
    ← area_read_assembled hs valid hd reg w z _ (mem_ball_self hd),e]

theorem area_compatible {b : ℝ} (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (reg : ∀ y, ∀ x ∈ ball (p y).center δ, LocalMetric.RegularAt (areaPath P p b y) x) :
    DriftCompatible P p ν α δ (areaPath P p b) := by
  have ref (y) (x) (hx : x ∈ ball (p y).center δ) :
      LocalMetric.RegularAt (areaPath P p 1 y) x := by
    rw [areaPath_one]
    exact (valid y).regular (ball_subset_closedBall hx)
  intro w y x hx z T e
  have a := area_frame (capScaleChange_S P b) valid hd reg w y x hx z T e
  have d := area_frame (capScaleChange_S P 1) valid hd ref w y x hx z T e
  change roughOne (areaPath P p 1 y) _ x = T (roughOne (areaPath P p 1 z) _ (p z).center) at d
  rw [areaPath_one,areaPath_one] at d
  unfold driftRows
  rw [map_sub]
  exact congrArg₂ (· - ·) a d

end Ricci5.Kummer.RealGeometry
