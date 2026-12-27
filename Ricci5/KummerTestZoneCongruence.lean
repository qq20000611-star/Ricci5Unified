import Ricci5.KummerCapReadAdmits

/-! # Moment congruence requires only the region actually sampled by the compact mask -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TestZone

open EguchiHanson EguchiHanson.PeriodForm MeasureTheory
open EguchiHanson.AngularForms.FrameJet
open Kummer
open Kummer.PeriodFrame (magnitude)
open ALE (Spin rad)
open Recenter VolumeRead
variable {v : Spin} {Q H : Slice} {x : Space4} {m : ℝ}

def sees (m : ℝ) : Set Space4 :=
  {x | x ∈ chart 0 ∧ rad m (x 0) ≤ 4*opening m}

theorem integral_eq (a : 0 < m) (k : EqOn Q H (sees m)) (w : Spin) :
    pull (Profile.first w) m Q = pull (Profile.first w) m H := by
  apply integral_congr_ae
  filter_upwards [ae_chart] with y h
  rw [value_first,value_first,integrand,integrand]
  by_cases j : rad m (coords y 0) ≤ 4*opening m
  · rw [CapTest.adapt,CapTest.adapt,k (show coords y ∈ sees m from ⟨h.1,j⟩)]
  rw [ExactCut.outer (opening_pos a) (lt_of_not_ge j),zero_mul,zero_mul,zero_mul]

theorem measure_eq (a : 0 < m) (k : EqOn Q H (sees m)) :
    Recenter.measure m Q = Recenter.measure m H := funext fun _ => integral_eq a k _

theorem pick_eq (a : 0 < magnitude v) (k : EqOn Q H (sees (magnitude v))) :
    pick v Q = pick v H := congrArg (Recenter.rotate v) (measure_eq a k)

theorem measure_zero (m : ℝ) : Recenter.measure m 0 = 0 := by
  funext i
  simp [Recenter.measure,pull,VolumeRead.value,VolumeRead.entry,CapTest.adapt,ALE.inBasis]

theorem pick_zero (v : Spin) : pick v 0 = 0 := by
  rw [pick,measure_zero,rotate_zero]

end Ricci5.TestZone
