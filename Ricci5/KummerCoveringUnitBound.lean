import Ricci5.KummerCoveringUnitRate

/-! # The radial lower bound across the whole exceptional sphere -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.Residual EguchiHanson EguchiHanson.AngularForms
open BoltFrame (encode spherical)
open CovariantScalar
open EguchiHanson.AngularForms.FrameJet
open Spatial (G B)
variable {x y z p : Space4} {q : C2} {d : Bool} {V : ALE.Spin}
    {ι : Type*} [Fintype ι] {b : Frame Space4 ι}

def heightUnit := Barrier.radius 1 ∘ encode.symm

variable [FlatShape]

theorem heightUnit_smooth : ContDiff ℝ 2 heightUnit :=
  (Barrier.radius_smooth one_pos).comp encode.symm.contDiff

theorem heightUnit_euler (m : x ∈ chart 1) :
    heightUnit (spherical false 1 x) = x 0 := by
  have u : 0 < x 0 := zero_lt_one.trans m.1
  have e := Barrier.radius_fourth one_pos (encode.symm (spherical false 1 x))
  change heightUnit (spherical false 1 x)^4 = (1:ℝ)^4 + BoltScalar.roof _ at e
  rw [BoltScalar.radius m] at e
  apply (pow_left_inj₀ (show 0 ≤ heightUnit _ from (Barrier.radius_pos one_pos _).le) u.le
    (by decide : 4 ≠ 0)).mp
  rw [e,Kato.radial,BoltScalar.quartic]
  ring

theorem lower_unit (h : Mark.Band V) (l : PeriodFrame.magnitude V = (1:ℝ)^2)
    (b : Frame Space4 ι) (x : Space4) :
    3 / heightUnit x ≤ lap b (BoltFrame.metric V) (BoltFrame.sharp V) heightUnit x := by
  have e := CovariantScalar.continuous b (BoltFrame.metric_regular h) heightUnit_smooth
  have a : Continuous (fun x => 3 / heightUnit x) :=
    continuous_const.div heightUnit_smooth.continuous (fun x => (Barrier.radius_pos one_pos _).ne')
  refine BoltScalar.determine (isClosed_le a e) ?_ x
  intro y m
  have p := transport b ((BoltFrame.spherical_smooth one_pos m false).of_le (by simp))
    heightUnit_smooth.contDiffAt (BoltFrame.metric_regular h _) (Spatial.regular_EH one_pos m)
    (BoltFrame.metric_jet one_pos m h l false) rfl rfl
  have q : heightUnit ∘ spherical false 1 =ᶠ[𝓝 y] Kato.radial id :=
    ((isOpen_chart _).eventually_mem m).mono fun _ z => heightUnit_euler z
  rw [CovariantScalar.congr _ _ _ q] at p
  change 3 / heightUnit (spherical false 1 y) ≤ _
  rw [heightUnit_euler m]
  exact (rate_unit b m).trans_eq p

end Ricci5.Covering
