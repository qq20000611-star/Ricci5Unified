import Ricci5.KummerBoltScalarDense

/-! # Ricci flatness on the entire affine bundle chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltScalar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.Residual EguchiHanson EguchiHanson.AngularForms
open BoltFrame (encode spherical)
open Spatial (standard)
variable {x y z p : Space4} {q : C2} {d : Bool} {V : ALE.Spin}
    {a t r u : ℝ} {ι : Type*} [Fintype ι] {b : Frame Space4 ι}

variable [FlatShape] (h : Mark.Band V) (l : PeriodFrame.magnitude V = (1:ℝ)^2)
include h l

theorem at_sphere (a : x ∈ chart 1) (b : Frame Space4 ι) (d : Bool) (y z : Space4) :
    ricci b (spatial (BoltFrame.metric V) (spherical d 1 x))
      (BoltFrame.sharp V (spherical d 1 x)) y z = 0 := by
  let c := BoltFrame.relabel one_pos a l d
  obtain ⟨y,rfl⟩ := c.J.surjective y
  obtain ⟨z,rfl⟩ := c.J.surjective z
  have k := (BoltFrame.metric_jet one_pos a h l d).ricci
    (BoltFrame.metric_regular h _).metric (Spatial.regular_EH one_pos a).metric b y z
  exact k.symm.trans (Spatial.flat one_pos a b y z)

omit l in
theorem jet : ContDiff ℝ ∞ (spatial (BoltFrame.metric V)) := by
  have a := BoltFrame.metric_smooth h
  have c : ContDiff ℝ ∞ (fderiv ℝ (BoltFrame.metric V)) := a.fderiv_right (by simp)
  exact a.prodMk (c.prodMk (c.fderiv_right (by simp)))

theorem flat (b : Frame Space4 ι) (p y z : Space4) :
    ricci b (spatial (BoltFrame.metric V) p) (BoltFrame.sharp V p) y z = 0 := by
  have q : Continuous (fun p => ricci b (spatial (BoltFrame.metric V) p)
      (BoltFrame.sharp V p) y z) :=
    (smooth_ricci b (jet h) (BoltFrame.sharp_smooth h) contDiff_const contDiff_const).continuous
  exact determine (isClosed_eq q (continuous_const (y:=(0:ℝ))))
    (fun _ m => at_sphere h l m b false y z) p

end Ricci5.BoltScalar
