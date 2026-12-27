import Ricci5.KummerMarkTurns

/-! # Joint smoothness in position and in all three graph parameters -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

namespace Band
variable (h : Band v)
include h

theorem forward (x : C2) :
    ContDiffAt ℝ ∞ (fun y : Spin × C2 => go y.1 y.2) (v,x) := by
  have f := turn_smoothAt (a:=fun y : Spin × C2 => scale y.1) (x:=fun y => quat y.2) (h.smooth.comp (v,x) (f:=Prod.fst) contDiffAt_fst) h.scale_pos
    (q:=fun y => lift y.1) ((lift_smoothAt h.1).comp (v,x) (f:=Prod.fst) contDiffAt_fst)
    (quat.contDiff.contDiffAt.comp (v,x) (f:=Prod.snd) contDiffAt_snd) h.unit h.lower
  exact quat.symm.contDiff.contDiffAt.comp _ f

theorem reverse (x : C2) :
    ContDiffAt ℝ ∞ (fun y : Spin × C2 => back y.1 y.2) (v,x) := by
  have u := (lift_smoothAt h.1).comp (v,x) (f:=Prod.fst) contDiffAt_fst
  have f := turn_smoothAt (a:=fun y : Spin × C2 => scale y.1) (x:=fun y => quat y.2) (h.smooth.comp (v,x) (f:=Prod.fst) contDiffAt_fst) h.scale_pos
    (q:=fun y => star (lift y.1)) (ALE.conjugate.contDiff.contDiffAt.comp (v,x) (f:=fun y : Spin × C2 => lift y.1) u)
    (quat.contDiff.contDiffAt.comp (v,x) (f:=Prod.snd) contDiffAt_snd) h.star_unit h.star_lower
  exact quat.symm.contDiff.contDiffAt.comp _ f

theorem go_smooth : ContDiff ℝ ∞ (go v) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (h.forward x).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem back_smooth : ContDiff ℝ ∞ (back v) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (h.reverse x).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem phase (x : C2) : ContDiffAt ℝ ∞ (fun v => go v x) v :=
  (h.forward x).comp v (f:=fun p => (p,x)) (contDiffAt_id.prodMk contDiffAt_const)

theorem unphase (x : C2) : ContDiffAt ℝ ∞ (fun v => back v x) v :=
  (h.reverse x).comp v (f:=fun p => (p,x)) (contDiffAt_id.prodMk contDiffAt_const)

end Band

end Ricci5.Mark
