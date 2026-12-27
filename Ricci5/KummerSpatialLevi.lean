import Ricci5.KummerSpatialFields

/-! # Differentiation of the Levi-Civita connection on Banach-space coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {G H : X → Form X} {B : X → Sharp X} {p : X}

theorem reg_sharp (m : Regular G B p) : ContDiffAt ℝ 2 B p := by
  apply (((m.dual.self_of_nhds.smooth 2).comp p m.smooth)).congr_of_eventuallyEq
  exact m.dual.mono fun _ a => a.inverse.symm

theorem reg_lc (m : Regular G B p) : ContDiffAt ℝ 1 (lc G B) p := by
  have a : ContDiffAt ℝ 1 B p := (reg_sharp m).of_le (by norm_num)
  have d : ContDiffAt ℝ 1 (fderiv ℝ G) p := m.smooth.fderiv_right (by norm_num)
  apply Mark.linear_smooth
  intro x
  apply Mark.linear_smooth
  intro y
  exact a.clm_apply (((koszulL.contDiff.contDiffAt.comp _ d).clm_apply
    (contDiffAt_const (c:=x))).clm_apply (contDiffAt_const (c:=y)))

theorem reg_deriv (m : Regular G B p) (x y z : X) :
    fderiv ℝ (fun p => lc G B p y z) p x = dc (B p) (spatial G p) x y z := by
  have a := ((reg_lc m).clm_apply (contDiffAt_const (c:=y))).clm_apply (contDiffAt_const (c:=z))
  exact (line (a.differentiableAt one_ne_zero) x).unique (evald (m.connection x y) z)

end Ricci5.Spatial
