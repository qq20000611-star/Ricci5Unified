import Ricci5.KummerProductAtlasPull

/-! # Joint smooth dependence of the tensor action -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x : V} {L : V → End} {M : V → Fibre}

theorem assign_smooth (l : ContDiffAt ℝ ∞ L x) (m : ContDiffAt ℝ ∞ M x) (c : J) :
    ContDiffAt ℝ ∞ (fun z => assign (L z) (M z) c) x := by
  change ContDiffAt ℝ ∞ (fun z => value (M z) (L z (e c.val.1)) (L z (e c.val.2))) x
  simp only [value_sum]
  have a (i j : Ix) : ContDiffAt ℝ ∞ (fun z => L z (e i) j) x :=
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.contDiffAt.comp x
      (l.clm_apply (contDiffAt_const (c := e i)))
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (a _ _).mul (((ContinuousLinearMap.proj (key i j) : Fibre →L[ℝ] ℝ).contDiff.contDiffAt.comp x m).mul (a _ _))

end Ricci5.ProductAtlas
