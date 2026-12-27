import Ricci5.KummerFluidTrace
import Ricci5.KummerRelabelDual
import Ricci5.KummerScalarFlowEvolution

/-! # Identification of the energy in an ordinary five-dimensional metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer.Residual (Form Jet Sharp spatial Frame Pullback Regular ricci ricciForm)
open Kummer.AxisHeat (Ix)
open Canvas (Room frame recenter)
open BaseMetric (tangent)
open LocalMetric Matrix
variable {g h : MetricField} {φ : Space5 → Space5} {x : Space5} {p : Room} {o : ℝ}

def inverse (M : MetricMatrix) := Relabel.sharp tangent (Spatial.sharp M)

theorem inverse_entry (M : MetricMatrix) (k i : Ix) :
    frame.l k (inverse M (frame.l i)) = M⁻¹ k i := by
  change tangent (tangent.symm (Spatial.sharp M (Relabel.dual tangent (frame.l i)))) k = _
  rw [tangent.apply_symm_apply,Spatial.sharp_apply]
  have e (j : Ix) : Relabel.dual tangent (frame.l i) (Spatial.unit j) =
      if i = j then (1:ℝ) else 0 := by
    change tangent (tangent.symm (Spatial.unit j)) i = _
    rw [tangent.apply_symm_apply]
    simp [Spatial.unit,Pi.single_apply]
  simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem metric (d : RegularAt g (tangent p)) :
    (spatial (field g) p).Metric (inverse (g (tangent p))) := by
  have r := Spatial.regular d.smooth d.positive
  exact Relabel.metric (Relabel.carries r.smooth) r.metric

theorem energy_target (d : RegularAt g (tangent p)) :
    norm frame (spatial (field g) p) (inverse (g (tangent p))) =
      ScalarFlow.energy g (tangent p) := by
  have r := Spatial.regular d.smooth d.positive
  have b := Relabel.carries (A:=tangent) r.smooth
  apply contraction _ _ _ _ (real_metric_symm d.at_point.inv) (inverse_entry _)
  intro l k
  change ricci frame _ _ (frame.e k) (frame.e l) = _
  unfold field
  rw [Relabel.contraction b r.metric (metric d),
    Kummer.Residual.Green.ric_same _ (Spatial.standard 5)]
  have e (i : Ix) : tangent (frame.e i) = Spatial.unit i := tangent.apply_symm_apply _
  rw [e,e]
  exact Spatial.ricci_eq (d.near.mono fun _ m => Spatial.regular m.smooth m.positive) l k

end Ricci5.Fluid
