import Ricci5.KummerBianchiHomothety
import Ricci5.KummerBianchiGerm
import Ricci5.FibreTraceDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A spatially constant homothety varying with the parameter contributes
only a multiple of the metric to its derivative. Metric compatibility
annihilates this term in both parts of the Bianchi operator. -/
noncomputable section
open Filter Topology Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder LocalMetric LocalMetric.ShiftedSlice

theorem bianchi_variable_scale {g T : SecondOrder.MetricField} {x : E}
    (reg : LocalMetric.RegularAt g x)
    (dt : ∀ i j, DifferentiableAt ℝ (fun z => T z i j) x)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    bianchi (fun z => c • g z) (fun z => d • g z + c • T z) x = bianchi g T x := by
  have dg (i j : I) : DifferentiableAt ℝ (fun z => g z i j) x :=
    (reg.smooth i j).differentiableAt (by norm_num)
  have nab (i j k : I) : nablaTensor g g x i j k = 0 := by
    rw [nablaTensor,metric_derivative reg,← lower_gamma reg.at_point j i k,
      ← lower_gamma reg.at_point k i j]
    have flip (l : I) : christoffel g x l i j * g x l k = g x k l * christoffel g x l i j := by
      rw [real_metric_symm reg.at_point l k,mul_comm]
    simp only [flip,mul_comm (christoffel g x _ i k),add_sub_cancel_right,sub_self]
  have self : bianchi g g x = 0 := by
    funext j
    rw [bianchi,trace_d reg dg]
    simp [fibreDiv,nab]
  let U : SecondOrder.MetricField := fun z => (-(d/c)) • g z
  have du (i j : I) : DifferentiableAt ℝ (fun z => U z i j) x :=
    (dg i j).const_mul (-(d/c))
  have hu : bianchi g U x = 0 := by
    rw [bianchi_scale_germ (h := g) (U := g) (c := -(d/c)) EventuallyEq.rfl EventuallyEq.rfl,
      self,smul_zero]
  have scale : c * -(d/c) = -d := by field_simp
  have eq : (fun z => d • g z + c • T z) = (fun z => c • (T-U) z) := by
    funext z
    dsimp only [U]
    rw [Pi.sub_apply,smul_sub,smul_smul,scale,neg_smul,sub_neg_eq_add,add_comm]
  rw [eq,SecondOrder.Change.bianchi_homothety _ _ _ hc]
  funext j
  rw [bianchi_sub reg dt du,hu,Pi.zero_apply,sub_zero]

end Ricci5.Kummer.RealGeometry
