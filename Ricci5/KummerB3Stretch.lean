import Ricci5.KummerB3ConstantGraph

/-! # Stretch the first two directions and contract the last two -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator
open Graph
namespace TwoForms.Example

def strain : Mat :=
  !![1,0,0,0;
     0,1,0,0;
     0,0,-1,0;
     0,0,0,-1]

theorem direction : Direction (fun _ : Unit => strain) :=
  ⟨fun _ => by ext i j; fin_cases i <;> fin_cases j <;> simp [strain],
    measurable_const,‖strain‖,fun _ => le_rfl⟩

theorem slots_first :
    (strain.trace/2) • unpack (pos 0) - action strain (unpack (pos 0)) =
      (-2:ℝ) • unpack (neg 0) := by
  ext i j
  simp only [action,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply,
    transpose_apply,smul_eq_mul,Matrix.trace,diag_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [strain,pos,neg,unpack] <;> ring

def curve : MetricPath F := (direction.realize μ).choose

theorem on_line : curve.g = fun t _ => 1 + t • strain :=
  (direction.realize μ).choose_spec.1

theorem tangent : curve.U 0 = fun _ => strain := (direction.realize μ).choose_spec.2.1

theorem rate : deriv curve.G 0 (e 0) = (-2:ℝ) • k 0 := by
  apply F.ext_ae
  refine (curve.first _).trans (EventuallyEq.trans (Eventually.of_forall fun ⟨⟩ => ?_)
    (F.smul (-2) (k 0)).symm)
  dsimp only
  rw [tangent,e,k,values,values]
  exact slots_first

end TwoForms.Example
end Ricci5.Kummer.Projection.Tensor

