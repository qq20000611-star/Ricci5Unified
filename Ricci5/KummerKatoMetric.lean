import Ricci5.KummerKatoVanish

/-! # Metric compatibility of the matrix contraction and its variation -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

theorem adjoint (W A B L R : Mat4) (s : Wᵀ = -W) :
    contract (L + W*A - A*W) B + contract A (R + W*B - B*W) =
      contract L B + contract A R := by
  simp only [contract_trace,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,s,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm W,Matrix.mul_assoc]
  ring

theorem contract_diff (p : FD P x) (h : FD H x) :
    DifferentiableAt ℝ (fun y => contract (P y) (H y)) x :=
  DifferentiableAt.fun_sum fun i _ =>
    DifferentiableAt.fun_sum fun j _ => (p j i).mul (h j i)

theorem contract_rule (a : ℝ) (p : FD P x) (h : FD H x) (i : Fin 4) :
    dir a i (fun y => contract (P y) (H y)) x =
      contract (frameNabla a P i x) (H x) + contract (P x) (frameNabla a H i x) := by
  rw [frameNabla,frameNabla,adjoint _ _ _ _ _ (frame_skew _ _ _)]
  simp only [contract,colDot]
  rw [dir_sum a i (f:=fun j y => ∑ k, P y k j * H y k j)
    (fun j => DifferentiableAt.fun_sum fun k _ => (p k j).mul (h k j)),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dir_sum a i (f:=fun k y => P y k j * H y k j)
    (fun k => (p k j).mul (h k j)),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => dir_mul a i (p k j) (h k j)

theorem size_rule (a : ℝ) (h : FD H x) (i : Fin 4) :
    dir a i (sizeSq H) x = 2 * variation a H x i := by
  unfold sizeSq
  rw [contract_rule a h h,contract_flip (frameNabla _ _ _ _),← two_mul]
  rfl

end Ricci5.Kato
