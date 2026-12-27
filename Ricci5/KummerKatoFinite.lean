import Ricci5.KummerKatoYoung

/-! # Finite total divergence energy without square integrability of the tensor -/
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

theorem Static.work_far (p : Static H C) (m : y ∈ regularBox 1) (e : y ∉ far n) :
    energy H y ≤ work H n y := by
  have b : y.1 < unit n := lt_of_not_ge e
  have l : exhaust n y = 1 := cutoff_inner ((div_le_one (unit_pos _)).mpr b.le)
  rw [p.work_value m,l,edge_zero (Or.inl b)]
  linarith [energy_nn H y]

def bill (H : FrameJet.Field) (D : ℝ) (n : ℕ) (y : EulerShell) :=
  work H n y + D*shell n y

theorem Static.bill_int (p : Static H C) (D : ℝ) (n : ℕ) : Integrable (bill H D n) μ :=
  (p.work_int n).add ((shell_small n).1.const_mul D)

theorem Static.bill_cost (p : Static H C) (d : 0 ≤ D) (n : ℕ) :
    (∫ y, bill H D n y ∂μ) ≤ D * (81 * Real.pi^2) := by
  unfold bill
  rw [integral_add (p.work_int _) ((shell_small n).1.const_mul D),p.work_zero,
    zero_add,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (shell_small n).2 d

theorem Static.energy_int (p : Static H C) : Integrable (energy H) μ := by
  obtain ⟨M,_,h⟩ := exists_derivative_bound
  let D := 4*(M^2*C)
  have q : 0 ≤ D := mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) p.constant)
  apply (test_bound p.energy_meas (ae_of_all _ (energy_nn H)) (p.bill_int D) _ _
    (mul_nonneg q (by positivity)) (Eventually.of_forall (p.bill_cost q))).1
  · intro n
    filter_upwards [ae_box one_pos] with y m
    rw [Pi.zero_apply,bill,show D = 4*(M^2*C) from rfl, mul_assoc]
    exact (p.positive m n).trans (by gcongr; exact p.shell m h n)
  filter_upwards [ae_box one_pos] with y m
  filter_upwards [far_gone y] with n k
  exact (p.work_far m k).trans (le_add_of_nonneg_right (mul_nonneg q (shell_nonneg _ _)))

end Ricci5.Kato
