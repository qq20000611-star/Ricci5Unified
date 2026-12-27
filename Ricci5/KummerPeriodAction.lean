import Ricci5.KummerPeriodCurvature
import Ricci5.EguchiHansonSymmetricTrace

/-! The action of a trace-free symmetric deformation on a parallel
positive two-form at the observation metric, Appendix B3. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

theorem pair_right (a b : Fin 3 → ℝ) : pair (rightQuaternion a) (rightQuaternion b)=
    2*(a ⬝ᵥ b) := by
  simp [pair,tensorPair,rightQuaternion,Fin.sum_univ_four,dotProduct,Fin.sum_univ_three,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  ring

set_option maxHeartbeats 1000000 in
theorem right_anti (a c : Fin 3 → ℝ) :
    rightQuaternion a*rightQuaternion c+rightQuaternion c*rightQuaternion a=
    (-pair (rightQuaternion a) (rightQuaternion c)) • (1:Mat4) := by
  rw [pair_right]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [rightQuaternion,Matrix.mul_apply,Fin.sum_univ_four,dotProduct,
    Fin.sum_univ_three,Matrix.one_apply,Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem action_J (a b c : Fin 3 → ℝ) :
    action (J (rightQuaternion a) (quaternionMatrix b)) (rightQuaternion c) =
      pair (rightQuaternion a) (rightQuaternion c) • quaternionMatrix b := by
  rw [action,symmetric,J,(negative_quaternion b).1,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc,right_commutes b c,← Matrix.mul_assoc,
    ← Matrix.mul_assoc (rightQuaternion c),← neg_add,← Matrix.add_mul,right_anti,
    Matrix.smul_mul,Matrix.one_mul,neg_smul,neg_neg]

theorem neg_sum {M : Fin 3 → Mat4} (m : ∀ i, NegativeForm (M i)) :
    NegativeForm (∑ i, M i) := by
  constructor
  · simp only [transpose_sum,fun i => (m i).1,Finset.sum_neg_distrib]
  · intro Z z
    have t := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = Finset.univ)
      (fun i _ => (m i).2 Z z)
    simp only [wedge,pair,tensorPair,Fin.sum_univ_three,Matrix.add_apply,mul_add,
      Finset.sum_add_distrib] at t ⊢
    linarith

theorem negative_scale {M : Mat4} (m : NegativeForm M) (r : ℝ) : NegativeForm (r • M) := by
  constructor
  · rw [transpose_smul,m.1,smul_neg]
  · intro Z z
    have t := m.2 Z z
    unfold pair at t ⊢
    rw [as_trace,transpose_smul,Matrix.mul_smul,trace_smul,smul_eq_mul]
    rw [as_trace] at t
    simp only [wedge,Matrix.smul_apply,smul_eq_mul] at t ⊢
    linear_combination r*t

theorem switches {S : Mat4} (s : Sᵀ=S) (t : trace S=0) (c : Fin 3 → ℝ) :
    NegativeForm (action S (rightQuaternion c)) := by
  obtain ⟨M,m,rfl⟩ := Link.traceFree_block s t
  rw [action,Matrix.sum_mul,transpose_sum,Matrix.mul_sum,← Finset.sum_add_distrib]
  apply neg_sum
  intro i
  obtain ⟨b,h⟩ := m i
  rw [h]
  change NegativeForm (action (rightQuaternion (Link.tensorAxis i) * quaternionMatrix b)
    (rightQuaternion c))
  have e := action_J (Link.tensorAxis i) b c
  rw [J,(negative_quaternion b).1,Matrix.mul_neg,action,transpose_neg,Matrix.neg_mul,
    Matrix.mul_neg,← neg_add,neg_eq_iff_eq_neg] at e
  rw [action,e,← _root_.neg_smul]
  exact negative_scale (negative_quaternion b) _

end Ricci5.PeriodMoments.PeriodForm
