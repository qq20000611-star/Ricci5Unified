import Ricci5.KummerBoltColumnsFrame

/-! # Joint continuity and a dimension-explicit norm estimate -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltColumns

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open scoped Quaternion RealInnerProductSpace
open Matrix
open scoped Matrix.Norms.Elementwise
variable {ψ r : ℝ} {x y : Space4} {z : EulerShell} {v : OpenChart} {A : Mat4}

theorem transition_cont : Continuous transition := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [transition] <;> fun_prop

theorem read_cont : Continuous read := by
  unfold read
  fun_prop

theorem pack_cont : Continuous (fun w : ℝ × Mat4 => pack w.1 w.2) := by
  have l := transition_cont.comp (continuous_fst : Continuous (Prod.fst : ℝ × Mat4 → ℝ))
  exact read_cont.comp ((l.mul continuous_snd).mul l)

theorem norm_sq (ψ : ℝ) (A : Mat4) :
    ‖pack ψ A‖^2 = ∑ i, ∑ j, A j i * A j i := by
  rw [←real_inner_self_eq_norm_sq,←adapted_inner ψ,unpack]
  rfl

theorem norm_le (ψ : ℝ) (a : 0 ≤ r) (h : ∀ i j, |A i j| ≤ r) :
    ‖pack ψ A‖ ≤ 4*r := by
  have l : ‖pack ψ A‖^2 ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, r^2 := by
    rw [norm_sq]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [←sq,←sq_abs]
    gcongr
    exact h _ _
  simp at l
  nlinarith [norm_nonneg (pack ψ A)]

end Ricci5.BoltColumns
