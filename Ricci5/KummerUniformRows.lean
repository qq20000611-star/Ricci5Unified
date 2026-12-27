import Ricci5.KummerBallPointwiseLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Passing to a pointwise limit in each row retains the common value
bound and the equation on the same interior ball. The second-order
bound may depend on the row. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder
open ChartCompactness LocalMetric LocalMetric.ShiftedSlice

theorem OnBall.uniform_rows {o : E} {α : ℝ} {v f : ℕ → E → E} {g : ℕ → MetricField}
    {w z : ℕ → ℕ → E → E} {U R : ℝ} (ha : 0 < α) (hr : 0 < R)
    (rows : ∀ᶠ n in atTop, (∀ x ∈ closedBall o R, RegularAt (g n) x) ∧
      ∃ B, ∀ j, OnBall (w n j) o R α B ∧
        (∀ x ∈ closedBall o R, ‖w n j x‖ ≤ U) ∧
        ∀ x ∈ closedBall o R, roughOne (g n) (w n j) x = z n j x)
    (lim : ∀ n x, Tendsto (fun j => w n j x) atTop (𝓝 (v n x)))
    (rhs : ∀ n x, Tendsto (fun j => z n j x) atTop (𝓝 (f n x))) :
    ∀ᶠ n in atTop, (∃ B, OnBall (v n) o (R/2) α B) ∧
      (∀ x ∈ closedBall o (R/2), ‖v n x‖ ≤ U) ∧
      ∀ x ∈ closedBall o (R/2), roughOne (g n) (v n) x = f n x := by
  filter_upwards [rows] with n hn
  obtain ⟨reg,B,h⟩ := hn
  have eq (x : E) (hx : x ∈ ball o R) :
      Tendsto (fun j => roughOne (g n) (w n j) x) atTop (𝓝 (f n x)) :=
    (rhs n x).congr fun j => ((h j).2.2 x (ball_subset_closedBall hx)).symm
  obtain ⟨bound,sol⟩ := OnBall.pointwise_limit hr ha (fun j => (h j).1)
    (fun x hx => reg x (ball_subset_closedBall hx)) (fun x _ => lim n x) eq
  have sub : closedBall o (R/2) ⊆ ball o R := closedBall_subset_ball (half_lt_self hr)
  refine ⟨⟨B,bound _ (half_lt_self hr)⟩,?_,fun x hx => sol x (sub hx)⟩
  intro x hx
  exact le_of_tendsto (lim n x).norm
    (.of_forall fun j => (h j).2.1 x (ball_subset_closedBall (sub hx)))

end Ricci5.Kummer.Schauder.SecondOrder
