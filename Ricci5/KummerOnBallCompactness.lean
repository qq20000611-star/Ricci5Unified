import Ricci5.KummerOnBallTools

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local compactness with the original Hölder exponent and constant
retained in the limit. Only the value of the limit on the open ball
is determined. -/
noncomputable section
open Set Metric Filter Topology Function
namespace Ricci5.Kummer.Schauder.SecondOrder
open ChartCompactness

variable {o : E} {R α B : ℝ} {u : ℕ → E → E}

theorem OnBall.open_bounds (ha : 0 < α) (h : ∀ n, OnBall (u n) o R α B) :
    OpenC2Bounds (ball o R) u := by
  apply open_of_local ha
  intro x hx
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  exact ⟨s,B,hs,Eventually.of_forall fun n =>
    (h n).mono (sub.trans ball_subset_closedBall) le_rfl⟩

/-- Pointwise convergence of the Hessians preserves the two-point
estimate with the very same constant, without convergence in Hölder norm. -/
theorem OnBall.interior_limit {v : E → E} (h : ∀ n, OnBall (u n) o R α B)
    (lim : OpenC2Limit (ball o R) u v) {r : ℝ} (hr : r < R) : OnBall v o r α B := by
  have sub : closedBall o r ⊆ ball o R := closedBall_subset_ball hr
  have inc : closedBall o r ⊆ closedBall o R := sub.trans ball_subset_closedBall
  refine ⟨?_,fun x hx => lim.reg x (sub hx),?_,?_,?_⟩
  · intro x hx
    exact le_of_tendsto (lim.value.pointwise ⟨x,sub hx⟩).norm
      (.of_forall fun n => (h n).value x (inc hx))
  · intro x hx
    exact le_of_tendsto (lim.first.pointwise ⟨x,sub hx⟩).norm
      (.of_forall fun n => (h n).grad x (inc hx))
  · intro x hx
    exact le_of_tendsto (lim.second.pointwise ⟨x,sub hx⟩).norm
      (.of_forall fun n => (h n).second x (inc hx))
  · intro x hx y hy
    exact le_of_tendsto ((lim.second.pointwise ⟨x,sub hx⟩).dist
      (lim.second.pointwise ⟨y,sub hy⟩))
      (.of_forall fun n => (h n).osc x (inc hx) y (inc hy))

theorem OnBall.extract (hr : 0 < R) (ha : 0 < α) (h : ∀ n, OnBall (u n) o R α B) :
    ∃ (φ : ℕ → ℕ) (v : E → E), StrictMono φ ∧ OpenC2Limit (ball o R) (u ∘ φ) v ∧
      ∀ r : ℝ, r < R → OnBall v o r α B := by
  obtain ⟨φ,v,hm,lim⟩ := (OnBall.open_bounds ha h).extract isOpen_ball ⟨o,mem_ball_self hr⟩
  exact ⟨φ,v,hm,lim,fun _ lt => OnBall.interior_limit (u:=u ∘ φ) (fun n => h (φ n)) lim lt⟩

end Ricci5.Kummer.Schauder.SecondOrder
