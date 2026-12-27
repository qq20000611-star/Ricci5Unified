import Ricci5.KummerOnBallEquation
import Ricci5.FibreRoughDifference

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniqueness of the pointwise limit lets different balls use different
extracting subsequences while describing the same underlying one-form. -/
noncomputable section
open Set Metric Filter Topology Function
namespace Ricci5.Kummer.Schauder.SecondOrder
open ChartCompactness LocalMetric LocalMetric.ShiftedSlice

variable {o : E} {R α B : ℝ} {u : ℕ → E → E} {g : MetricField} {f v w : E → E}

private theorem local_rough {x : E} (he : v =ᶠ[𝓝 x] w) :
    roughOne g v x = roughOne g w x := by
  have h : gradOne g v =ᶠ[𝓝 x] gradOne g w := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    ext i j
    have e : (fun z => v z j) =ᶠ[𝓝 y] (fun z => w z j) :=
      hy.mono fun _ h => congrFun h j
    simp only [gradOne,connOne,partialDeriv,e.fderiv_eq,hy.self_of_nhds]
  funext j
  simp only [roughOne,nabla_local_congr h]

private theorem transfer_ball (eq : EqOn v w (ball o R)) {r : ℝ} (hr : r < R)
    (h : OnBall w o r α B) : OnBall v o r α B := by
  have e (x : E) (hx : x ∈ closedBall o r) : v =ᶠ[𝓝 x] w :=
    eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (closedBall_subset_ball hr hx))
  refine ⟨fun x hx => ?_,fun x hx => (h.reg x hx).congr_of_eventuallyEq (e x hx),
    fun x hx => ?_,fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [(e x hx).self_of_nhds]
    exact h.value x hx
  · rw [(e x hx).fderiv_eq]
    exact h.grad x hx
  · rw [((e x hx).fderiv).fderiv_eq]
    exact h.second x hx
  · rw [((e x hx).fderiv).fderiv_eq,((e y hy).fderiv).fderiv_eq]
    exact h.osc x hx y hy

theorem OnBall.pointwise_limit (hr : 0 < R) (ha : 0 < α) (h : ∀ n, OnBall (u n) o R α B)
    (reg : ∀ x ∈ ball o R, RegularAt g x)
    (lim : ∀ x ∈ ball o R, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (rhs : ∀ x ∈ ball o R, Tendsto (fun n => roughOne g (u n) x) atTop (𝓝 (f x))) :
    (∀ r : ℝ, r < R → OnBall v o r α B) ∧ ∀ x ∈ ball o R, roughOne g v x = f x := by
  obtain ⟨φ,w,hm,hc,hb,H⟩ := OnBall.solve_limit hr ha h reg rhs
  have eq : EqOn v w (ball o R) := fun x hx =>
    tendsto_nhds_unique ((lim x hx).comp hm.tendsto_atTop) (hc.value.pointwise ⟨x,hx⟩)
  exact ⟨fun r hlt => transfer_ball eq hlt (hb r hlt),
    fun x hx => (local_rough (eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))).trans (H x hx)⟩

end Ricci5.Kummer.Schauder.SecondOrder
