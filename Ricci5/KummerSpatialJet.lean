import Ricci5.KummerSpatialHolder
import Ricci5.KummerRoughDifferenceBox
import Ricci5.KummerTargetLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Two different bounds on a translated quotient. Finiteness of the
second-order norm can cost the inverse step. Its value bound does not. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice Spatial
variable {o v : E} {u : E → E} {R s α B t : ℝ}

theorem fullJet_inc (h : ContDiffAt ℝ 2 u o) (ht : ContDiffAt ℝ 2 u (o + t • v)) :
    fullJet (inc u v t) o = inc (fullJet u) v t o := by
  unfold fullJet
  rw [inc_second h ht, inc_derivative (h.differentiableAt (by norm_num))
    (ht.differentiableAt (by norm_num))]
  rfl

theorem OnBall.spatial_translate (h : OnBall u o R α B) {w : E}
    (inside : ∀ x ∈ closedBall o s, x + w ∈ closedBall o R) :
    OnBall (fun x => u (x+w)) o s α B := by
  have first : fderiv ℝ (fun x => u (x+w)) = fun x => fderiv ℝ u (x+w) := by
    funext x
    exact fderiv_comp_add_right _
  have second : fderiv ℝ (fun x => fderiv ℝ u (x+w)) =
      fun x => fderiv ℝ (fderiv ℝ u) (x+w) := by
    funext x
    exact fderiv_comp_add_right _
  refine ⟨fun x hx => h.value _ (inside x hx),?_,?_,?_,?_⟩
  · intro x hx
    exact (h.reg _ (inside x hx)).comp x (contDiffAt_id.add contDiffAt_const)
  · intro x hx
    rw [first]
    exact h.grad _ (inside x hx)
  · intro x hx
    rw [first,second]
    exact h.second _ (inside x hx)
  · intro x hx y hy
    rw [first,second]
    simpa only [dist_add_right] using h.osc _ (inside x hx) _ (inside y hy)

theorem OnBall.inc_finite (h : OnBall u o R α B) (hv : ‖v‖ ≤ 1) (ht : |t| ≤ R-s) :
    OnBall (inc u v t) o s α (|t⁻¹| * (B+B)) := by
  have sub : s ≤ R := by linarith [abs_nonneg t]
  have shift := h.spatial_translate (s:=s) (w:=t • v) (fun _ hx => shifted_mem hv ht hx)
  exact (shift.sub (h.mono (closedBall_subset_closedBall sub) le_rfl)).smul t⁻¹

theorem OnBall.inc_value (h : OnBall u o R α B) (hR : 0 < R)
    (hv : ‖v‖ ≤ 1) (ht : |t| ≤ R-s) (ne : t ≠ 0) :
    ∀ x ∈ closedBall o s, ‖inc u v t x‖ ≤ B := by
  have nn := (norm_nonneg _).trans (h.value o (mem_closedBall_self hR.le))
  exact fun _ hx => inc_bound (fun x h' => (h.reg x h').differentiableAt (by norm_num))
    h.grad nn hv ht ne hx

theorem OnBall.inc_limit (ha : 0 < α) (diff : ∀ x ∈ ball o R, DifferentiableAt ℝ u x)
    (N : ℕ) (b : ∀ n : ℕ, OnBall (inc u v (↑(n+N) : ℝ)⁻¹) o R α B) (hs : s < R) :
    OnBall (fun x => fderiv ℝ u x v) o s α B := by
  refine OnBall.filter_limit (l:=atTop) le_rfl ha b ?_ hs
  intro x hx
  exact (inc_tendsto (diff x hx) v).comp (tendsto_add_atTop_nat N)

end Ricci5.Kummer.Schauder.SecondOrder
