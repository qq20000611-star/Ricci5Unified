import Ricci5.KummerA5Stability

/-! # Choosing the nearby root without a choice of radius in its definition -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

open _root_.Classical in
/-- At late times every sufficiently small root window selects the same zero.
The default value is only relevant outside that regime. -/
def nearest (f : ℝ → ℝ) (x : ℝ) :=
  if h : ∃ z, f z = 0 ∧ ∀ y, f y = 0 → |z-x| ≤ |y-x| then h.choose else x

variable {p : Params} {b : Pattern} {c x d m M r : ℝ}

def track (e : Errors p b) (c x r : ℝ) := nearest (chartFn e c r) x
def crossing (e : Errors p b) (c x r : ℝ) := c + r*track e c x r

theorem RootWindow.nearest_spec {f : ℝ → ℝ} (a : RootWindow f x d m) (n : 0 < m) :
    nearest f x ∈ segment x d ∧ f (nearest f x) = 0 := by
  obtain ⟨z,i,e⟩ := a.root
  have h : ∃ z, f z = 0 ∧ ∀ y, f y = 0 → |z-x| ≤ |y-x| := by
    refine ⟨z,e,fun y g => ?_⟩
    by_cases s : |y-x| ≤ d
    · rw [a.unique n i (in_segment.mpr s) e g]
    exact (in_segment.mp i).trans (le_of_not_ge s)
  rw [nearest,dite_eq_left h]
  exact ⟨in_segment.mpr ((h.choose_spec.2 z e).trans (in_segment.mp i)),h.choose_spec.1⟩

theorem RootWindow.track_spec {e : Errors p b} (a : RootWindow (chartFn e c r) x d m)
    (n : 0 < m) : track e c x r ∈ segment x d ∧ chartFn e c r (track e c x r) = 0 ∧
      ∀ y ∈ segment x d, chartFn e c r y = 0 ↔ y = track e c x r := by
  obtain ⟨u,k⟩ := a.nearest_spec n
  exact ⟨u,k,fun y h => ⟨fun t => a.unique n h u t k,fun t => t.symm ▸ k⟩⟩

theorem track_close (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (M : ℝ) (l : 0 < d) :
    ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M →
      |track e c x r-x| < d ∧ chartFn e c r (track e c x r) = 0 := by
  obtain ⟨δ,m,k,_,n,h⟩ := stable_view a z M
  filter_upwards [h (min δ (d/2)) (by positivity) (min_le_left _ _)] with r f e i
  have w := (f e i).1.track_spec n
  exact ⟨(in_segment.mp w.1).trans_lt ((min_le_right _ _).trans_lt (by linarith)),w.2.1⟩

theorem track_tendsto (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (e : Errors p b) :
    Tendsto (track e c x) (𝓝[>] 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε d
  filter_upwards [track_close a z ‖e‖ d] with r h
  rw [Real.dist_eq]; exact (h e le_rfl).1

end Ricci5.Kummer.Terminal
