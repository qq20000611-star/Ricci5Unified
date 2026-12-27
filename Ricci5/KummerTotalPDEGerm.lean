import Ricci5.ShiftedSliceBianchi

/-! # The coordinate equation depends only on metric values in the chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TotalPDE

open LocalMetric
variable {g h : Space5 → MetricMatrix} {x : Space5}

theorem ricci_germ (e : g =ᶠ[𝓝 x] h) (i j : Index5) :
    ricci g x i j = ricci h x i j :=
  Finset.sum_congr rfl fun a _ => ShiftedSlice.riemann_germ e a i a j

theorem chart_derivative {M : Type} [TopologicalSpace M] [ChartedSpace Space5 M]
    {T t : ℝ} (g : ChartRicciFlow M T) (p : M) (H : ℝ → Space5 → MetricMatrix)
    (e : ∀ s ∈ Ico 0 T, EqOn (H s) (g.metric p s) (chartAt Space5 p).target)
    (k : t ∈ Ico 0 T) (m : x ∈ (chartAt Space5 p).target) (i j : Index5) :
    HasDerivWithinAt (fun s => H s x i j) (-2 * ricci (H t) x i j) (Ico 0 T) t := by
  have d : H t =ᶠ[𝓝 x] g.metric p t :=
    ((chartAt Space5 p).open_target.eventually_mem m).mono fun _ h => e t k h
  rw [ricci_germ d]
  exact (g.evolution p t k x m i j).congr_of_mem
    (fun s h => congrArg (fun B : MetricMatrix => B i j) (e s h m)) k

end Ricci5.TotalPDE
