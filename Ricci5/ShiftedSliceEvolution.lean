import Ricci5.ShiftedSliceResidual
import Ricci5.SliceIntrinsicEvolution

/-! The fibre evolution on a fixed chart of a Ricci flow. Mixed
metric components may vary both spatially and temporally. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
open OrthogonalSlice (fibreRicci hessian)

def intrinsicRate (g : Space5 → MetricMatrix) (z : ℝ) (p : CoordinateSpace 4)
    (i j : Fin 4) :=
  let x := insertSlice z p
  let n := depth g
  (-2:ℝ)*fibreRicci (induced g z) p i j
    + (material g (S g) x i j - square g x i j)/n x^2
    + (trace (raised g x)/(2*n x^2)-advance g n x/n x^3)*S g x i j
    + 2*hessian (induced g z) (fun y => n (insertSlice z y)) p i j/n x

theorem actual_rate {g : Space5 → MetricMatrix} {z : ℝ} {p : CoordinateSpace 4}
    (r : RegularAt g (insertSlice z p)) (i j : Fin 4) :
    -2*ricci g (insertSlice z p) i.succ j.succ=intrinsicRate g z p i j := by
  rw [neg_mul,ricci_five r]
  unfold intrinsicRate
  ring

open Set
theorem evolution {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X] {T : ℝ}
    (F : ChartRicciFlow X T) (b : X) {t z : ℝ} {p : CoordinateSpace 4}
    (ht : t∈Ico 0 T) (hx : insertSlice z p∈(chartAt Space5 b).target) (i j : Fin 4) :
    HasDerivWithinAt (fun s => induced (F.metric b s) z p i j)
      (intrinsicRate (F.metric b t) z p i j) (Ico 0 T) t := by
  rw [← actual_rate (F.regular_spatial_chart b ht hx) i j]
  exact F.evolution b t ht _ hx i.succ j.succ

end Ricci5.LocalMetric.ShiftedSlice
