import Ricci5.KummerIntrinsicRaise

/-! # Tangential connection regularity without differentiating the shift twice in z -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

theorem recover (x : Space5) : insertSlice (x 0) (tailCov x) = x := by
  ext k
  cases k using Fin.cases <;> rfl

/-- Only the four-by-four block needs two derivatives across the slices.
For the shift, two derivatives on the individual fibre suffice. -/
structure Tangential (g : MetricField) (z : ℝ) (u : Space4) : Prop where
  hh : ∀ i j : Fin 4, ContDiffAt ℝ 2 (fun y => g y i.succ j.succ) (insertSlice z u)
  mixed : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun v => g (insertSlice z v) i.succ 0) u

theorem Tangential.fibre (b : Tangential g z u) (i : Fin 4) (k : Index5) :
    ContDiffAt ℝ 2 (fun v => g (insertSlice z v) i.succ k) u := by
  cases k using Fin.cases with
  | zero => exact b.mixed i
  | succ k => exact (b.hh i k).comp u (insertSlice_smooth z).contDiffAt

theorem Low.along (c : Low g h F (insertSlice z u)) (b : Tangential g z u)
    (i j : Fin 4) (k : Index5) :
    ContDiffAt ℝ 1 (fun v => partialDeriv (fun y => g y j.succ k) i.succ (insertSlice z v)) u := by
  have f := ((b.fibre j k).fderiv_right (m:=1) (by norm_num)).clm_apply
    (contDiffAt_const (c:=Pi.single i 1))
  apply f.congr_of_eventuallyEq
  filter_upwards [(insertSlice_smooth z).continuous.continuousAt.eventually c.near] with v e
  exact (partial_slice (e.diff j.succ k) i).symm

theorem Low.gamma (c : Low g h F (insertSlice z u)) (b : Tangential g z u)
    (i j : Fin 4) (l : Index5) :
    ContDiffAt ℝ 1 (fun v => christoffel g (insertSlice z v) l i.succ j.succ) u := by
  have w := inverse_entries c.one c.pos.det_pos.ne'
  have d := (insertSlice_smooth (d:=4) z).contDiffAt (x:=u)
  refine contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
    ((w l k).comp _ (d.of_le (by norm_num))).mul
      (((c.along b i j k).add (c.along b j i k)).sub ?_))
  exact (partial_contDiff (n:=2) (m:=1) (b.hh i j) (by decide) k).comp _
    (d.of_le (by norm_num))

end Ricci5.Intrinsic
