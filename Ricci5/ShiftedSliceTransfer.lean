import Ricci5.ShiftedSliceTT

/-! Transport a germ of trace-free family data to an ambient germ of
the strain. Pointwise data at a single parameter are not enough. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric)
variable {V : GaugeFamily d m} {K : TensorFamily d m}

variable {M : MetricFamily d m}
variable {F : ℝ → CoordinateSpace (d+1) → CoordinateMatrix (d+1)}
  {χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
  {dt : CoordinateMatrix (d+1)} {s : Set ℝ}

theorem insert_tail (x : CoordinateSpace (d+1)) :
    insertSlice (x 0) (tailCov x)=x := by
  funext i
  cases i using Fin.cases <;> rfl

theorem tail_insert (z : ℝ) (y : CoordinateSpace d) :
    tailCov (insertSlice z y) = y := rfl

theorem coordLine_cont (u : CoordinateSpace 2) (a : Fin 2) :
    Continuous (coordLine u a) := by unfold coordLine; fun_prop

theorem tail_cont : Continuous (tailCov (d:=d)) :=
  continuous_pi fun i => continuous_apply i.succ

def TraceFreeNear (M : MetricFamily d m) (V : GaugeFamily d m)
    (p : CoordinateSpace m) (q : CoordinateSpace d) :=
  ∀ᶠ w in 𝓝 (p,q), ∀ A, fibreTrace (M w.1) (modes M V A w.1) w.2=0

theorem TraceFreeNear.on_slice (a : TraceFreeNear M V (P u) q) (A : Fin m) :
    ∀ᶠ y in 𝓝 q, fibreTrace (M (P u)) (modes M V A (P u)) y=0 := by
  have c : ContinuousAt (fun y => (P u,y)) q := by fun_prop
  exact (c.eventually a).mono fun _ b => b A

theorem Marked.trace_zero (H : Marked F M V P u q)
    (e : TraceFreeNear M V (P u) q) :
    ∀ᶠ x in 𝓝 (insertSlice (u 0) q), Matrix.trace (raised (F (u 1)) x)=0 := by
  let w := fun x : CoordinateSpace (d+1) => (coordLine u 0 (x 0),tailCov x)
  have cont : Continuous w :=
    ((coordLine_cont u 0).comp (continuous_apply 0)).prodMk tail_cont
  have b : w (insertSlice (u 0) q)=(u,q) :=
    Prod.ext (coordLine_center u 0) rfl
  have c : Tendsto w (𝓝 (insertSlice (u 0) q)) (𝓝 (u,q)) := by
    rw [← b]
    exact cont.continuousAt
  have t : ContinuousAt (fun y : CoordinateSpace 2 × CoordinateSpace d => (P y.1,y.2)) (u,q) :=
    (H.point.phase.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  have a : ∀ᶠ y in 𝓝 (u,q), ∀ A, fibreTrace (M (P y.1)) (modes M V A (P y.1)) y.2=0 :=
    t.eventually e
  have m : ∀ᶠ y in 𝓝 (u,q), Marked F M V P y.1 y.2 := eventually_eventually_nhds.mpr H
  filter_upwards [c.eventually m,c.eventually a] with x k l
  have r := k.trace
  simp only [l,mul_zero,Finset.sum_const_zero] at r
  change Matrix.trace (raised (F (coordLine u 0 (x 0) 1))
    (insertSlice (coordLine u 0 (x 0) 0) (tailCov x)))=0 at r
  rw [coordLine_other u (show (1 : Fin 2)≠0 by decide),coordLine_eq,insert_tail] at r
  exact r

theorem Marked.div_zero (H : Marked F M V P u q)
    (r : ∀ A i j, DifferentiableAt ℝ (fun y => modes M V A (P u) y i j) q)
    (t : TraceFreeNear M V (P u) q)
    (b : ∀ A j, bianchi (M (P u)) (modes M V A (P u)) q j=0) (j : Fin d) :
    divS (F (u 1)) (u 0) q j=0 := by
  rw [H.div r]
  exact Finset.sum_eq_zero fun A _ => by
    rw [div_zero_of_gauge (t.on_slice A) j (b A j),zero_mul]

end Ricci5.LocalMetric.ShiftedSlice
