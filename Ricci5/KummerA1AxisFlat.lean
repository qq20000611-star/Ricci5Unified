import Ricci5.KummerA1Chart

/-! # The first derivatives of the metric vanish on the entire axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


structure AxisFlat (D : Set Y) (H : MF Ix) : Prop where
  value : ∀ z ∈ D, mat H (axis z) = 1
  grad : ∀ z ∈ D, ∀ i, mat (MX i H) (axis z) = 0

theorem AxisFlat.entry (h : AxisFlat D H) (e : z ∈ D) (i j : Ix) :
    H i j (axis z) = if i=j then 1 else 0 :=
  (congrArg (fun m => m i j) (h.value z e)).trans Matrix.one_apply

theorem AxisFlat.dx (h : AxisFlat D H) (e : z ∈ D) (k i j : Ix) :
    X k (H i j) (axis z) = 0 := congrArg (fun m => m i j) (h.grad z e k)

theorem Chart.flat (h : Chart S T R L a G Z A φ) (p : Fraction a) :
    AxisFlat (cyl S T L) (pulled G φ) := by
  refine ⟨fun _ e => h.toSeed.axis_metric e,fun z e i => ?_⟩
  cases i using Fin.cases with
  | zero =>
    apply Matrix.ext
    intro i j
    have v : EqOn (pulled G φ i j ∘ axis) (fun _ => (1 : Matrix Ix Ix ℝ) i j) (cyl S T L) :=
      fun _ q => congrArg (fun m => m i j) (h.toSeed.axis_metric q)
    exact (tangent_pd (d:=some 0) (Or.inl rfl)
      ((h.metric_reg p) i j).smooth v e).trans (by rw [pd_constant]; rfl)
  | succ l =>
    rw [pulled_deriv h.axes.ambient.toMetricData h.jet.map h.maps _ (axis_in e),
      h.toSeed.cov_zero e]
    simp

theorem AxisFlat.inverse (h : AxisFlat (cyl S T R) H)
    (g : MetricData (cyl S T R) a k H) : AxisFlat (cyl S T R) (mi H) := by
  refine ⟨fun _ e => ?_,fun _ e i => ?_⟩
  · rw [mat_mi,h.value _ e]; exact Matrix.inv_eq_left_inv (one_mul _)
  rw [MX,g.inv_deriv _ (axis_in e),show mat (MD (some i) H) _ = _ from h.grad _ e i]
  simp

end Ricci5.Kummer.AxisChart
