import Ricci5.KummerMotionAdvect

/-! # Inhomogeneous transformation law for the trace of Christoffel symbols -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

variable {P : Space5 → Space5} {a b : MetricField}

theorem push_metric (h : MetricChangeAt a b P x) :
    jac P x * (a x)⁻¹ * (jac P x)ᵀ = (b (P x))⁻¹ := by
  rw [h.metric.self_of_nhds]
  exact inverse_metric_push _ _ h.jac_unit

theorem trace_lift (h : MetricChangeAt a b P x) (l : Index5) :
    (∑ i, ∑ j, (a x)⁻¹ i j * (pulledConnection P b i x * jac P x) l j) =
      W b (P x) l := by
  rw [W,←push_metric h]
  simp only [pulledConnection,Matrix.mul_apply,along_apply,connectionMatrix,
    transpose_apply,Finset.sum_mul,Finset.mul_sum]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_comm).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    by rw [christoffel_symm h.target l m k]; ring

theorem trace_down (h : MetricChangeAt a b P x) (l : Index5) :
    (∑ i, ∑ j, (a x)⁻¹ i j * (jac P x * connectionMatrix a i x) l j) =
      drift a (fun y => P y l) x := by
  simp only [connectionMatrix,Matrix.mul_apply,drift,W,Finset.sum_mul,Finset.mul_sum,jac]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [christoffel_symm h.source k i j]; ring

theorem trace_rule (h : MetricChangeAt a b P x) (l : Index5) :
    lap a (fun y => P y l) x - drift a (fun y => P y l) x = -W b (P x) l := by
  rw [←trace_down h]
  simp only [h.connection,frameDerivative,Matrix.add_apply,mul_add,Finset.sum_add_distrib,
    trace_lift h]
  change lap a (fun y => P y l) x - (lap a (fun y => P y l) x + W b (P x) l) = _
  ring

end Ricci5.Motion
