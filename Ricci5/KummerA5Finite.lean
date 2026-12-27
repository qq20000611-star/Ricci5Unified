import Ricci5.KummerA5Seed
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Backward uniqueness on the unrestricted finite Fourier class -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {U V : Chain}

/-- Only used for finite sums. The general inverse never evolves arbitrary data backwards. -/
structure AnalyticHeat (p : Params) (V : Chain) : Prop extends SmoothHeat p V where
  analytic : ∀ x, AnalyticOnNhd ℝ (fun t => V 0 (t,x)) univ

theorem AnalyticHeat.sub (a : AnalyticHeat p U) (d : AnalyticHeat p V) :
    AnalyticHeat p (U-V) :=
  ⟨a.toSmoothHeat.sub d.toSmoothHeat,fun x => (a.analytic x).sub (d.analytic x)⟩

theorem AnalyticHeat.trace_zero (a : AnalyticHeat p U) (e : ∀ x, U 0 (p.T,x) = 0) :
    U = 0 := by
  have k (j) (x : ℝ) : U j (p.T,x) = 0 := by
    rw [a.trace,show (fun x => U 0 (p.T,x)) = fun _ => 0 from funext e,iteratedDeriv_const]
    simp
  have t (x : ℝ) : (fun s => U 0 (s,x)) = fun _ => 0 := by
    apply (a.analytic x).eq_of_eventuallyEq analyticOnNhd_const (z₀:=p.T)
    apply analyticOrderAt_eq_top.mp
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a.analytic x _ (mem_univ p.T))]
    intro i _
    simpa only [iteratedDeriv_zero,zero_add,k,mul_zero] using congrFun (a.mixed 0 i x) p.T
  ext j ⟨s,x⟩
  rw [a.trace,show (fun x => U 0 (s,x)) = fun _ => 0 from funext (fun y => congrFun (t y) s),
    iteratedDeriv_const]
  simp

theorem AnalyticHeat.unique (a : AnalyticHeat p U) (d : AnalyticHeat p V)
    (e : ∀ x, U 0 (p.T,x) = V 0 (p.T,x)) : U = V :=
  sub_eq_zero.mp ((a.sub d).trace_zero fun x => sub_eq_zero.mpr (e x))

variable {ι : Type} [Fintype ι]

def finiteHeat (p : Params) (l : ι → ℕ) (θ v : ι → ℝ) :=
  combine (fun i => tone p (l i) (θ i)) v

theorem finite_analytic (p : Params) (l : ι → ℕ) (θ v : ι → ℝ) :
    AnalyticHeat p (finiteHeat p l θ v) := by
  refine ⟨SmoothHeat.sum (fun i => tone_smooth p (l i) (θ i)) v,fun x t _ => ?_⟩
  unfold finiteHeat
  simp only [combine_apply,tone,multiplier]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (((analyticAt_const.mul
    (analyticAt_id.sub analyticAt_const)).rexp'.mul analyticAt_const).mul analyticAt_const)

theorem finite_forward (p : Params) (l : ι → ℕ) (θ v : ι → ℝ) :
    Forward p (bundle p (finiteHeat p l θ v)) := by
  have h := finite_analytic p l θ v
  refine ⟨h.classical,?_,(h.continuous 0).continuousOn⟩
  intro t a x
  simp only [bundle,finiteHeat,combine_apply,tone_periodic p _ _ 0 t a x]

end Ricci5.Kummer.Terminal
