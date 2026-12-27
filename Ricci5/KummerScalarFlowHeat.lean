import Ricci5.KummerScalarFlowEvolution
import Ricci5.KummerMotionVelocity

/-! # Evolution in harmonic spacetime coordinates without gauge terms -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.ScalarFlow

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g f h : MetricField} {x : Space5} {i j k l a b : Index5}

open Motion
open LocalMetric.ShiftedSlice.Bochner
variable {u v : Family} {z y : Z} {t : ℝ}

theorem fixed {F : Motion.Map} (e : sl F t = id) (u : Family) : pull F u t = u t := by
  funext x
  change (jac (sl F t) x)ᵀ * u t (sl F t x) * jac (sl F t) x = _
  rw [e,jac_id,transpose_one,one_mul,mul_one]
  rfl

theorem natural {F G : Motion.Map} (e : Pair F G)
    (r : ∀ᶠ y in 𝓝 (move F z), Gauged u y) :
    curvature (pull F u) z = curvature u (move F z) := by
  have v := Gauged.regular r
  have d : ContDiffAt ℝ 3 (sl F z.1) z.2 :=
    (sl_smooth (z:=z) e.direct.contDiffAt).of_le (by simp)
  exact (Intrinsic.pull_change (P:=sl F z.1) (h:=u z.1) d v (e.basis z)).scalar

theorem heat (r : ∀ᶠ y in 𝓝 z, Gauged u y) :
    clock (curvature u) z = HeatGauge.lap (u z.1) (scalar (u z.1)) z.2 +
      2 * energy (u z.1) z.2 := by
  have h : ∀ᶠ y in 𝓝 z, Smooth u y := r.mono fun _ a => ⟨a.positive,a.smooth⟩
  obtain ⟨F,G,e,b,w⟩ := centered r (h.mono fun _ a => a.inv)
  have p : move F z = z := Prod.ext rfl (congrFun b z.2)
  have q : F z = z.2 := congrFun b z.2
  have d : DifferentiableAt ℝ (curvature u) (move F z) := by
    rw [p]
    exact h.self_of_nhds.scalar.differentiableAt (by simp)
  have c : ContinuousAt (fun t => move F (t,z.2)) z.1 := by
    have v : ContinuousAt (move F) z := (move_smooth e.direct.contDiffAt).continuousAt
    have l : ContinuousAt (fun t => (t,z.2)) z.1 := by fun_prop
    exact v.tendsto.comp l.tendsto

  have a : (fun t => curvature u (move F (t,z.2))) =ᶠ[𝓝 z.1]
      fun t => scalar (pull F u t) z.2 := by
    have m : ∀ᶠ y in 𝓝 (move F z), ∀ᶠ y' in 𝓝 y, Gauged u y' := by
      rw [p]; exact eventually_eventually_nhds.mpr r
    filter_upwards [c.eventually m] with t k
    exact (natural (z:=(t,z.2)) e k).symm
  have v := (advect d w.self_of_nhds.1).unique
    ((evolution (w.mono fun _ k => k.2)).congr_of_eventuallyEq a)
  rw [fixed b,p,q,HeatGauge.drift_lap (Gauged.regular r)] at v
  change clock (curvature u) z - HeatGauge.drift (u z.1) (scalar (u z.1)) z.2 = _ at v
  linarith only [v]

end Ricci5.ScalarFlow
