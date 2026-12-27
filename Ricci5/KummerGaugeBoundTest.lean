import Ricci5.KummerGaugeBoundLine

/-! # Linear tests for the scalar heat operator -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.GaugeBound

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g : MetricField} {f h : Space5 → ℝ} {x : Space5} {i j k l a b : Index5}

open Motion
open ScalarFlow
variable {u v : Family} {z y : Z} {t : ℝ}

variable {F G : Z → ℝ} {c T s C D K : ℝ}

structure Test (F : Z → ℝ) (z : Z) : Prop where
  cont : ContinuousAt F z
  time : DifferentiableAt ℝ (fun t => F (t,z.2)) z.1
  space : ContDiffAt ℝ 2 (sl F z.1) z.2

def cost (u : Family) (F : Z → ℝ) (z : Z) :=
  clock F z - HeatGauge.lap (u z.1) (sl F z.1) z.2

theorem Test.of_smooth (d : ContDiffAt ℝ ∞ F z) : Test F z :=
  ⟨d.continuousAt,(clock_deriv d).differentiableAt,
    ((d.comp z.2 (show ContDiffAt ℝ ∞ (fun x => (z.1,x)) z.2 by fun_prop))).of_le (by simp)⟩

theorem Test.add (h : Test F z) (k : Test G z) : Test (fun y => F y + G y) z :=
  ⟨h.cont.add k.cont,h.time.add k.time,h.space.add k.space⟩

theorem Test.scale (h : Test F z) (c : ℝ) : Test (fun y => c*F y) z :=
  ⟨continuousAt_const.mul h.cont,h.time.const_mul _,contDiffAt_const.mul h.space⟩

theorem Test.cost_add (h : Test F z) (k : Test G z) (u : Family) :
    cost u (fun y => F y + G y) z = cost u F z + cost u G z := by
  have d (i j) :
      ∂₀ (∂₀ (sl (fun y => F y + G y) z.1) j) i z.2 =
        ∂₀ (∂₀ (sl F z.1) j) i z.2 + ∂₀ (∂₀ (sl G z.1) j) i z.2 :=
    (SpatialJet.second j i).eval_add h.space k.space
  have a : clock (fun y => F y + G y) z = clock F z + clock G z :=
    (h.time.hasDerivAt.add k.time.hasDerivAt).deriv
  simp only [cost,a,HeatGauge.lap,d,mul_add,Finset.sum_add_distrib]
  ring

theorem Test.cost_scale (h : Test F z) (u : Family) (c : ℝ) :
    cost u (fun y => c*F y) z = c*cost u F z := by
  have d (j) : ∂₀ (sl (fun y => c * F y) z.1) j = fun x => c * ∂₀ (sl F z.1) j x :=
    funext (partial_scale c _ j)
  have a : clock (fun y => c*F y) z = c*clock F z := (h.time.hasDerivAt.const_mul c).deriv
  simp only [cost,a,HeatGauge.lap,d,partial_scale,mul_sub,Finset.mul_sum,mul_left_comm c]

theorem scalar_cost (r : ∀ᶠ y in 𝓝 z, Gauged u y) :
    cost u (curvature u) z = 2 * energy (u z.1) z.2 := by
  rw [cost,heat r,add_comm]
  exact add_sub_cancel_right _ _

end Ricci5.GaugeBound
