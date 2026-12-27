import Ricci5.KummerScalarFlowRate

/-! # Differentiating metric compatibility on a Ricci flow -/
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

variable (s : ∀ᶠ y in 𝓝 z, Solution u y)
include s

theorem shift_symmetric (a j p : Index5) :
    shift u z.1 a z.2 p j = shift u z.1 j z.2 p a := by
  have w : ContinuousAt (fun t => (t,z.2)) z.1 := by fun_prop
  have h : (fun t => Γ (u t) z.2 p a j) =ᶠ[𝓝 z.1] fun t => Γ (u t) z.2 p j a :=
    (w.eventually (eventually_eventually_nhds.mpr s)).mono fun _ e =>
      christoffel_symm (regular e).toRegularAt p a j
  exact h.deriv_eq

theorem compatible (a : Index5) :
    matD (timeField u z.1) a z.2 =
      ((shift u z.1 a z.2)ᵀ * u z.1 z.2 +
        (C₀ (u z.1) a z.2)ᵀ * ((-2:ℝ) • ricciMatrix (u z.1) z.2)) +
      ((-2:ℝ) • ricciMatrix (u z.1) z.2 * C₀ (u z.1) a z.2 +
        u z.1 z.2 * shift u z.1 a z.2) := by
  have r := s.self_of_nhds
  have e := shift_deriv (u:=u) (z:=z) ⟨r.positive,r.smooth⟩ a
  have m := rate r
  have d := spatial_rate (u:=u) r.smooth a
  have w : ContinuousAt (fun t => (t,z.2)) z.1 := by fun_prop
  ext i j
  apply (d i j).unique
  refine (((e.trans.mul m) i j).add ((m.mul e) i j)).congr_of_eventuallyEq ?_
  filter_upwards [w.eventually (eventually_eventually_nhds.mpr s)] with t h
  exact congrArg (fun M : MetricMatrix => M i j)
    (metricMatrix_derivative (regular h).toRegularAt a)

omit s in
theorem scale_d (h : EntryDiff g x) (a : Index5) (c : ℝ) :
    matD (fun y => c • g y) a x = c • matD g a x := by
  ext i j
  have e := partial_mul_at (differentiableAt_const (𝕜:=ℝ) (x:=x) c) (h i j) a
  rw [partialDeriv_const,zero_mul,zero_add] at e
  exact e

theorem variation : Variation (u z.1) (shift u z.1) z.2 := by
  have h := regular s
  refine ⟨h,shift_symmetric s,?_⟩
  intro a k j
  have e := compatible s a
  rw [matD_congr (actual s),scale_d h.ric] at e
  have d : (u z.1 z.2)ᵀ = u z.1 z.2 := Matrix.ext fun i j => real_metric_symm h.at_point j i
  have b : (shift u z.1 a z.2)ᵀ * u z.1 z.2 = (u z.1 z.2 * shift u z.1 a z.2)ᵀ := by
    rw [transpose_mul,d]
  rw [b,Matrix.mul_smul,Matrix.smul_mul] at e
  have f := congrArg (fun M : MetricMatrix => M k j) e
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply,
    Matrix.mul_apply,matD,connectionMatrix,mul_comm] at f
  simp only [nablaTensor,Matrix.mul_apply]
  linarith only [f]

theorem vary : Vary (u z.1) (shift u z.1) z.2 := by
  have w : ContinuousAt (fun x => (z.1,x)) z.2 := by fun_prop
  have r := s.self_of_nhds
  exact ⟨(w.eventually (eventually_eventually_nhds.mpr s)).mono fun _ v => variation v,
    shift_smooth (u:=u) (z:=z) ⟨r.positive,r.smooth⟩⟩

end Ricci5.ScalarFlow
