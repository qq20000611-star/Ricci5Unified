import Ricci5.KummerScalarFlowMetric

/-! # Velocity of the curvature matrix and of its Ricci trace -/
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

omit s in
theorem sum_vel {A B : ℝ → MetricMatrix} {H R : MetricMatrix}
    (h : Vel A H t) (r : Vel B R t) : Vel (fun y => A y + B y) (H + R) t :=
  fun i j => (h i j).add (r i j)

omit s in
theorem sub_vel {A B : ℝ → MetricMatrix} {H R : MetricMatrix}
    (h : Vel A H t) (r : Vel B R t) : Vel (fun y => A y - B y) (H - R) t :=
  fun i j => (h i j).sub (r i j)

omit s in
theorem commute {V : Shift} (r : RegularAt g x) (i j : Index5) :
    (matD (V j) i x - matD (V i) j x +
    (V i x * C₀ g j x + C₀ g i x * V j x)) - (V j x * C₀ g i x + C₀ g j x * V i x) =
    rateD g V x i j - rateD g V x j i := by
  simp only [rateD,adj,fun l => christoffel_symm r l i j]
  abel

theorem riemann_rate (i j : Index5) :
    Vel (fun t => R₀ (u t) i j z.2)
      (rateD (u z.1) (shift u z.1) z.2 i j - rateD (u z.1) (shift u z.1) z.2 j i) z.1 := by
  have h := s.self_of_nhds
  have r : Smooth u z := ⟨h.positive,h.smooth⟩
  simp only [curvatureMatrix_formula]
  rw [← commute (regular s).toRegularAt]
  have v := shift_deriv r
  have d := shift_spatial r
  exact sub_vel (sum_vel (sub_vel (d i j) (d j i)) ((v i).mul (v j))) ((v j).mul (v i))

theorem ric_rate :
    Vel (fun t => ricciMatrix (u t) z.2) (rateRic (u z.1) (shift u z.1) z.2) z.1 :=
  fun k j => HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => riemann_rate s i j i k

theorem inv_rate :
    Vel (fun t => (u t z.2)⁻¹)
      ((2:ℝ) • ((u z.1 z.2)⁻¹ * ricciMatrix (u z.1) z.2 * (u z.1 z.2)⁻¹)) z.1 := by
  have h := s.self_of_nhds
  have r : Smooth u z := ⟨h.positive,h.smooth⟩
  have w : ContinuousAt (fun t => (t,z.2)) z.1 := by fun_prop
  let A := fun t => (u t z.2)⁻¹
  have d : Vel A (HeatGauge.speed A z.1) z.1 := fun i j => clock_deriv (r.inv i j)
  have b := d.mul (rate h)
  have p : HeatGauge.speed A z.1 * u z.1 z.2 +
      A z.1 * ((-2:ℝ) • ricciMatrix (u z.1) z.2) = 0 := by
    ext i j
    apply (b i j).unique
    refine (hasDerivAt_const z.1 ((1:MetricMatrix) i j)).congr_of_eventuallyEq ?_
    filter_upwards [w.eventually s] with t e
    exact congrArg (fun M : MetricMatrix => M i j)
      (Matrix.nonsing_inv_mul _ e.positive.det_pos.ne'.isUnit)
  have a := congrArg (fun m => m * A z.1) p
  simp only [A,Matrix.add_mul,Matrix.zero_mul,Matrix.mul_smul,Matrix.smul_mul] at a
  simp only [
    Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h.positive.det_pos.ne'.isUnit,mul_one,
    neg_smul,← sub_eq_add_neg] at a
  rw [Matrix.mul_assoc,← sub_eq_zero.mp a]
  exact d

end Ricci5.ScalarFlow
