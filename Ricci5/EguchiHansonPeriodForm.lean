import Ricci5.EguchiHansonChart

/-! An exact local period two-form on the regular Eguchi–Hanson Euler chart.
Its scale is chosen to have size comparable to one at radius a. -/
noncomputable section
open Set Matrix
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.EguchiHanson

private def dx (k i : Fin 4) : ℝ := (Pi.single i 1 : Space4) k

private def connection (x : Space4) (j : Fin 4) : ℝ :=
  dx 3 j + Real.cos (x 1) * dx 2 j

def radialPotential (a r : ℝ) := -(a^4)/(4*r^2)

/-- The one-form h(r)(dψ + cos θ dφ) on the regular chart. -/
def potential (a : ℝ) (x : Space4) (j : Fin 4) := radialPotential a (x 0) * connection x j

def exteriorDerivative (a : ℝ) (x : Space4) (i j : Fin 4) :=
  LocalMetric.partialDeriv (fun y => potential a y j) i x -
  LocalMetric.partialDeriv (fun y => potential a y i) j x

def wedge (u v : Space4) (i j : Fin 4) : ℝ := u i*v j - u j*v i

def orthCoframe (a : ℝ) (x : Space4) (k i : Fin 4) : ℝ :=
  Real.sqrt (weights a x k) * coframe k i (x 1)

private theorem weights_nonneg {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ chart a) (k : Fin 4) :
    0 ≤ weights a x k := by
  have hF := profile_pos ha hx.1
  fin_cases k <;> simp [weights, angular] <;> positivity

/-- This orthonormal coframe reconstructs the existing metric matrix. -/
theorem coframe_metric {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ chart a) (i j : Fin 4) :
    metric a x i j = ∑ k, orthCoframe a x k i * orthCoframe a x k j := by
  rw [entry]
  apply Finset.sum_congr rfl
  intro k _
  unfold orthCoframe
  have hs := Real.sq_sqrt (weights_nonneg ha hx k)
  linear_combination -(coframe k i (x 1) * coframe k j (x 1)) * hs

private theorem potential_deriv (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialPotential a) (a^4/(2*r^3)) r := by
  have h := (hasDerivAt_const r (-(a^4))).div
    (((hasDerivAt_id r).pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr))
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply,id_eq]
    field_simp [hr]
    ring

private theorem potential_partial (a : ℝ) (x : Space4) (hr : x 0 ≠ 0) (i j : Fin 4) :
    LocalMetric.partialDeriv (fun y => potential a y j) i x =
      (a^4/(2*(x 0)^3))*dx 0 i * connection x j -
      radialPotential a (x 0) * Real.sin (x 1) * dx 1 i * dx 2 j := by
  have rr := (potential_deriv a hr).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) 0 x)
  have cc := (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) 1 x)
  have h := rr.mul ((hasFDerivAt_const (dx 3 j) x).add (cc.mul_const (dx 2 j)))
  unfold LocalMetric.partialDeriv
  rw [show fderiv ℝ (fun y => potential a y j) x = _ from h.fderiv]
  simp [dx, connection, mul_comm]
  ring

private theorem coframe_coordinates (x : Space4) :
    (fun i => coframe 0 i (x 1)) = dx 0 ∧ (fun i => coframe 1 i (x 1)) = dx 1 ∧
    (fun i => coframe 2 i (x 1)) = dx 2 ∧ (fun i => coframe 3 i (x 1)) = connection x := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp (config := {decide := true}) [dx, connection, coframe, transvection, Matrix.single]

private theorem wedge_orth (a : ℝ) (x : Space4) (k l i j : Fin 4) :
    wedge (orthCoframe a x k) (orthCoframe a x l) i j =
      (Real.sqrt (weights a x k) * Real.sqrt (weights a x l)) *
      wedge (fun h => coframe k h (x 1)) (fun h => coframe l h (x 1)) i j := by
  unfold wedge orthCoframe
  ring

/-- In the displayed orthonormal coframe, d(potential) is (a/r)^4(e⁰∧e³+e¹∧e²). -/
theorem exteriorDerivative_in_frame {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ chart a)
    (i j : Fin 4) :
    exteriorDerivative a x i j = (a/x 0)^4 *
      (wedge (orthCoframe a x 0) (orthCoframe a x 3) i j +
       wedge (orthCoframe a x 1) (orthCoframe a x 2) i j) := by
  have hr := ha.trans hx.1
  have hF := profile_pos ha hx.1
  have hs := Real.sin_pos_of_mem_Ioo hx.2
  have w03 : weights a x 0 * weights a x 3 = (x 0/2)^2 := by
    simp [weights, angular]
    field_simp [hF.ne']
    ring
  have w12 : weights a x 1 * weights a x 2 = ((x 0)^2*Real.sin (x 1)/4)^2 := by
    simp [weights, angular]
    ring
  have h03 := (Real.sqrt_mul (weights_nonneg ha hx 0) (weights a x 3)).symm
  have h12 := (Real.sqrt_mul (weights_nonneg ha hx 1) (weights a x 2)).symm
  rw [w03, Real.sqrt_sq (by positivity)] at h03
  rw [w12, Real.sqrt_sq (by positivity)] at h12
  obtain ⟨h0,h1,h2,h3⟩ := coframe_coordinates x
  rw [exteriorDerivative, potential_partial a x hr.ne', potential_partial a x hr.ne',
    wedge_orth, wedge_orth, h03, h12, h0, h1, h2, h3]
  unfold wedge radialPotential
  field_simp [hr.ne']
  ring

end Ricci5.EguchiHanson.PeriodForm
