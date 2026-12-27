import Ricci5.Coordinates
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The intrinsic radial sectional curvature of the four-dimensional local
Eguchi–Hanson metric in Euler angles on the regular chart r > a, 0 < θ < π. -/

noncomputable section
open Set Filter Topology Matrix
open scoped BigOperators Matrix
namespace Ricci5.EguchiHanson
abbrev Space4 := Fin 4 → ℝ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

def profile (a r : ℝ) : ℝ := 1-a^4/r^4
def angular (r : ℝ) : ℝ := r^2/4
def chart (a : ℝ) : Set Space4 := {x | a < x 0 ∧ x 1 ∈ Ioo 0 Real.pi}

def weights (a : ℝ) (x : Space4) : Fin 4 → ℝ :=
  ![(profile a (x 0))⁻¹, angular (x 0), angular (x 0)*Real.sin (x 1)^2,
    angular (x 0)*profile a (x 0)]

/-- The coframe is dr, dθ, dφ, dψ+cos(θ)dφ and the four weights are
1/F, r²/4, r² sin²(θ)/4, r²F/4. -/
def metric (a : ℝ) (x : Space4) : Mat4 :=
  let shear := transvection (3:Fin 4) 2 (Real.cos (x 1))
  shearᴴ * diagonal (weights a x) * shear

theorem isOpen_chart (a : ℝ) : IsOpen (chart a) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

theorem profile_pos {a r : ℝ} (ha : 0 < a) (hr : a < r) : 0 < profile a r := by
  unfold profile
  exact sub_pos.mpr ((div_lt_one (pow_pos (ha.trans hr) 4)).mpr
    (pow_lt_pow_left₀ hr ha.le (by decide)))

private theorem shear_star (c : ℝ) :
    (transvection (3:Fin 4) 2 c)ᴴ = transvection 2 3 c := by simp [transvection]

theorem metric_posDef {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) :
    (metric a x).PosDef := by
  have hF := profile_pos ha hx.1
  have hr := ha.trans hx.1
  have hq : 0 < angular (x 0) := div_pos (sq_pos_of_pos hr) (by norm_num)
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  have hw : (diagonal (weights a x)).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> simp [weights] <;> positivity
  have hdet := det_transvection_of_ne (3:Fin 4) 2 (by decide) (Real.cos (x 1))
  unfold metric
  apply hw.conjTranspose_mul_mul_same
  exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [hdet]; exact isUnit_one))

private theorem radial_row (a : ℝ) (x : Space4) {i : Fin 4} (hi : i ≠ 2) (hi' : i ≠ 3) (j : Fin 4) :
    metric a x i j = diagonal (weights a x) i j := by
  unfold metric
  rw [shear_star]
  by_cases hj : j=2
  · subst j
    rw [mul_transvection_apply_same, transvection_mul_apply_of_ne _ _ _ _ hi,
      transvection_mul_apply_of_ne _ _ _ _ hi]
    simp [hi, hi']
  · rw [mul_transvection_apply_of_ne _ _ _ _ hj, transvection_mul_apply_of_ne _ _ _ _ hi]

private theorem radial_col (a : ℝ) (x : Space4) {j : Fin 4} (hj : j ≠ 2) (hj' : j ≠ 3) (i : Fin 4) :
    metric a x i j = diagonal (weights a x) i j := by
  unfold metric
  rw [shear_star]
  by_cases hi : i=2
  · subst i
    rw [mul_transvection_apply_of_ne _ _ _ _ hj, transvection_mul_apply_same]
    simp [Ne.symm hj, Ne.symm hj']
  · rw [mul_transvection_apply_of_ne _ _ _ _ hj, transvection_mul_apply_of_ne _ _ _ _ hi]

private theorem row_zero (a : ℝ) (x : Space4) (j : Fin 4) :
    metric a x 0 j = if j=0 then (profile a (x 0))⁻¹ else 0 := by
  rw [radial_row a x (i := 0) (by decide) (by decide), diagonal_apply]; simp [weights, eq_comm]
private theorem row_one (a : ℝ) (x : Space4) (j : Fin 4) :
    metric a x 1 j = if j=1 then angular (x 0) else 0 := by
  rw [radial_row a x (i := 1) (by decide) (by decide), diagonal_apply]; simp [weights, eq_comm]
private theorem col_zero (a : ℝ) (x : Space4) (i : Fin 4) :
    metric a x i 0 = if i=0 then (profile a (x 0))⁻¹ else 0 := by
  rw [radial_col a x (j := 0) (by decide) (by decide), diagonal_apply]
  split_ifs with h <;> simp_all [weights]
private theorem col_one (a : ℝ) (x : Space4) (i : Fin 4) :
    metric a x i 1 = if i=1 then angular (x 0) else 0 := by
  rw [radial_col a x (j := 1) (by decide) (by decide), diagonal_apply]
  split_ifs with h <;> simp_all [weights]

private theorem inverse_col {A : Mat4} {j : Fin 4} {b : ℝ} (hA : A.PosDef) (hb : b ≠ 0)
    (hcol : ∀ i, A i j = if i=j then b else 0) (k : Fin 4) :
    A⁻¹ k j = if k=j then b⁻¹ else 0 := by
  have h := congrArg (fun B : Mat4 => B k j) (A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA.det_pos.ne'))
  change (A⁻¹ * A) k j = (1:Mat4) k j at h
  simp only [Matrix.mul_apply, hcol, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Matrix.one_apply] at h
  calc
    A⁻¹ k j = (A⁻¹ k j*b)/b := (mul_div_cancel_right₀ _ hb).symm
    _ = _ := by rw [h]; split_ifs <;> simp

private theorem inv_zero {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) (k : Fin 4) :
    (metric a x)⁻¹ k 0 = if k=0 then profile a (x 0) else 0 := by
  simpa only [inv_inv] using inverse_col (metric_posDef ha hx)
    (inv_ne_zero (profile_pos ha hx.1).ne') (col_zero a x) k
private theorem inv_one {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) (k : Fin 4) :
    (metric a x)⁻¹ k 1 = if k=1 then (angular (x 0))⁻¹ else 0 :=
  inverse_col (metric_posDef ha hx) (div_ne_zero (pow_ne_zero _ (ha.trans hx.1).ne') (by norm_num))
    (col_one a x) k

private theorem partial_radial {v : ℝ → ℝ} {v' : ℝ} {x : Space4} (i : Fin 4)
    (hv : HasDerivAt v v' (x 0)) :
    LocalMetric.partialDeriv (fun y : Space4 => v (y 0)) i x = if i=0 then v' else 0 := by
  have hd := hv.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) 0 x)
  change (fderiv ℝ (v ∘ (fun y : Space4 => y 0)) x) (Pi.single i 1) = _
  rw [hd.fderiv]
  by_cases hi : i=0
  · subst i; simp
  · simp [hi, Ne.symm hi]

private theorem profile_derivative (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (profile a) (4*a^4/r^5) r := by
  have h := (hasDerivAt_const r (1:ℝ)).sub
    ((hasDerivAt_const r (a^4)).div ((hasDerivAt_id r).pow 4) (pow_ne_zero _ hr))
  apply h.congr_deriv
  dsimp; field_simp [hr] <;> ring

private theorem angular_derivative (r : ℝ) : HasDerivAt angular (r/2) r := by
  apply (((hasDerivAt_id r).pow 2).div_const 4).congr_deriv
  dsimp; ring

private theorem partial_rr {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) (i : Fin 4) :
    LocalMetric.partialDeriv (fun y : Space4 => (profile a (y 0))⁻¹) i x =
      if i=0 then -(4*a^4/(x 0)^5)/(profile a (x 0))^2 else 0 :=
  partial_radial i ((profile_derivative a (ha.trans hx.1).ne').inv (profile_pos ha hx.1).ne')

private theorem partial_angular (x : Space4) (i : Fin 4) :
    LocalMetric.partialDeriv (fun y : Space4 => angular (y 0)) i x = if i=0 then x 0/2 else 0 :=
  partial_radial i (angular_derivative _)

private theorem two_ne_zero : (2:Fin 4) ≠ 0 := by decide
private theorem two_ne_one : (2:Fin 4) ≠ 1 := by decide
private theorem three_ne_zero : (3:Fin 4) ≠ 0 := by decide
private theorem three_ne_one : (3:Fin 4) ≠ 1 := by decide
attribute [local simp] two_ne_zero two_ne_one three_ne_zero three_ne_one

private theorem gamma_rr {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) (k : Fin 4) :
    LocalMetric.christoffel (metric a) x k 0 0 =
      if k=0 then -(4*a^4/(x 0)^5)/(2*profile a (x 0)) else 0 := by
  have hF := (profile_pos ha hx.1).ne'
  have hr := (ha.trans hx.1).ne'
  by_cases hk : k=0 <;>
    norm_num [LocalMetric.christoffel, Fin.sum_univ_four, row_zero, partial_rr ha hx, inv_zero ha hx, hk]
  field_simp

private theorem gamma_rt {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) (k : Fin 4) :
    LocalMetric.christoffel (metric a) x k 0 1 = if k=1 then 1/x 0 else 0 := by
  have hr := (ha.trans hx.1).ne'
  by_cases hk : k=1 <;>
    norm_num [LocalMetric.christoffel, Fin.sum_univ_four, row_zero, row_one, partial_angular,
      partial_rr ha hx, inv_one ha hx, hk]
  simp only [angular]
  field_simp
  ring

private theorem gamma_tt {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) (k : Fin 4) :
    LocalMetric.christoffel (metric a) x k 1 1 =
      if k=0 then -(x 0*profile a (x 0)/4) else 0 := by
  by_cases hk : k=0 <;>
    norm_num [LocalMetric.christoffel, Fin.sum_univ_four, row_one, partial_angular,
      inv_zero ha hx, hk]
  ring

private theorem gamma_tt_derivative (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun z => -(z*profile a z/4)) (-(profile a r+r*(4*a^4/r^5))/4) r := by
  apply ((((hasDerivAt_id r).mul (profile_derivative a hr)).div_const 4).neg).congr_deriv
  dsimp; ring

private theorem radial_riemann {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) :
    LocalMetric.riemann (metric a) x 0 1 0 1 = -(a^4)/(2*(x 0)^4) := by
  have hF := (profile_pos ha hx.1).ne'
  have hr := (ha.trans hx.1).ne'
  have hu : ∀ᶠ y in 𝓝 x, y ∈ chart a := (isOpen_chart a).mem_nhds hx
  have htt : (fun y => LocalMetric.christoffel (metric a) y 0 1 1) =ᶠ[𝓝 x]
      (fun y : Space4 => -(y 0*profile a (y 0)/4)) :=
    hu.mono fun y hy => by simpa only [if_true] using gamma_tt ha hy 0
  have hrt : (fun y => LocalMetric.christoffel (metric a) y 0 0 1) =ᶠ[𝓝 x]
      (fun _ : Space4 => (0:ℝ)) :=
    hu.mono fun y hy => by simpa using gamma_rt ha hy 0
  have dt := congrArg (fun L : Space4 →L[ℝ] ℝ => L (Pi.single 0 1)) htt.fderiv_eq
  have da := congrArg (fun L : Space4 →L[ℝ] ℝ => L (Pi.single 1 1)) hrt.fderiv_eq
  change LocalMetric.partialDeriv _ 0 x = LocalMetric.partialDeriv _ 0 x at dt
  change LocalMetric.partialDeriv _ 1 x = LocalMetric.partialDeriv _ 1 x at da
  rw [partial_radial 0 (gamma_tt_derivative a hr), if_pos rfl] at dt
  rw [LocalMetric.partialDeriv_const] at da
  rw [LocalMetric.riemann, dt, da, Fin.sum_univ_four]
  norm_num [gamma_rr ha hx, gamma_rt ha hx, gamma_tt ha hx]
  field_simp
  ring

/-- Actual sectional curvature in the r,θ plane of the four-dimensional metric. -/
theorem radial_sectional {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) :
    LocalMetric.coordinateSectional (metric a) x 0 1 = -2*a^4/(x 0)^6 := by
  have hF := (profile_pos ha hx.1).ne'
  have hr := (ha.trans hx.1).ne'
  norm_num [LocalMetric.coordinateSectional, Fin.sum_univ_four, row_zero, row_one,
    radial_riemann ha hx, angular]
  field_simp
  ring

def samplePoint (a : ℝ) : Space4 := ![2*a, Real.pi/2, 0, 0]

theorem radial_gram_pos {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) :
    0 < metric a x 0 0*metric a x 1 1 - (metric a x 0 1)^2 := by
  have h : 0 < angular (x 0) := div_pos (sq_pos_of_pos (ha.trans hx.1)) (by norm_num)
  simpa only [row_zero, row_one, eq_self,ite_true, if_pos rfl, if_neg (by decide : (1:Fin 4) ≠ 0),
    zero_pow (by decide : 2 ≠ 0), sub_zero] using mul_pos (inv_pos.mpr (profile_pos ha hx.1)) h

theorem sample_mem {a : ℝ} (ha : 0 < a) : samplePoint a ∈ chart a := by
  change a < 2*a ∧ 0 < Real.pi/2 ∧ Real.pi/2 < Real.pi
  exact ⟨by linarith, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem scaled_radial_sectional {a : ℝ} (ha : 0 < a) :
    a^2 * LocalMetric.coordinateSectional (metric a) (samplePoint a) 0 1 = -(1/32 : ℝ) := by
  rw [radial_sectional ha (sample_mem ha)]
  change a^2*(-2*a^4/(2*a)^6) = _
  field_simp
  ring

theorem unit_radial_sectional :
    LocalMetric.coordinateSectional (metric 1) (samplePoint 1) 0 1 = -(1/32 : ℝ) := by
  simpa using scaled_radial_sectional (a := 1) (by norm_num)

end Ricci5.EguchiHanson
