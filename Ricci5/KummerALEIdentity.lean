import Ricci5.KummerALEFirst
import Ricci5.KummerALEEuler

/-! # Pullbacks over the genuine radial map and contraction in its orthonormal frame -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice
local notation "∂" => LocalMetric.partialDeriv
variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

open EguchiHanson.AngularForms.FrameJet

theorem metric_pull (ha : 0 < a) (p : x ∈ chart a) :
    inBasis (eulerJac a x) (sym (a^2) (fromEuler a x)) = metric a x := by
  rw [adapted_metric ha p]
  change _ = (co a x)ᵀ * co a x
  rw [←coframe_change ha p,Matrix.transpose_mul]
  simp only [inBasis,sym,Matrix.mul_assoc]

theorem TT_pull (ha : 0 < a) (p : x ∈ chart a) (v : Spin) :
    inBasis (eulerJac a x) (TT (a^2) v (fromEuler a x)) =
    inBasis (co a x) (tensorMode a v x) := by
  rw [TT,←coframe_change ha p,mode_eq]
  have e : ![rad (a^2) (fromEuler a x 0),fromEuler a x 1,fromEuler a x 2,fromEuler a x 3] = x :=
    to_from ha p
  rw [e]
  simp only [inBasis,Matrix.transpose_mul,Matrix.mul_assoc]

theorem coordinate_jac (ha : 0 < a) (p : x ∈ chart a) (i j : Fin 4) :
    ∂ (fun y => fromEuler a y i) j x = eulerJac a x i j := by
  have h (l : Fin 4) := hasFDerivAt_apply (𝕜:=ℝ) l x
  have g := (disc_deriv ha p.1).comp_hasFDerivAt x (h 0)
  unfold partialDeriv
  cases i using Fin.cases with
  | zero =>
    rw [show fderiv ℝ (fun y => fromEuler a y 0) x = _ from g.fderiv]
    fin_cases j <;> simp [eulerJac]
  | succ i =>
    have l (y : Space4) : fromEuler a y i.succ = y i.succ := by fin_cases i <;> rfl
    simp_rw [l]
    rw [(h i.succ).fderiv,ContinuousLinearMap.proj_apply]
    fin_cases i <;> fin_cases j <;> simp [eulerJac]

theorem sandwich (k : IsUnit C.det) (D : Mat4) :
    inBasis C D * ((Cᵀ*C)⁻¹) * inBasis C D = inBasis C (D*D) := by
  have a : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
  have b : C * ((Cᵀ*C)⁻¹) * Cᵀ = 1 := by
    rw [Matrix.mul_inv_rev,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ k,Matrix.one_mul,
      Matrix.nonsing_inv_mul _ a]
  unfold inBasis
  calc
    _ = Cᵀ * D * (C * (Cᵀ*C)⁻¹ * Cᵀ) * D * C := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [b,Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Ricci5.ALE
