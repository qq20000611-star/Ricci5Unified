import Ricci5.KummerALEForms

/-! # Lie differentiation of the geometric coframe including the radial angular shear -/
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

theorem horizontal (h : 0 < b) (x : Space4) (u : Spin) (i : Fin 4) :
    ∑ j, beta b u x j * ∂ (fun y => weight b (y 0) i) j x = 0 := by
  have d := (weight_smooth h i).differentiable (by simp) (x 0)
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : j = 0
  · rw [e,beta_zero, zero_mul]
  let L := (hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 4) x)
  have a := d.hasFDerivAt.comp x L
  change beta b u x j * fderiv ℝ ((fun w => weight b w i) ∘ fun y : Space4 => y 0) x (Pi.single j 1) = _
  rw [a.fderiv,ContinuousLinearMap.comp_apply]
  simp [Ne.symm e]

theorem lie_E (h : 0 < b) (x : Space4) (u : Spin) (i j : Fin 4) :
    rowLie (beta b u) (fun y => E b y i) x j =
      weight b (x 0) i * rowLie (beta b u) (fun y => forms y i) x j := by
  have f : DifferentiableAt ℝ (fun y : Space4 => weight b (y 0) i) x :=
    ((weight_smooth h i).comp (contDiff_apply ℝ ℝ (0:Fin 4))).differentiable (by simp) _
  have g (l : Fin 4) : DifferentiableAt ℝ (fun y => forms y i l) x :=
    (forms_smooth i l).differentiable (by simp) _
  unfold E
  rw [row_product f g, horizontal h x u i, zero_mul,zero_add]

theorem radial_zero (b : ℝ) (u : Spin) (x : Space4) (j : Fin 4) :
    rowLie (beta b u) (fun _ => dx 0) x j = 0 := by
  simp [rowLie,dx,Pi.single_apply,beta_zero]

def radialRates (b : ℝ) (u : Spin) (x : Space4) : Spin :=
  ![slope b (x 0)*u 0,slope b (x 0)*u 1,0]

theorem rates_partial (h : 0 < b) (u : Spin) (x : Space4) (n : Fin 3) (i : Fin 4) :
    ∂ (fun y => rates b u y n) i x = radialRates b u x n * dx 0 i := by
  have e := (turn_deriv h (x 0)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 4) x)
  have v (r : ℝ) : ∂ (fun y => turn b (y 0)*r) i x = slope b (x 0)*r*dx 0 i := by
    unfold partialDeriv
    rw [show fderiv ℝ (fun y : Space4 => turn b (y 0)*r) x = _ from (e.mul_const r).fderiv]
    simp [dx,mul_comm,mul_assoc]
  fin_cases n
  · exact v _
  · exact v _
  · simp [rates,radialRates]

end Ricci5.ALE
