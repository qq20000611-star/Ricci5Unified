import Ricci5.KummerSpatialRicci

/-! # Conversions between differentiating the coframe and differentiating matrix entries -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix
variable {n : ℕ} {x y z p : R n} {A H : Mat n} {g h : R n → Mat n} {i j k l : Fin n}

def multiply (A : Mat n) : R n →L[ℝ] R n := A.mulVecLin.toContinuousLinearMap

theorem multiply_apply (A : Mat n) (x : R n) : multiply A x = A *ᵥ x := rfl

theorem multiply_unit (A : Mat n) (i j : Fin n) : multiply A (unit i) j = A j i := by
  simp [multiply_apply,unit]

theorem multiply_product (A B : Mat n) (x : R n) :
    multiply A (multiply B x) = multiply (A*B) x := mulVec_mulVec x A B

theorem mv_diff (d : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) p) :
    DifferentiableAt ℝ (multiply ∘ g) p := by
  let q := fun (i j : Fin n) => multiply (Matrix.single i j (1:ℝ))
  have e : multiply ∘ g = fun z => ∑ i, ∑ j, g z i j • q i j := by
    funext z
    apply ext
    intro k
    funext l
    simp only [Function.comp_apply,_root_.sum_apply,_root_.smul_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,q,multiply_unit]
    simp [Matrix.single_apply,ite_and]
  rw [e]
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (d i j).smul (differentiableAt_const _)

theorem mv_derivative (d : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) p)
    (i j k : Fin n) : fderiv ℝ (multiply ∘ g) p (unit i) (unit j) k =
      LocalMetric.partialDeriv (fun z => g z k j) i p := by
  have t := evald (line (mv_diff d) (unit i)) (unit j)
  let L : R n →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have e := L.hasFDerivAt.comp_hasDerivAt 0 t
  change HasDerivAt (fun r => multiply (g (ray p (unit i) r)) (unit j) k) _ 0 at e
  simp only [multiply_unit] at e
  exact e.unique (line (d k j) (unit i))

end Ricci5.Spatial
