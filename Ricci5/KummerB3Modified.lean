import Ricci5.KummerB3DriftVector

/-! # Five-dimensional Ricci–DeTurck in covariant jets of a metric perturbation -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}

theorem contraction_lc (h : RegularAt f x) (i j : D) :
    contraction (LC f) x i j = ricci f x i j := by
  rw [contraction,ricci]
  apply Finset.sum_congr rfl
  intro k _
  simp only [curvature,LC,riemann]
  rw [partial_germ_eq (h.near.mono fun _ q => christoffel_symm q k i j),
    partial_germ_eq (h.near.mono fun _ q => christoffel_symm q k i k)]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by
    rw [christoffel_symm h l i k,christoffel_symm h l i j]; ring

theorem perturbed (hf : RegularAt f x) (hg : RegularAt g x) (i j : D) :
    2*ricci g x i j - OrthogonalSlice.lieMetric g (V f g) x i j =
    2*ricci f x i j + modified (g x)⁻¹ (grad (LC f) g x) (hess (LC f) g x) i j := by
  rw [lie_V hf hg,ricci_eq hg (smooth_lc hf),contraction_lc hf]
  unfold modified excess change
  ring

def delta (f g : MetricField) : MetricField := fun y => g y - f y

theorem delta_grad (hf : RegularAt f x) (hg : RegularAt g x) :
    grad (LC f) (delta f g) x = grad (LC f) g x := by
  have e a : matD (delta f g) a x = matD g a x - matD f a x := by
    ext i j
    simp only [matD,delta,Matrix.sub_apply,partialDeriv,
      fderiv_fun_sub (metric_diff hg i j) (metric_diff hf i j),_root_.sub_apply]
  funext a
  have z : grad (LC f) f x a = 0 := by rw [grad_lc hf]; rfl
  rw [← sub_zero (grad _ g _ a),← z]
  simp only [grad,e,delta,Matrix.mul_sub,Matrix.sub_mul]
  abel

theorem delta_hess (hf : RegularAt f x) (hg : RegularAt g x) :
    hess (LC f) (delta f g) x = hess (LC f) g x := by
  funext a b
  ext i j
  have e : (fun y => grad (LC f) (delta f g) y b i j) =ᶠ[𝓝 x]
      fun y => grad (LC f) g y b i j := by
    filter_upwards [hf.near,hg.near] with y t u
    rw [delta_grad t u]
  simp only [hess,of_apply,partial_germ_eq e,delta_grad hf hg]

theorem modified_eq (hf : RegularAt f x) (hg : RegularAt g x) (i j : D) :
    2*ricci g x i j - OrthogonalSlice.lieMetric g (V f g) x i j =
    2*ricci f x i j + modified (g x)⁻¹
      (grad (LC f) (delta f g) x) (hess (LC f) (delta f g) x) i j := by
  rw [delta_grad hf hg,delta_hess hf hg]
  exact perturbed hf hg i j

end Ricci5.Kummer.Projection.Tensor.Coordinate
