import Ricci5.KummerB3Curvature

/-! # The DeTurck vector and its lowered covariant derivative -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}

open Ricci5.LocalMetric.ShiftedSlice (lowerField connOne gradOne)

/-- The usual difference-of-Christoffels field in an arbitrary chart. -/
def V (f g : MetricField) (y : Space5) (k : D) :=
  ∑ i, ∑ j, (g y)⁻¹ i j * (christoffel g y k i j - christoffel f y k i j)

theorem V_diff (hf : RegularAt f x) (hg : RegularAt g x) (k : D) :
    DifferentiableAt ℝ (fun y => V f g y k) x := by
  unfold V
  apply DifferentiableAt.fun_sum
  intro i _
  exact DifferentiableAt.fun_sum fun j _ =>
    (inv_diff hg i j).mul ((gamma_diff hg k i j).sub (gamma_diff hf k i j))

theorem lower_V (hf : RegularAt f x) (hg : RegularAt g x) (j : D) :
    (fun y => lowerField g (V f g) y j) =ᶠ[𝓝 x] fun y => loweredV (LC f) g y j := by
  filter_upwards [hf.near,hg.near] with y r h
  exact lower_raised h (smooth_lc r) (fun i b k => LC g y i b k - LC f y i b k)
    (fun _ _ _ => rfl) j

theorem covariant_V (hf : RegularAt f x) (hg : RegularAt g x) (i j : D) :
    gradOne g (lowerField g (V f g)) x i j =
      deturckD (g x)⁻¹ (grad (LC f) g x) (hess (LC f) g x) i j -
        ∑ k, excess (LC f) g x i j k * loweredV (LC f) g x k := by
  have r := smooth_lc hf
  have e (l : D) : lowerField g (V f g) x l = loweredV (LC f) g x l :=
    (lower_V hf hg l).self_of_nhds
  rw [gradOne,partial_germ_eq (lower_V hf hg j),deturck_rate hg r,connOne]
  simp_rw [lc_sum hg r,e,add_mul,Finset.sum_add_distrib]
  ring

theorem lie_V (hf : RegularAt f x) (hg : RegularAt g x) (i j : D) :
    OrthogonalSlice.lieMetric g (V f g) x i j =
    lieDeturck (g x)⁻¹ (grad (LC f) g x) (hess (LC f) g x) i j := by
  have t (k) : excess (LC f) g x j i k = excess (LC f) g x i j k := by
    have r := (smooth_lc hf).symm.self_of_nhds
    simp only [excess,shifted hg r,LC,christoffel_symm hf k j i,christoffel_symm hg k j i]
  rw [ShiftedSlice.lie_eq hg (V_diff hf hg),ShiftedSlice.symGrad,
    covariant_V hf hg,covariant_V hf hg,lieDeturck]
  simp_rw [t]
  unfold excess loweredV
  ring

end Ricci5.Kummer.Projection.Tensor.Coordinate
