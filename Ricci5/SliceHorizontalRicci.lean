import Ricci5.SliceLapseHessian
import Ricci5.SliceTangentialCurvature

/-! Appendix B3, horizontal part of the actual five-dimensional
Ricci tensor in a chart transported to zero shift. The lapse is
allowed to depend on all five coordinates. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.OrthogonalSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {N : CoordinateSpace (d+1) → ℝ} {x : CoordinateSpace (d+1)}

namespace Block
variable {z : ℝ} {p : CoordinateSpace d} (h : Block g N (insertSlice z p))
include h

theorem normal_riemann (i j : Fin d) :
    let x := insertSlice z p
    riemann g x 0 i.succ 0 j.succ =
    -D (fun y => strain g y i j) 0 x / (2*N x^2) + strain g x i j*D N 0 x/(2*N x^3)
      - hessian (induced g z) (fun y => N (insertSlice z y)) p i j/N x +
        square g x i j/(4*N x^2) := by
  dsimp only
  rw [riemann,Fin.sum_univ_succ,← add_assoc,h.normal_terms,h.fibre_hessian,
    h.square_commutes i j]
  simp only [h.normal_products,Finset.sum_add_distrib,← Finset.sum_div,square,Matrix.mul_apply]
  ring

theorem horizontal_ricci (i j : Fin d) :
    let x := insertSlice z p
    2*fibreRicci g x i.succ j.succ =
      2*fibreRicci (induced g z) p i j
      - (D (fun y => strain g y i j) 0 x - square g x i j)/N x^2
      - (trace (raised g x)/(2*N x^2)-D N 0 x/N x^3)*strain g x i j
      - 2*hessian (induced g z) (fun y => N (insertSlice z y)) p i j/N x := by
  dsimp only
  rw [fibreRicci,Fin.sum_univ_succ,h.normal_riemann,h.tangent_sum]
  ring

end Block

theorem ricci_five {g : Space5 → MetricMatrix} {N : Space5 → ℝ}
    {z : ℝ} {p : CoordinateSpace 4} (h : Block g N (insertSlice z p)) (i j : Fin 4) :
    let x := insertSlice z p
    2*ricci g x i.succ j.succ =
      2*fibreRicci (induced g z) p i j
      - (D (fun y => strain g y i j) 0 x - square g x i j)/N x^2
      - (trace (raised g x)/(2*N x^2)-D N 0 x/N x^3)*strain g x i j
      - 2*hessian (induced g z) (fun y => N (insertSlice z y)) p i j/N x :=
  h.horizontal_ricci i j

end Ricci5.LocalMetric.OrthogonalSlice
