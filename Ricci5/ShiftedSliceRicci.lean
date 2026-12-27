import Ricci5.ShiftedSliceProducts
import Ricci5.ShiftedSliceCommutator

/-! Horizontal Ricci contraction without a change of coordinates.
The differentiated-normal term in the curvature commutator supplies
one of the two index terms in the material strain derivative. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

theorem transverse_formula (h : RegularAt g (insertSlice z p)) (i j : Fin d) :
    let x := insertSlice z p
    transverse g x i j =
      -material g (S g) x i j/(2*depth g x^2) +
        S g x i j*advance g (depth g) x/(2*depth g x^3)
      - OrthogonalSlice.hessian (induced g z) (fun y => depth g (insertSlice z y)) p i j/depth g x
      + square g x i j/(4*depth g x^2) := by
  dsimp only
  rw [transverse_expansion h,adv_symbol h,along_transverse_d h,index_term h,
    first_product h,second_product h,transport_strain h,fibre_hessian h]
  ring

theorem horizontal_ricci (h : RegularAt g (insertSlice z p)) (i j : Fin d) :
    let x := insertSlice z p
    let N := depth g x
    2*OrthogonalSlice.fibreRicci g x i.succ j.succ =
      2*OrthogonalSlice.fibreRicci (induced g z) p i j -
        (material g (S g) x i j - square g x i j)/N^2 -
        (trace (raised g x)/(2*N^2) - advance g (depth g) x/N^3)*S g x i j -
        2*OrthogonalSlice.hessian (induced g z) (fun y => depth g (insertSlice z y)) p i j/N := by
  dsimp only
  rw [split_trace,transverse_formula h,tangent_sum h]
  ring

theorem ricci_five {g : Space5 → MetricMatrix} {z : ℝ} {p : CoordinateSpace 4}
    (h : RegularAt g (insertSlice z p)) (i j : Fin 4) :
    let x := insertSlice z p
    let N := depth g x
    2*ricci g x i.succ j.succ =
      2*OrthogonalSlice.fibreRicci (induced g z) p i j -
        (material g (S g) x i j - square g x i j)/N^2 -
        (trace (raised g x)/(2*N^2) - advance g (depth g) x/N^3)*S g x i j -
        2*OrthogonalSlice.hessian (induced g z) (fun y => depth g (insertSlice z y)) p i j/N :=
  horizontal_ricci h i j

end Ricci5.LocalMetric.ShiftedSlice
