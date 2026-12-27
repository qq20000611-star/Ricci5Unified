import Ricci5.SliceTangentSymbols
import Ricci5.SliceLapseDerivative

/-! The fibre Hessian of the lapse is the actual Hessian on
the induced metric, not an extra scalar field. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.OrthogonalSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {N : CoordinateSpace (d+1) → ℝ} {x : CoordinateSpace (d+1)}

def hessian (g : CoordinateSpace d → CoordinateMatrix d) (n : CoordinateSpace d → ℝ)
    (p : CoordinateSpace d) (i j : Fin d) :=
  D (fun y => D n i y) j p - ∑ k, Γ g p k j i*D n k p

namespace Block
variable {z : ℝ} {p : CoordinateSpace d} (h : Block g N (insertSlice z p))
include h

theorem fibre_hessian (i j : Fin d) :
    let x := insertSlice z p
    hessian (induced g z) (fun y => N (insertSlice z y)) p i j =
      D (fun y => D N i.succ y) j.succ x - ∑ k : Fin d, Γ g x k.succ j.succ i.succ*D N k.succ x := by
  have e : (fun y => D (fun q => N (insertSlice z q)) i y)=ᶠ[𝓝 p]
      fun y => D N i.succ (insertSlice z y) := by
    filter_upwards [(insertSlice_smooth z).continuous.continuousAt.eventually h.near] with y a
    exact partial_slice (a.smooth.differentiableAt (by norm_num)) i
  dsimp only
  rw [hessian,partial_germ_eq e,partial_slice (SpatialJet.partial_differentiable h.smooth i.succ)]
  simp only [h.fibre,partial_slice (h.smooth.differentiableAt (by norm_num))]

theorem normal_products (i j k : Fin d) :
    let x := insertSlice z p
    Γ g x k.succ j.succ i.succ*Γ g x 0 0 k.succ -
      Γ g x k.succ 0 i.succ*Γ g x 0 j.succ k.succ =
      Γ g x k.succ j.succ i.succ*D N k.succ x/N x +
      strain g x j k*raised g x k i/(4*N x^2) := by
  dsimp only
  rw [h.normal_mixed_eq,h.mixed,h.normal_tan_eq]
  ring

theorem normal_terms (i j : Fin d) :
    let x := insertSlice z p
    D (fun y => Γ g y 0 j.succ i.succ) 0 x - D (fun y => Γ g y 0 0 i.succ) j.succ x +
      (Γ g x 0 j.succ i.succ*Γ g x 0 0 0 - Γ g x 0 0 i.succ*Γ g x 0 j.succ 0) =
    -D (fun y => strain g y i j) 0 x / (2*N x^2) + strain g x i j*D N 0 x/(2*N x^3)
      - D (fun y => D N i.succ y) j.succ x/N x := by
  have e : (fun y => strain g y j i)=ᶠ[𝓝 (insertSlice z p)] fun y => strain g y i j :=
    h.near.mono fun _ a => a.strain_symm j i
  dsimp only
  rw [h.axial_derivative,h.tangent_derivative,h.normal_tan_eq,h.symm 0 j.succ 0,
    h.normal_mixed_eq,h.normal_mixed_eq,h.normal_mixed_eq,partial_germ_eq e,h.strain_symm j i]
  ring

end Block

end Ricci5.LocalMetric.OrthogonalSlice
