import Ricci5.SliceTangentSymbols
import Ricci5.SliceLapseDerivative

/-! Tangential contraction of the ambient Riemann tensor, including
the two products of Christoffel symbols with a normal index. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.OrthogonalSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {N : CoordinateSpace (d+1) → ℝ} {x : CoordinateSpace (d+1)}

def fibreRicci (g : CoordinateSpace d → CoordinateMatrix d) (p : CoordinateSpace d)
    (i j : Fin d) := ∑ k, riemann g p k i k j

def square (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (x : CoordinateSpace (d+1)) :=
  strain g x * raised g x

namespace Block
variable {z : ℝ} {p : CoordinateSpace d}

theorem square_commutes (h : Block g N x) (i j : Fin d) :
    square g x i j=square g x j i := by
  have e (a b : Fin d) : square g x a b=dualPair (tangents (g x))
      (fun k => strain g x a k) (fun k => strain g x b k) := by
    rw [square,raised,Matrix.mul_apply,dualPair]
    simp only [dotProduct,Matrix.mulVec,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      congr 1
      exact Finset.sum_congr rfl fun l _ => by rw [h.strain_symm l b]
  rw [e,e,dualPair_symm (tangents_posDef h.regular.at_point)]

theorem tangent_riemann (h : Block g N (insertSlice z p)) (k i j : Fin d) :
    let x := insertSlice z p
    riemann g x k.succ i.succ k.succ j.succ =
      riemann (induced g z) p k i k j +
        (strain g x i k*raised g x k j-strain g x i j*raised g x k k)/(4*N x^2) := by
  dsimp only
  rw [riemann,riemann,Fin.sum_univ_succ,h.fibre_d,h.fibre_d]
  simp only [h.fibre]
  rw [h.normal_tan_eq,h.normal_tan_eq,h.symm k.succ k.succ 0,
    h.symm k.succ j.succ 0,h.mixed,h.mixed,h.strain_symm j i,h.strain_symm k i]
  ring

theorem tangent_sum (h : Block g N (insertSlice z p)) (i j : Fin d) :
    let x := insertSlice z p
    (∑ k : Fin d, riemann g x k.succ i.succ k.succ j.succ)=
      fibreRicci (induced g z) p i j +
        (square g x i j-strain g x i j*trace (raised g x))/(4*N x^2) := by
  dsimp only
  simp only [h.tangent_riemann,Finset.sum_add_distrib,← Finset.sum_div,
    Finset.sum_sub_distrib,← Finset.mul_sum,fibreRicci,square,Matrix.mul_apply,trace,diag_apply]

end Block

end Ricci5.LocalMetric.OrthogonalSlice
