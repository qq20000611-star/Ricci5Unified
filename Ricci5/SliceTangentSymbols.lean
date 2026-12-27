import Ricci5.SliceNormalSymbols

/-! The spatial and mixed Christoffel symbols of the orthogonal
splitting. The tangential Christoffel derivatives are computed by
restricting actual coordinate functions to the fibre. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.OrthogonalSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {N : CoordinateSpace (d+1) → ℝ} {x : CoordinateSpace (d+1)}

namespace Block
variable (h : Block g N x)
include h

theorem lower_tangent (a : Fin d) (i j : Fin (d+1)) :
    ∑ b : Fin d, tangents (g x) a b * Γ g x b.succ i j =
      firstKind g x a.succ i j := by
  have e := lower_gamma (g:=g) (x:=x) h.regular.at_point a.succ i j
  rw [Fin.sum_univ_succ,h.reverse,zero_mul,zero_add] at e
  exact e

theorem tangent (i j : Fin (d+1)) (k : Fin d) :
    Γ g x k.succ i j =
      ((tangents (g x))⁻¹ *ᵥ (fun a : Fin d => firstKind g x a.succ i j)) k := by
  let u : CoordinateSpace d := fun a => Γ g x a.succ i j
  have e : tangents (g x) *ᵥ u=(fun a => firstKind g x a.succ i j) :=
    funext fun a => h.lower_tangent a i j
  rw [← e,mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (tangents_posDef h.regular.at_point).det_pos.ne'),one_mulVec]

theorem mixed (i k : Fin d) : Γ g x k.succ 0 i.succ=raised g x k i/2 := by
  have e (a : Fin d) : firstKind g x a.succ 0 i.succ= (1/2:ℝ)*strain g x a i := by
    rw [firstKind,h.cross_d,h.cross_d,h.strain_symm a i,strain]
    ring
  rw [h.tangent,raised,Matrix.mul_apply]
  simp only [Matrix.mulVec,dotProduct,e,Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

variable {z : ℝ} {p : CoordinateSpace d}
omit h in
theorem fibre (h : Block g N (insertSlice z p)) (k i j : Fin d) :
    Γ g (insertSlice z p) k.succ i.succ j.succ=Γ (induced g z) p k i j := by
  rw [h.tangent]
  have e (a : Fin d) := (firstKind_induced h.regular a i j).symm
  simp only [e]
  exact (congrFun (gamma_vec (induced g z) p i j) k).symm

omit h in
theorem fibre_d (h : Block g N (insertSlice z p)) (k i j l : Fin d) :
    D (fun y => Γ g y k.succ i.succ j.succ) l.succ (insertSlice z p)=
      D (fun q => Γ (induced g z) q k i j) l p := by
  rw [← partial_slice (z:=z) (p:=p) (gamma_diff h.regular k.succ i.succ j.succ)]
  exact partial_germ_eq (((insertSlice_smooth z).continuous.continuousAt.eventually
    h.near).mono fun _ e => e.fibre k i j) l

end Block

end Ricci5.LocalMetric.OrthogonalSlice
