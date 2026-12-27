import Ricci5.ShiftedSliceNormal

/-! Metric compatibility applied to the actual, unnormalized normal
field. Differentiating its lowered components isolates the two
Christoffel contractions which contain derivatives of the shift. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def along (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) (i : Fin (d+1)) : CoordinateSpace (d+1) :=
  fun k => ∑ j, Γ g x k i j * normal (g x) j

def nabla (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) (i : Fin (d+1)) : CoordinateSpace (d+1) :=
  fun k => D (fun y => normal (g y) k) i x + along g x i k

@[simp] theorem nabla_zero (i : Fin (d+1)) : nabla g x i 0=along g x i 0 := by
  simp [nabla]

theorem gamma_symm (h : RegularAt g x) (a i j : Fin (d+1)) :
    Γ g x a i j=Γ g x a j i := by
  have e : (fun k => Γ g x k i j)=(fun k => Γ g x k j i) := by
    rw [gamma_vec,gamma_vec]
    exact congrArg _ (funext fun k => firstKind_symmetric h k i j)
  exact congrFun e a

theorem contract_normal {G : CoordinateMatrix (d+1)} (h : G.PosDef)
    (v : CoordinateSpace (d+1)) :
    (∑ k, (G *ᵥ v) k*normal G k)=lapse G^2*v 0 := by
  have e : (∑ k, (G *ᵥ v) k*normal G k)=(G *ᵥ normal G) ⬝ᵥ v := by
    simp only [mulVec,dotProduct,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [real_metric_symm h k j]; ring
  rw [e,lower_normal h,single_dotProduct]

theorem symbol_normal (h : RegularAt g x) (i j : Fin (d+1)) :
    (∑ k, firstKind g x k i j*normal (g x) k)=depth g x^2*Γ g x 0 i j := by
  have e : g x *ᵥ (fun l => Γ g x l i j)=fun k => firstKind g x k i j :=
    funext fun k => lower_gamma h.at_point k i j
  have a := contract_normal h.at_point (fun l => Γ g x l i j)
  rw [e] at a
  exact a

theorem lower_derivative (h : RegularAt g x) (i j : Fin (d+1)) :
    D (fun y => (g y *ᵥ normal (g y)) j) i x =
      (g x *ᵥ nabla g x i) j + depth g x^2*Γ g x 0 i j := by
  have a (k) := (h.smooth j k).differentiableAt (by norm_num)
  have e : (∑ k, firstKind g x j i k*normal (g x) k)=
      ∑ l, g x j l*along g x i l := by
    simp only [← lower_gamma h.at_point,along,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  change D (fun y => ∑ k,g y j k*normal (g y) k) i x=_
  rw [partial_sum_at (f:=fun k y => g y j k * normal (g y) k)
    (fun k => (a k).mul (normal_diff h k))]
  simp only [partial_mul_at (a _) (normal_diff h _),metric_derivative h,add_mul,
    Finset.sum_add_distrib,e,symbol_normal h,Matrix.mulVec,dotProduct,nabla,mul_add]
  ring

end Ricci5.LocalMetric.ShiftedSlice
