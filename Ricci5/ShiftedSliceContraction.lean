import Ricci5.ShiftedSliceRicci

/-! Contract the first skew pair against the actual normal. This
computes both missing blocks of Ricci without transforming the chart. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def curvatureNormal (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) (a b : Fin (d+1)) : CoordinateSpace (d+1) :=
  fun l => ∑ u, riemann g x l u a b * normal (g x) u

def normalRow (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) (j : Fin (d+1)) :=
  ∑ u, OrthogonalSlice.fibreRicci g x u j * normal (g x) u

def normalNormal (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) :=
  ∑ j, normalRow g x j * normal (g x) j

theorem lower_curvature_normal (h : RegularAt g x) (k a b : Fin (d+1)) :
    (g x *ᵥ curvatureNormal g x a b) k =
      -(depth g x ^ 2 * riemann g x 0 k a b) := by
  have eq : (g x *ᵥ curvatureNormal g x a b) k =
      ∑ u, lowered g x k u a b * normal (g x) u := by
    simp only [Matrix.mulVec,dotProduct,curvatureNormal,lowered,Finset.mul_sum,
      Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [eq]
  simp only [show ∀ u, lowered g x k u a b= -lowered g x u k a b from
    fun u => lowered_skew_first h k u a b,neg_mul,Finset.sum_neg_distrib]
  exact congrArg Neg.neg (contract_normal h.at_point (fun l => riemann g x l k a b))

theorem curvature_normal_tangent (h : RegularAt g x) (a b : Fin (d+1)) :
    curvatureNormal g x a b 0=0 := by
  have t := contract_normal h.at_point (curvatureNormal g x a b)
  simp only [lower_curvature_normal h,neg_mul,Finset.sum_neg_distrib,
    mul_assoc,← Finset.mul_sum] at t
  have n : 0 < depth g x := lapse_pos h.at_point
  change -(depth g x ^ 2 * curvatureNormal g x a b 0) =
    depth g x ^ 2 * curvatureNormal g x a b 0 at t
  exact (mul_eq_zero.mp (show depth g x ^ 2 * curvatureNormal g x a b 0=0 by linarith)).resolve_left
    (pow_ne_zero _ n.ne')

theorem curvature_normal_succ (h : RegularAt g x) (a b : Fin (d+1)) (k : Fin d) :
    curvatureNormal g x a b k.succ =
      -(depth g x ^ 2 * ∑ l, (tangents (g x))⁻¹ k l * riemann g x 0 l.succ a b) := by
  have t := congrFun (horizontal_inverse h.at_point (curvatureNormal g x a b)) k
  rw [horizontal,curvature_normal_tangent h,mul_zero,add_zero] at t
  rw [t,Matrix.mulVec,dotProduct,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [tailCov,lower_curvature_normal h]
  ring

theorem normal_row_eq (h : RegularAt g x) (j : Fin (d+1)) :
    normalRow g x j =
      -(depth g x^2 * ∑ k : Fin d, ∑ l, (tangents (g x))⁻¹ k l *
         riemann g x 0 l.succ k.succ j) := by
  have e : normalRow g x j=∑ a, curvatureNormal g x a j a := by
    simp only [normalRow,OrthogonalSlice.fibreRicci,Finset.sum_mul,curvatureNormal]
    rw [Finset.sum_comm]
  rw [e,Fin.sum_univ_succ,curvature_normal_tangent h,zero_add]
  simp only [curvature_normal_succ h,Finset.sum_neg_distrib,← Finset.mul_sum]

theorem curvature_swap (a b i j : Fin (d+1)) :
    riemann g x a b i j= -riemann g x a b j i := by
  simp only [riemann,Finset.sum_sub_distrib]
  ring

theorem normal_normal_eq (h : RegularAt g x) :
    normalNormal g x=depth g x ^ 2 *
      ∑ k : Fin d, ∑ l, (tangents (g x))⁻¹ k l * transverse g x l k := by
  simp only [normalNormal,normal_row_eq h,neg_mul,Finset.sum_neg_distrib,
    Finset.sum_mul,mul_assoc,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [transverse,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [curvature_swap]
  ring

end Ricci5.LocalMetric.ShiftedSlice
