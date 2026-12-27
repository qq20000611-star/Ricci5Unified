import Ricci5.ShiftedSliceContraction

/-! Codazzi in adapted coordinates for arbitrary lapse and shift.
K is the actual second fundamental form of the fibre. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def covK (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (z : ℝ) (p : CoordinateSpace d) (i j k : Fin d) :=
  D (fun q => secondForm g (insertSlice z q) j k) i p -
    (∑ l, Γ (induced g z) p l i j * secondForm g (insertSlice z p) l k) -
    ∑ l, Γ (induced g z) p l i k * secondForm g (insertSlice z p) j l

theorem K_symbol (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) (j k : Fin d) :
    secondForm g x j k= -(depth g x * Γ g x 0 j.succ k.succ) := by
  have t := congrFun (gamma_vec g x j.succ k.succ) 0
  rw [secondForm,normalCoeff,← t,depth,lapse]
  ring

theorem normal_product (h : RegularAt g (insertSlice z p)) (i j k : Fin d) :
    let x := insertSlice z p
    depth g x * (∑ a, Γ g x a j.succ k.succ * Γ g x 0 i.succ a) =
      D (depth g) i.succ x * Γ g x 0 j.succ k.succ -
      ∑ l, Γ (induced g z) p l j k * secondForm g x i l := by
  dsimp only
  let x := insertSlice z p
  have u : (fun a => Γ g x a j.succ k.succ) ⬝ᵥ (fun a => Γ g x 0 i.succ a) =
      along g x i.succ 0 * Γ g x 0 j.succ k.succ +
        ∑ l : Fin d, Γ g x 0 i.succ l.succ * Γ (induced g z) p l j k := by
    rw [dotProduct_comm,resolve (g x)]
    refine congrArg (fun v => along g x i.succ 0 * Γ g x 0 j.succ k.succ + v) ?_
    exact Finset.sum_congr rfl fun l _ => by rw [horizontal_symbol h]; rfl
  rw [show (∑ a, Γ g x a j.succ k.succ * Γ g x 0 i.succ a) = _ from u,
    along_zero h,mul_add,sub_eq_add_neg]
  congr 1
  · have r : 0<depth g (insertSlice z p) := lapse_pos h.at_point
    unfold x
    field_simp
  · rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [K_symbol]; ring

theorem K_derivative (h : RegularAt g (insertSlice z p)) (i j k : Fin d) :
    let x := insertSlice z p
    D (fun q => secondForm g (insertSlice z q) j k) i p =
      -(D (depth g) i.succ x * Γ g x 0 j.succ k.succ +
        depth g x * D (fun y => Γ g y 0 j.succ k.succ) i.succ x) := by
  dsimp only
  have u : DifferentiableAt ℝ (fun y => secondForm g y j k) (insertSlice z p) := by
    simp_rw [K_symbol]
    exact ((depth_diff h).mul (gamma_diff h _ _ _)).neg
  rw [partial_slice u]
  simp_rw [K_symbol]
  have v {f : CoordinateSpace (d+1) → ℝ} : D (fun y => -f y) i.succ (insertSlice z p) =
      -D f i.succ (insertSlice z p) := by
    simp only [partialDeriv,fderiv_fun_neg,ContinuousLinearMap.neg_apply]
  rw [v,partial_mul_at (depth_diff h) (gamma_diff h _ _ _)]

theorem codazzi (h : RegularAt g (insertSlice z p)) (i j k : Fin d) :
    let x := insertSlice z p
    depth g x * riemann g x 0 k.succ i.succ j.succ =
      covK g z p j i k - covK g z p i j k := by
  dsimp only
  rw [riemann,Finset.sum_sub_distrib,mul_add,mul_sub,mul_sub (depth g _),
    normal_product h,normal_product h,covK,covK,K_derivative h,K_derivative h]
  have e : (fun l => Γ (induced g z) p l j i) = (fun l => Γ (induced g z) p l i j) := by
    rw [gamma_vec,gamma_vec]
    exact congrArg _ (funext fun l => firstKind_symmetric h.induced l j i)
  have w : (∑ l, Γ (induced g z) p l j i * secondForm g (insertSlice z p) l k)=
      ∑ l, Γ (induced g z) p l i j * secondForm g (insertSlice z p) l k :=
    Finset.sum_congr rfl fun l _ => congrArg (fun v => v*secondForm g (insertSlice z p) l k) (congrFun e l)
  rw [w]
  ring

theorem mixed_ricci (h : RegularAt g (insertSlice z p)) (j : Fin d) :
    let x := insertSlice z p
    normalRow g x j.succ=depth g x *
      ∑ i, ∑ k, (tangents (g x))⁻¹ i k * (covK g z p i j k-covK g z p j i k) := by
  dsimp only
  rw [normal_row_eq h]
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [show covK g z p i j k-covK g z p j i k =
    -(depth g (insertSlice z p)*riemann g (insertSlice z p) 0 k.succ i.succ j.succ) by
      rw [codazzi h]; ring]
  ring

end Ricci5.LocalMetric.ShiftedSlice
