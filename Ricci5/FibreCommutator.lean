import Ricci5.FibreCovector

/-! Direct commutation of two covariant derivatives. The minus sign
is for the lower covector index. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric fibreRicci)
variable {b W : CoordinateSpace d → CoordinateSpace d}

theorem connection_product (g : CoordinateSpace d → CoordinateMatrix d)
    (b : CoordinateSpace d → CoordinateSpace d) (q : CoordinateSpace d) (i j k : Fin d) :
    (∑ l, Γ g q l i k * gradOne g b q j l) =
      (∑ l, Γ g q l i k * D (fun y => b y l) j q) -
      (∑ l, (∑ a, Γ g q a i k * Γ g q l j a) * b q l) := by
  simp only [gradOne,connOne,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,
    Finset.sum_mul,mul_assoc]
  congr 1
  rw [Finset.sum_comm]

theorem riemann_on_one (h : RegularAt g q)
    (r : ∀ i, ContDiffAt ℝ 2 (fun y => b y i) q) (i j k : Fin d) :
    nablaTensor g (gradOne g b) q i j k - nablaTensor g (gradOne g b) q j i k =
      -(∑ l, riemann g q l k i j * b q l) := by
  have a : (∑ l, Γ g q l i j * gradOne g b q l k) =
      ∑ l, Γ g q l j i * gradOne g b q l k :=
    Finset.sum_congr rfl fun l _ => by rw [fibre_symbol_symm h l i j]
  rw [nablaTensor,nablaTensor,grad_deriv h r,grad_deriv h r,a,
    connection_product,connection_product,partials_commute (r k) i j]
  simp only [riemann,Finset.sum_sub_distrib,sub_mul,add_mul,Finset.sum_add_distrib]
  ring

theorem lower_commuted (h : RegularAt g q) (W : CoordinateSpace d → CoordinateSpace d)
    (i j k : Fin d) :
    -(∑ l, riemann g q l k i j * lowerField g W q l) =
      ∑ t, lowered g q k t i j * W q t := by
  have a : (∑ l, riemann g q l k i j * lowerField g W q l) =
      ∑ t, lowered g q t k i j * W q t := by
    simp only [lowerField,Matrix.mulVec,dotProduct,lowered,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by
      rw [real_metric_symm h.at_point l t]; ring
  rw [a,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [lowered_skew_first h t k]; ring

theorem contracted_commutator (h : RegularAt g q)
    (a : ∀ i, ContDiffAt ℝ 2 (fun y => W y i) q) (j : Fin d) :
    (∑ i, ∑ k, (g q)⁻¹ i k *
      (nablaTensor g (gradOne g (lowerField g W)) q i j k -
       nablaTensor g (gradOne g (lowerField g W)) q j i k)) =
      ∑ t, fibreRicci g q t j * W q t := by
  have b (i : Fin d) :
      (∑ k, (g q)⁻¹ i k * (∑ t, lowered g q k t i j * W q t)) =
        ∑ t, riemann g q i t i j * W q t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [← mul_assoc,← Finset.sum_mul,recover_riemann h]
  simp only [riemann_on_one h (lower_c2 h a),lower_commuted h,b,fibreRicci,Finset.sum_mul]
  rw [Finset.sum_comm]

end Ricci5.LocalMetric.ShiftedSlice
