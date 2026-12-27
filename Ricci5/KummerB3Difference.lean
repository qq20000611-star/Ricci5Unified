import Ricci5.KummerB3Covariant

/-! # Koszul identity for any torsion-free reference connection -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
variable {C : Connection}

theorem shift_koszul (h : RegularAt g x) (r : ∀ i j k, C x i j k = C x j i k)
    (i j l : D) :
    koszul (grad C g x) i j l = 2 * (firstKind g x l i j - ∑ k, g x l k*C x i j k) := by
  have e : (∑ k, (C x i j k * g x k l + C x i l k * g x j k)) +
      (∑ k, (C x j i k * g x k l + C x j l k * g x i k)) -
      (∑ k, (C x l i k * g x k j + C x l j k * g x i k)) =
      2 * ∑ k, g x l k * C x i j k := by
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [r j i, r l i, r l j, real_metric_symm h.at_point k l,real_metric_symm h.at_point j k]
    ring
  simp only [koszul,grad_apply,firstKind]
  linarith only [e]

theorem shifted (h : RegularAt g x) (r : ∀ i j k, C x i j k = C x j i k)
    (i j k : D) :
    gamma (g x)⁻¹ (grad C g x) i j k = LC g x i j k - C x i j k := by
  let v := fun l => LC g x i j l - C x i j l
  have a (l) : koszul (grad C g x) i j l = 2 * (g x *ᵥ v) l := by
    rw [shift_koszul h r,← lower_gamma h.at_point]
    simp only [v,LC,Matrix.mulVec,dotProduct,mul_sub,Finset.sum_sub_distrib]
  calc
    _ = ((g x)⁻¹ *ᵥ (g x *ᵥ v)) k := by
      rw [gamma,Finset.sum_div]
      change _ = ∑ l, (g x)⁻¹ k l * (g x *ᵥ v) l
      apply Finset.sum_congr rfl
      intro l _
      rw [a]
      ring
    _ = _ := by rw [Matrix.mulVec_mulVec,left_inv h,one_mulVec]

theorem grad_lc (h : RegularAt g x) : grad (LC g) g x = 0 := by
  funext a
  ext i j
  rw [grad_apply,metric_derivative h,← lower_gamma h.at_point,← lower_gamma h.at_point,
    ← Finset.sum_add_distrib]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro l _
  rw [real_metric_symm h.at_point l j]
  unfold LC
  ring

theorem lower_raised (h : RegularAt g x) (r : Smooth C x) (A : D → D → D → ℝ)
    (e : ∀ i j k, A i j k = LC g x i j k - C x i j k) (l : D) :
    ∑ k, g x l k * (∑ i, ∑ j, (g x)⁻¹ i j * A i j k) =
      deturck (g x)⁻¹ (grad C g x) l := by
  simp_rw [e,← shifted h r.symm.self_of_nhds]
  exact deturck_dual (right_inv h) _ _

end Ricci5.Kummer.Projection.Tensor.Coordinate
