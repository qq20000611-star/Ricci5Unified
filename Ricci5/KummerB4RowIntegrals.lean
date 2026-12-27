import Ricci5.KummerB4Distances

/-! # Uniform scaled Hölder norm of the physical fibre integral -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
open MeasureTheory Real
variable {U I J : Type*} [MeasurableSpace U] {μ : Measure U} {α K : ℝ}

namespace Rows
variable {y : Rows I U J} 
variable [IsFiniteMeasure μ] {F : J → U → ℝ}
theorem integrate (e : 0 ≤ α) (g : y.Geometry μ K) (u : ∀ j, Integrable (F j) μ)
    (h : (y.samples α).Bound Scale.bill (observed F)) :
    H (y.large α) (y.weight α) (fun i => ∫ x, F (y.point i) x ∂μ) := by
  let C := H.cost h * y.inflation α
  have l : H.cost h ≤ C := le_mul_of_one_le_right (H.pos h).le (y.one _)
  have n := (H.pos h).le.trans l
  let M := max 1 (C * Annuli.fee K)
  have bound (i : I) : C * Annuli.fee K * ((y.p i).loss α * (y.p i).pricePair)
      ≤ M * y.weight α i :=
    mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg ((y.p i).loss_pos α).le (y.p i).pricePair_nonneg)
  refine ⟨M,le_max_left _ _,?_,?_⟩
  · intro i
    apply le_trans _ (bound i.1)
    apply ((g.shells _).integrated (H.pos h).le (supremum h i)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right l (Annuli.fee_nn g.constant))
      (le_mul_of_one_le_left (y.p _).pricePair_nonneg ((y.p _).loss_one e))
      (y.p _).pricePair_nonneg (mul_nonneg n (Annuli.fee_nn g.constant))
  intro i
  rw [←integral_sub (u _) (u _)]
  have r := (y.p i).loss_pos α
  have l₀ : 0 ≤ y.gap α i := (y.large α).nonneg i
  have d (x : U) : ‖F (y.point (i,true)) x - F (y.point (i,false)) x‖ ≤
      C * ((y.p i).loss α * y.gap α i) * (y.r i x).bill := by
    rw [mul_right_comm C]
    exact (local_pair h e i x).trans (mul_le_mul_of_nonneg_left (factor g e i x)
      (mul_nonneg n (y.r i x).bill_pos.le))
  apply ((g.shells i).integrated (mul_nonneg n (mul_nonneg r.le l₀)) d).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (bound i) l₀)
  exact le_of_eq (by ring)
end Rows
end Testing

end Ricci5.Kummer.Residual
