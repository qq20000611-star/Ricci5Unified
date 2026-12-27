import Ricci5.KummerRoughSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Shrink the test cube once before applying the local estimate.
The radius depends on the coefficient bounds, not on the sequence
index or any a priori derivative bound of the solution. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
open LocalMetric.ShiftedSlice Matrix
local notation "Γ" => christoffel
variable {m : MetricField} {v : E → E} {S : Set E} {α t L M r : ℝ}

variable {O : Set E} {o : E} {R U J η ε s : ℝ}

def AtCenter (m : MetricField) (r : ℝ) (o : E) (ε : ℝ) :=
  ∀ i k : I, |r*(m o)⁻¹ i k - (if i=k then 1 else 0)| ≤ ε

theorem radius_choice (ha : 0<α) (hs : 0<s) (he : 0<ε) (hη : 0<η) (L : ℝ) :
    ∃ R : ℝ, 0<R ∧ R≤s ∧ R≤1 ∧ 256*loss L*R≤η ∧ R^α*L≤(ε/2)*s^α := by
  have h₁ : ContinuousAt (fun z : ℝ => 256*loss L*z) 0 := by fun_prop
  have h₂ : ContinuousAt (fun z : ℝ => z^α*L) 0 :=
    (Real.continuousAt_rpow_const _ _ (Or.inr ha.le)).mul continuousAt_const
  have a := h₁.eventually (gt_mem_nhds (show 256*loss L*0<η by simpa using! hη))
  have b := h₂.eventually (gt_mem_nhds (show (0:ℝ)^α*L<(ε/2)*s^α by
    rw [Real.zero_rpow ha.ne',zero_mul]; positivity))
  have h : ∀ᶠ R : ℝ in 𝓝[>] 0, 0<R ∧ R<s ∧ R<1 ∧
      256*loss L*R<η ∧ R^α*L<(ε/2)*s^α :=
    by
      have lt : ∀ᶠ R in 𝓝 (0:ℝ), R<s := gt_mem_nhds hs
      have lt' : ∀ᶠ R in 𝓝 (0:ℝ), R<1 := gt_mem_nhds one_pos
      have pos : ∀ᶠ R : ℝ in 𝓝[>] 0, 0<R := self_mem_nhdsWithin
      exact pos.and ((lt.and (lt'.and (a.and b))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨R,hR,u,w,z,q⟩ := h.exists
  exact ⟨R,hR,u.le,w.le,z.le,q.le⟩

theorem ConnectionBounds.coeff (h : ConnectionBounds m r (closedBall o s) s α L)
    (hs : 0<s) (hR : 0<R) (sub : R≤s) (ha : 0<α) (he : 0<ε)
    (small : R^α*L≤(ε/2)*s^α) (close : AtCenter m r o (ε/2)) :
    CoefficientBounds (variation m r) o R α ε := by
  have inc := closedBall_subset_closedBall sub (x:=o)
  intro j k i
  have osc {x y : E} (hx : x∈closedBall o R) (hy : y∈closedBall o R) :
      R^α*|r*(m x)⁻¹ i k - r*(m y)⁻¹ i k| ≤ ε/2*‖x-y‖^α := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hs α)
    calc
      _ = R^α*(s^α*|r*(m x)⁻¹ i k - r*(m y)⁻¹ i k|) := by ring
      _ ≤ R^α*(L*‖x-y‖^α) := mul_le_mul_of_nonneg_left
        ((h.inverse i k).osc x (inc hx) y (inc hy)) (Real.rpow_nonneg hR.le _)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right small (Real.rpow_nonneg (norm_nonneg (x-y)) α)]
  by_cases hj : j=0
  · simp only [variation,hj,ite_true]
    constructor
    · intro x hx
      have b := osc hx (mem_closedBall_self hR.le)
      have d : ‖x-o‖≤R := by simpa [mem_closedBall,dist_eq_norm] using! hx
      have a := b.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) d ha.le)
        (half_pos he).le)
      rw [mul_comm (ε/2)] at a
      have w := le_of_mul_le_mul_left a (Real.rpow_pos_of_pos hR α)
      exact (abs_sub_le _ (r*(m o)⁻¹ i k) _).trans
        ((add_le_add w (close i k)).trans_eq (add_halves _))
    · intro x hx y hy
      rw [sub_sub_sub_cancel_right]
      exact (osc hx hy).trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (norm_nonneg _) _))
  · simp only [variation,if_neg hj,abs_zero,sub_zero,mul_zero]
    exact ⟨fun _ _ => he.le,fun _ _ _ _ => by positivity⟩

end SecondOrder
end Ricci5.Kummer.Schauder
