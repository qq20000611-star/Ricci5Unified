import Ricci5.KummerGradientAbsorption
import Ricci5.KummerBoxAlgebra

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform order zero and order one bounds on all inner boxes,
with a single power of t in the denominator. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
variable {O : Set E} {o c : E} {R t α A U F δ η ε K : ℝ}
  {u : I → E → ℝ} {a : Coefficients}

theorem grad_box (fit : Fits o R c t) (ha : 0<α) (hb : α<1)
    (H : InteriorBounds (chartGrad u) o R α A) (j i : I) :
    Box (closedBall c (2*t)) t α (chartGrad u j i) (16*A/t) := by
  have ht := fit.1
  have hA := H.1
  have inc : closedBall c (2*t) ⊆ closedBall c (3*t) := closedBall_subset_closedBall (by linarith)
  have h := H.enlarge fit ha hb j i
  refine ⟨by positivity,fun x hx => (le_div_iff₀' ht).mpr (h.1 x (inc hx)),?_⟩
  intro x hx y hy
  have z := h.2 x (inc hx) y (inc hy)
  rw [Real.rpow_add ht,Real.rpow_one] at z
  rw [div_mul_eq_mul_div,le_div_iff₀' ht,←mul_assoc]
  exact z

theorem LocalField.value_box (h : LocalField O o R U u) (fit : Fits o R c t)
    (ha : 0<α) (hb : α<1) (H : InteriorBounds (chartGrad u) o R α A) (j : I) :
    Box (closedBall c (2*t)) t α (u j) (2*U+64*A) := by
  have ht := fit.1
  have hA := H.1
  have hu := h.nonneg
  refine ⟨by positivity,fun x hx => (h.bound j x (inside_double fit hx)).trans (by linarith),?_⟩
  intro x hx y hy
  have hq := Real.rpow_nonneg (norm_nonneg (x-y)) α
  by_cases hd : ‖x-y‖≤t
  · have lip := scalar_lip (convex_closedBall c (2*t)) (show 0≤16*A/t by positivity)
      (fun _ hz => h.diff j (inside_double fit hz))
      (fun i z hz => (grad_box fit ha hb H j i).sup z hz) hx hy
    calc
      _ ≤ t^α*(4*(16*A/t)*‖x-y‖) := mul_le_mul_of_nonneg_left lip (Real.rpow_nonneg ht.le _)
      _ = (64*A/t)*(t^α*‖x-y‖) := by ring
      _ ≤ (64*A/t)*(t*‖x-y‖^α) :=
        mul_le_mul_of_nonneg_left (compare_scale ht ha hb (norm_nonneg _) hd) (by positivity)
      _ = (64*A)*‖x-y‖^α := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hq
  · have b := (abs_sub _ _).trans (add_le_add (h.bound j x (inside_double fit hx))
      (h.bound j y (inside_double fit hy)))
    rw [mul_comm (2*U+64*A)]
    exact mul_le_mul (Real.rpow_le_rpow ht.le (le_of_not_ge hd) ha.le)
      (b.trans (by linarith)) (abs_nonneg _) hq

theorem LocalField.boxes (h : LocalField O o R U u) (hr : R≤1) (fit : Fits o R c t)
    (ha : 0<α) (hb : α<1) (H : InteriorBounds (chartGrad u) o R α A) :
    ∀ j, Box (closedBall c (2*t)) t α (u j) (64*(U+A)/t) ∧
      ∀ i, Box (closedBall c (2*t)) t α (chartGrad u j i) (64*(U+A)/t) := by
  intro j
  have hA := H.1
  have hu := h.nonneg
  have ht := fit.1
  refine ⟨(h.value_box fit ha hb H j).mono ?_,fun i => (grad_box fit ha hb H j i).mono
    (div_le_div_of_nonneg_right (by linarith) ht.le)⟩
  rw [le_div_iff₀ ht]
  exact (mul_le_of_le_one_right (by positivity) (fit.radius.trans hr)).trans (by linarith)

end SecondOrder
end Ricci5.Kummer.Schauder
