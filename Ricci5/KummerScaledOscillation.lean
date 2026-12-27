import Ricci5.KummerVariableInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The component sup norm on a four dimensional box gives a scaled
oscillation bound. The argument keeps the box radius in physical units. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv

theorem op_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : E →L[ℝ] V) {B : ℝ} (hn : 0≤B)
    (h : ∀ i : I, ‖L (Pi.single i 1)‖≤B) : ‖L‖≤4*B := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  have he : v=∑ i, v i • (Pi.single i 1 : E) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  calc
    ‖L v‖ = ‖∑ i, v i • L (Pi.single i 1)‖ := by
      conv_lhs => rw [he,map_sum]
      simp only [map_smul]
    _ ≤ ∑ i, ‖v i • L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, ‖v‖*B := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem compare_scale {t α d : ℝ} (ht : 0<t) (ha : 0<α) (ha' : α<1)
    (hd : 0≤d) (hle : d≤t) : t^α*d ≤ t*d^α := by
  have h := small_power (div_nonneg hd ht.le) ((div_le_one ht).mpr hle) ha ha'.le
  rw [Real.div_rpow hd ht.le] at h
  have z := (div_le_div_iff₀ ht (Real.rpow_pos_of_pos ht α)).mp h
  rwa [mul_comm (t^α),mul_comm t]

theorem scalar_lip {p q : E} {f : E → ℝ} {S : Set E} {B : ℝ}
    (cv : Convex ℝ S) (hB : 0≤B) (hd : ∀ x∈S, DifferentiableAt ℝ f x)
    (h : ∀ i x, x ∈ S → |D f i x| ≤ B) (hp : p∈S) (hq : q∈S) :
    |f p-f q| ≤ 4*B*‖p-q‖ :=
  cv.norm_image_sub_le_of_norm_fderiv_le hd
    (fun x hx => op_le _ hB (fun i => h i x hx)) hq hp

theorem gradient_osc {t α B : ℝ} {c : E} {f : E → ℝ}
    (ht : 0<t) (ha : 0<α) (ha' : α<1) (hB : 0≤B)
    (hd : ∀ p∈closedBall c (t/2), DifferentiableAt ℝ f p)
    (hb : ∀ i p, p∈closedBall c (t/2) → (2*t)*|D f i p|≤B/t)
    {p q : E} (hp : p∈closedBall c (t/2)) (hq : q∈closedBall c (t/2)) :
    t^(1+α)*|f p-f q| ≤ (2*B)*‖p-q‖^α := by
  have h : ‖p-q‖ ≤ t := by
    rw [←dist_eq_norm]
    linarith [dist_triangle_right p q c,mem_closedBall.mp hp,mem_closedBall.mp hq]
  have lip := scalar_lip (convex_closedBall c (t/2)) (show 0≤B/t/(2*t) by positivity)
    hd (fun i x hx => (le_div_iff₀' (by positivity)).mpr (hb i x hx)) hp hq
  calc
    _ ≤ t^(1+α)*(4*(B/t/(2*t))*‖p-q‖) := mul_le_mul_of_nonneg_left lip (Real.rpow_nonneg ht.le _)
    _ = (2*B/t)*(t^α*‖p-q‖) := by rw [Real.rpow_add ht,Real.rpow_one]; field_simp; ring
    _ ≤ (2*B/t)*(t*‖p-q‖^α) := mul_le_mul_of_nonneg_left
      (compare_scale ht ha ha' (norm_nonneg _) h) (by positivity)
    _ = _ := by field_simp

end SecondOrder
end Ricci5.Kummer.Schauder
