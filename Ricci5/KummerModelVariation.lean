import Ricci5.KummerHolomorphic
import Ricci5.KummerCoreShift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Work in complex coordinates on the model, then return to
the real test norm. The values of F need not be uniformly bounded. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm EHMaximum.RealChart Schauder

theorem model_variation {ρ M : ℝ} (hr : 0 < ρ) (hm : 0 < M) :
    ∃ θ K : ℝ, 0 < θ ∧ 0 < K ∧ ∀ {h : ℝ} {x z : E}, 0 < h → h ≤ 1 →
      ‖x-z‖ < θ*h →
      let X := ComplexChart.physical x
      let Z := ComplexChart.physical z
      Z ∈ ball X (ρ*h) ∧ ∀ (F : C2 → C2) (G : C2 → (C2 →L[ℂ] C2)),
        (∀ y ∈ ball X (ρ*h), DifferentiableAt ℂ F y ∧ ‖fderiv ℂ F y‖ ≤ M ∧
          DifferentiableAt ℂ G y ∧ ‖G y‖ ≤ M) →
        ‖G X‖ ≤ K ∧ h*‖G X - G Z‖ ≤ K*‖x-z‖ ∧
        h*‖coord (F X) - coord (F Z)‖ ≤ K*‖x-z‖ := by
  let A := ‖ComplexChart.physical‖ + 1
  let Q := coord.toContinuousLinearMap
  let K := max M (max (2*M*A/ρ) (‖Q‖*(M*A)))
  have hA : 0 < A := by unfold A; positivity
  have hK : M ≤ K := le_max_left _ _
  refine ⟨ρ/A,K,div_pos hr hA,hm.trans_le hK,?_⟩
  intro h x z hh one small X Z
  have move : ‖X-Z‖ ≤ A*‖x-z‖ := by
    unfold X Z
    rw [← map_sub]
    exact (ComplexChart.physical.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have mem : Z ∈ ball X (ρ*h) := by
    rw [mem_ball_iff_norm,norm_sub_rev]
    apply move.trans_lt
    exact (mul_lt_mul_of_pos_left small hA).trans_eq (by rw [← mul_assoc,mul_div_cancel₀ _ hA.ne'])
  refine ⟨mem,?_⟩
  intro F G b
  have pos := mul_pos hr hh
  have here : X ∈ ball X (ρ*h) := mem_ball_self pos
  refine ⟨(b X here).2.2.2.trans hK,?_,?_⟩
  · have osc := holomorphic_variation_ball (F:=G) pos
      (fun y hy => (b y hy).2.2.1) (fun y hy => (b y hy).2.2.2) (mem_ball_iff_norm.mp mem)
    rw [norm_sub_rev (G Z),norm_sub_rev Z,mul_assoc] at osc
    have mid : h*‖G X-G Z‖ ≤ (2*M*A/ρ)*‖x-z‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀' hr,mul_assoc (2*M)]
      exact osc.trans (mul_le_mul_of_nonneg_left move (by positivity))
    exact mid.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · have d : ‖F X-F Z‖ ≤ M*‖X-Z‖ :=
      (convex_ball X (ρ*h)).norm_image_sub_le_of_norm_fderiv_le
        (𝕜:=ℂ) (fun y hy => (b y hy).1) (fun y hy => (b y hy).2.1) mem here
    rw [← map_sub]
    apply (mul_le_of_le_one_left (norm_nonneg _) one).trans
    apply (Q.le_opNorm _).trans
    have fd := d.trans (mul_le_mul_of_nonneg_left move hm.le)
    rw [← mul_assoc] at fd
    have bound := mul_le_mul_of_nonneg_left fd (norm_nonneg Q)
    rw [← mul_assoc] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

end Ricci5.Kummer.RealGeometry
