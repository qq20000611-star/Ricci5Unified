import Ricci5.KummerMarkedVolume
import Ricci5.KummerPrescribedVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual volume loss for independent periods stays between one
quarter and nine quarters of the original loss. These bounds are uniform
on the full closed parameter ball and preserve the fourth power of the
gluing scale. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration

theorem marked_volume_compare {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2)) :
    (1/4)*(referenceMass P - actualVolume P) ≤ referenceMass P - markedVolume P u ∧
    referenceMass P - markedVolume P u ≤ (9/4)*(referenceMass P - actualVolume P) := by
  have weight (b : Tip) : 1/4 ≤ (1 + u b/Real.pi)^2 ∧ (1 + u b/Real.pi)^2 ≤ 9/4 := by
    have h := marked_param_mem hu b
    rw [mem_closedBall, Real.dist_eq, sub_zero,abs_le] at h
    have low : -(1/2) ≤ u b/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [h.1])
    have high : u b/Real.pi ≤ 1/2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [h.2])
    constructor
    · exact (show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num).le.trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    · exact (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + u b/Real.pi)
        (by linarith : 1 + u b/Real.pi ≤ 3/2) 2).trans (by norm_num)
  rw [marked_volume_eq sm hu,sub_sub_cancel,← tipMass_sum,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (weight b).1 (tipMass_positive P b).le,
    Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (weight b).2 (tipMass_positive P b).le⟩

theorem marked_volume_bounds :
    ∃ V c C : ℝ, 0 < V ∧ 0 < c ∧ 0 < C ∧ ∀ P : BackgroundScale, referenceMass P = V ∧
      (SmallScale P capScaleThreshold → ∀ u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2),
        c * P.a^4 ≤ V - markedVolume P u ∧ V - markedVolume P u ≤ C * P.a^4) := by
  obtain ⟨V,k,hv,hk,law⟩ := actual_volume_formula
  have pos : 0 < V*(-k) := mul_pos hv (neg_pos.mpr hk)
  refine ⟨V,1/4*(V*(-k)),9/4*(V*(-k)),hv,mul_pos (by norm_num) pos,
    mul_pos (by norm_num) pos,fun P => ⟨(law P).1,?_⟩⟩
  intro sm u hu
  have h := marked_volume_compare sm hu
  rw [(law P).1,(law P).2.1,show V - V*(1+k*P.a^4) = V*(-k)*P.a^4 by ring] at h
  rwa [mul_assoc (1/4) (V*(-k)),mul_assoc (9/4) (V*(-k))]

theorem marked_volume_bound :
    ∃ V C : ℝ, 0 < V ∧ 0 < C ∧ ∀ P : BackgroundScale, SmallScale P capScaleThreshold →
      ∀ u ∈ closedBall (0 : Tip → ℝ) (Real.pi/2),
        0 < V - markedVolume P u ∧ V - markedVolume P u ≤ C * P.a^4 := by
  obtain ⟨V,c,C,hv,hc,hC,bound⟩ := marked_volume_bounds
  refine ⟨V,C,hv,hC,?_⟩
  intro P sm u hu
  have h := (bound P).2 sm u hu
  exact ⟨(mul_pos hc (pow_pos P.ha 4)).trans_le h.1,h.2⟩

end Ricci5.Kummer.RealGeometry
