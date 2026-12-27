import Ricci5.KummerMassBody
import Ricci5.KummerPrescribedVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The linear functional of the normalized tip losses has norm equal
to the total relative volume defect. The constant direction attains
the norm, so the fourth power of the length scale is exact. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry

def massLinear (P : BackgroundScale) : (Tip → ℝ) →L[ℝ] ℝ :=
  ∑ t, massWeights P t • ContinuousLinearMap.proj t

theorem massLinear_apply (P : BackgroundScale) (v : Tip → ℝ) :
    massLinear P v = ∑ t, massWeights P t * v t := by
  simp [massLinear]

theorem massLinear_norm (P : BackgroundScale) : ‖massLinear P‖ = 1 - actualRatio P := by
  have pos := (massWeights_mem P).1
  have total : ∑ t, massWeights P t = 1 - actualRatio P := by
    unfold massWeights
    rw [← Finset.sum_div,tipMass_sum,sub_div,div_self (referenceMass_positive P).ne',actualRatio_eq]
  rw [← total]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun t _ => pos t) ?_
    intro v
    rw [massLinear_apply,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro t _
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pos t)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v t) (pos t)
  · have bound := (massLinear P).le_opNorm (1 : Tip → ℝ)
    rw [massLinear_apply,norm_one,mul_one] at bound
    simpa only [Pi.one_apply,mul_one] using (le_abs_self _).trans bound

theorem massLinear_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ P : BackgroundScale, ‖massLinear P‖ ≤ K * P.a^4 := by
  obtain ⟨_,k,_,hk,h⟩ := actual_volume_formula
  refine ⟨-k,neg_pos.mpr hk,fun P => le_of_eq ?_⟩
  rw [massLinear_norm,(h P).2.2]
  ring

end Ricci5.Kummer.RealGeometry
