import Ricci5.KummerScaledInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Normalize the solution and the right-hand side by one common
factor. A vanishing source size forces the solution itself to vanish by
the given supremum estimate, so this case requires no division. -/
noncomputable section
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight
namespace Physical.CutMetric

theorem normalize_solution {P : BackgroundScale} {ν α C : ℝ} {u f : OneForm}
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (hc : 0 < C)
    (eq : Equation P u f) (hu : SmoothInCharts u) (hf : SmoothInCharts f)
    (bound : supSize (geometry P) ν u ≤ C * sourceSize P lo ha hb hf) :
    ∃ v w : OneForm, Normalized P ν α v w ∧
      u = ((max 1 C) * sourceSize P lo ha hb hf) • v := by
  let S := sourceSize P lo ha hb hf
  let R := max 1 C * S
  obtain ⟨nn,val,charts⟩ := (sourceSize_iff (P:=P) lo ha hb hf).mp le_rfl
  have bounded := weight_finite P ν hu.continuous
  have problem : Problem (geometry P) ν α u f S :=
    ⟨eq.physical,hu,bounded,nn,(weight_iff P (ν+2) f nn).mpr val,charts⟩
  have hs : S ≤ R := le_mul_of_one_le_left nn (le_max_left _ _)
  have upper : atWeight (geometry P) ν u R := fun y =>
    (sup_bound bounded y).trans (bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) nn))
  rcases eq_or_lt_of_le nn with zero | pos
  · have hR : R = 0 := mul_eq_zero_of_right _ zero.symm
    rw [hR] at upper
    have hu0 := eq.physical.eq_zero upper
    refine ⟨u,f,⟨problem.enlarge (zero.symm.le.trans zero_le_one),
      fun y => (upper y).trans zero_le_one⟩,?_⟩
    change u = R • u
    rw [hu0]
    funext y
    apply ContinuousLinearMap.ext
    intro v
    exact (smul_zero R : R • (0:ℂ) = 0).symm
  · have pr : 0 < R := mul_pos (hc.trans_le (le_max_right _ _)) pos
    have t := (inv_pos.mpr pr).le
    have source : R⁻¹ * S ≤ 1 :=
      (mul_le_mul_of_nonneg_left hs t).trans_eq (inv_mul_cancel₀ pr.ne')
    refine ⟨R⁻¹ • u,R⁻¹ • f,⟨(problem.smul t).enlarge source,?_⟩,?_⟩
    · simpa only [inv_mul_cancel₀ pr.ne'] using! eq.physical.scale_bound t upper
    · change u = R • R⁻¹ • u
      rw [smul_smul,mul_inv_cancel₀ pr.ne',one_smul]

end Physical.CutMetric
end Ricci5.Kummer.Concentration

