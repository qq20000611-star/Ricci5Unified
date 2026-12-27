import Ricci5.KummerAnnularChartRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The translation of a shell chart cancels in displacements. Dilation
by a bounded factor controls both the displacement and the squared radius. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric HodgeAffine ChartCompactness Schauder Annular

theorem shell_displacement {D : ℝ} (hD : 0 < D) :
    ∃ M : ℝ, 0 < M ∧ ∀ {t : ℝ}, 1 ≤ t → t ≤ D → ∀ (a : C2) (x z : E),
      ‖t • location a x - t • location a z‖ ≤ M * ‖x-z‖ := by
  let L := (Annular.squeeze.tangent.restrictScalars ℝ).comp ComplexChart.physical
  refine ⟨D * (‖L‖ + 1),by positivity,?_⟩
  intro t ht le a x z
  have eq : location a x - location a z = L (x-z) := by
    change a + L x - (a + L z) = L (x-z)
    rw [map_sub]
    abel
  rw [← smul_sub,eq,norm_smul,Real.norm_eq_abs,abs_of_pos (one_pos.trans_le ht),mul_assoc]
  exact mul_le_mul le ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
    (norm_nonneg _) hD.le

theorem scaled_annulus {t D : ℝ} (ht : 1 ≤ t) (le : t ≤ D) {a : C2}
    (lo : 1/2 ≤ flatNorm a) (hi : flatNorm a ≤ 2) :
    1/2 ≤ flatNorm (t • a) ∧ flatNorm (t • a) ≤ 2*D^2 := by
  rw [flatNorm_scale,mul_comm 2]
  have pos : 0 ≤ flatNorm a := (by norm_num : (0:ℝ) ≤ 1/2).trans lo
  exact ⟨lo.trans (le_mul_of_one_le_left pos (one_le_pow₀ ht)),
    mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans ht) le 2) hi pos (sq_nonneg _)⟩

end Ricci5.Kummer.RealGeometry
