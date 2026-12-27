import Ricci5.KummerSchauderApproximation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Algebra of the physical weighted bound. Testing the complex covector
against each tangent vector gives a linear, unsquared bound, including
at the zero vector and for nonsmooth data. -/
noncomputable section
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight
namespace Physical.CutMetric

variable {P : BackgroundScale} {ν F G : ℝ} {u v : OneForm}

theorem weight_test_iff (P : BackgroundScale) (ν : ℝ) (u : OneForm) (hf : 0 ≤ F) :
    atWeight (geometry P) ν u F ↔
      ∀ (y : Resolved) (w : SurfaceTangent y),
        ‖u y w‖ ≤ F * Real.sqrt ((fourth P.a y)^((-ν)/2) * P.energy y w) := by
  rw [weight_iff P ν u hf,bounded_iff]
  apply forall_congr'
  intro y
  have pos := Real.rpow_nonneg (fourth_pos P.ha y).le ((-ν)/2)
  rw [dual_test P y _ (mul_nonneg (sq_nonneg _) pos)]
  apply forall_congr'
  intro w
  have en : 0 ≤ P.energy y w := by
    by_cases hw : w = 0
    · rw [hw,energy_zero]
    · exact (energy_pos P y hw).le
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hf (Real.sqrt_nonneg _)),
    mul_pow,Real.sq_sqrt (mul_nonneg pos en),Complex.normSq_eq_norm_sq,mul_assoc]

theorem weight_sub (hf : 0 ≤ F) (hg : 0 ≤ G) (hu : atWeight (geometry P) ν u F)
    (hv : atWeight (geometry P) ν v G) :
    atWeight (geometry P) ν (u-v) (F+G) := by
  apply (weight_test_iff P ν _ (add_nonneg hf hg)).mpr
  intro y w
  rw [add_mul]
  exact (norm_sub_le (u y w) (v y w)).trans
    (add_le_add ((weight_test_iff P ν u hf).mp hu y w) ((weight_test_iff P ν v hg).mp hv y w))

theorem weight_add (hf : 0 ≤ F) (hg : 0 ≤ G) (hu : atWeight (geometry P) ν u F)
    (hv : atWeight (geometry P) ν v G) :
    atWeight (geometry P) ν (u+v) (F+G) := by
  apply (weight_test_iff P ν _ (add_nonneg hf hg)).mpr
  intro y w
  rw [add_mul]
  exact (norm_add_le (u y w) (v y w)).trans
    (add_le_add ((weight_test_iff P ν u hf).mp hu y w) ((weight_test_iff P ν v hg).mp hv y w))

theorem weight_smul (t : ℝ) (hf : 0 ≤ F) (hu : atWeight (geometry P) ν u F) :
    atWeight (geometry P) ν (t • u) (|t| * F) := by
  apply (weight_test_iff P ν _ (mul_nonneg (abs_nonneg t) hf)).mpr
  intro y w
  change ‖t • u y w‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((weight_test_iff P ν u hf).mp hu y w) (abs_nonneg t)

theorem weight_zero_iff (P : BackgroundScale) (ν : ℝ) (u : OneForm) :
    atWeight (geometry P) ν u 0 ↔ u = 0 := by
  rw [weight_test_iff P ν u le_rfl]
  constructor
  · intro h
    funext y
    apply ContinuousLinearMap.ext
    intro w
    exact norm_le_zero_iff.mp (by simpa only [zero_mul] using h y w)
  · rintro rfl y w
    change ‖(0:ℂ)‖ ≤ _
    simp

end Physical.CutMetric
end Ricci5.Kummer.Concentration
