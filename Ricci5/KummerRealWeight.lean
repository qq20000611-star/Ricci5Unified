import Ricci5.KummerWeightScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Real test vectors give the same metric dual length as the complex
covector representation. In particular the global weighted bound separates
genuine sections, without a choice of atlas or a norm on the tangent model. -/
noncomputable section
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric

theorem energy_complex_smul (P : BackgroundScale) (y : Resolved) (c : ℂ) (v : SurfaceTangent y) :
    P.energy y (c • v)=Complex.normSq c*P.energy y v := by
  let F:=P.frame y
  have e (w) := (P.energy_in_frame F (P.frame_active y) w).trans (chartFrame_square _ _ _ _ _).symm
  simp only [e,HermitianCoframe.square,map_smul,smul_eq_mul,Complex.normSq_mul]
  ring

theorem real_dual_test (P : BackgroundScale) (y : Resolved) (u : SurfaceTangent y →L[ℂ] ℂ)
    {m : ℝ} (hm : 0≤m) : dualSquare P y u≤m ↔ ∀ v, ((u v).re)^2≤m*P.energy y v := by
  rw [dual_test P y u hm]
  constructor
  · intro H v
    exact le_trans (by rw [Complex.normSq_apply]; nlinarith [sq_nonneg (u v).im]) (H v)
  · intro H v
    let z:=u v
    by_cases hz : z=0
    · change Complex.normSq z≤_; rw [hz,map_zero]
      exact (sq_nonneg _).trans (H v)
    · have h:=H (star z • v)
      have act : u (star z • v)=(Complex.normSq z:ℂ) := by
        rw [map_smul]; exact Complex.normSq_eq_conj_mul_self.symm
      rw [act,Complex.ofReal_re,energy_complex_smul,Complex.star_def,Complex.normSq_conj] at h
      apply (mul_le_mul_iff_right₀ (Complex.normSq_pos.mpr hz)).mp
      change Complex.normSq z*Complex.normSq z≤Complex.normSq z*(m*P.energy y v)
      nlinarith only [h]

theorem real_bounded_iff (P : BackgroundScale) (δ M : ℝ) (hM : 0≤M)
    (u : (y : Resolved) → SurfaceTangent y →L[ℝ] ℝ) :
    Bounded P δ M (ofRealForm u) ↔ ∀ y v, (u y v)^2≤(M*(fourth P.a y)^(δ/2))*P.energy y v := by
  rw [bounded_iff]
  apply forall_congr'
  intro y
  simpa only [real_part] using (real_dual_test P y (ofRealForm u y)
    (mul_nonneg hM (Real.rpow_nonneg (fourth_pos P.ha y).le (δ/2))))

theorem dual_zero_iff (P : BackgroundScale) (y : Resolved) (u : SurfaceTangent y →L[ℂ] ℂ) :
    dualSquare P y u=0 ↔ u=0 := by
  constructor
  · intro h
    have H:=(dual_test P y u (le_refl 0)).mp h.le
    ext v
    exact Complex.normSq_eq_zero.mp (le_antisymm (by simpa using H v) (Complex.normSq_nonneg _))
  · rintro rfl
    apply le_antisymm _ (dual_nonneg _ _ _)
    exact (dual_test P y 0 (le_refl 0)).mpr (by simp)

theorem bounded_zero_iff (P : BackgroundScale) (δ : ℝ) (u : OneForm) : Bounded P δ 0 u ↔ u=0 := by
  rw [bounded_iff]
  simp only [zero_mul]
  constructor
  · intro h; funext y; exact (dual_zero_iff _ _ _).mp (le_antisymm (h y) (dual_nonneg _ _ _))
  · rintro rfl; exact fun y => ((dual_zero_iff P y 0).mpr rfl).le

end Ricci5.Kummer.FibreWeight
