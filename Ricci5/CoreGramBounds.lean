import Ricci5.PeriodMatrixInverse

/-! Quantitative coercivity from three orthogonal reference fields on a retained core. -/
noncomputable section
open scoped InnerProductSpace Matrix.Norms.Operator
namespace Ricci5.PeriodMoments
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem synthesize_pairing (q m : Fin 3 → H) (v : Coeff) :
    v ⬝ᵥ (pairingMatrix q m).mulVec v = ⟪synthesize q v, synthesize m v⟫_ℝ := by
  rw [← test_synthesize]
  change (∑ i, v i * ⟪q i, synthesize m v⟫_ℝ) = ⟪∑ i, v i • q i, synthesize m v⟫_ℝ
  simp only [sum_inner, real_inner_smul_left]

theorem orthogonal_synthesis_lower (u : Fin 3 → H) {s : ℝ} (hs : 0 < s)
    (hg : pairingMatrix u u = s • (1 : PeriodMatrix)) (v : Coeff) :
    Real.sqrt s * ‖v‖ ≤ ‖synthesize u v‖ := by
  have energy := synthesize_pairing u u v
  rw [hg, Matrix.smul_mulVec, Matrix.one_mulVec, real_inner_self_eq_norm_sq] at energy
  have he : s * ∑ i, (v i)^2 = ‖synthesize u v‖^2 := by
    convert energy using 1
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsqrt := Real.sqrt_pos.mpr hs
  rw [mul_comm, ← le_div_iff₀ hsqrt, pi_norm_le_iff_of_nonempty]
  intro i
  apply (le_div_iff₀ hsqrt).2
  have hi : (v i)^2 ≤ ∑ j, (v j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hsq : (‖v i‖*Real.sqrt s)^2 ≤ ‖synthesize u v‖^2 := by
    rw [mul_pow, Real.sq_sqrt hs.le, Real.norm_eq_abs, sq_abs, ← he, mul_comm]
    exact mul_le_mul_of_nonneg_left hi hs.le
  nlinarith [norm_nonneg (synthesize u v), mul_nonneg (norm_nonneg (v i)) hsqrt.le]

theorem synthesis_difference_bound (q u : Fin 3 → H) {ε : ℝ}
    (herr : ∀ i, ‖q i-u i‖ ≤ ε) (v : Coeff) :
    ‖synthesize q v - synthesize u v‖ ≤ 3*ε*‖v‖ := by
  change ‖(∑ i, v i • q i) - ∑ i, v i • u i‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ i, ‖v i • (q i-u i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖v‖*ε := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm _ i) (herr i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem close_core_lower (q u : Fin 3 → H) {s : ℝ} (hs : 0 < s)
    (hg : pairingMatrix u u = s • (1 : PeriodMatrix))
    (herr : ∀ i, ‖q i-u i‖ ≤ Real.sqrt s/6) (v : Coeff) :
    (s/4)*‖v‖^2 ≤ ‖synthesize q v‖^2 := by
  have hdiff := synthesis_difference_bound q u herr v
  rw [norm_sub_rev] at hdiff
  have tri : ‖synthesize u v‖ ≤ ‖synthesize u v - synthesize q v‖ + ‖synthesize q v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (synthesize u v - synthesize q v) (synthesize q v)
  have low : (Real.sqrt s/2)*‖v‖ ≤ ‖synthesize q v‖ := by
    linarith only [orthogonal_synthesis_lower u hs hg v, hdiff, tri]
  have e := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ Real.sqrt s/2) (norm_nonneg v)) low 2
  simpa only [mul_pow, div_pow, Real.sq_sqrt hs.le, show (2:ℝ)^2 = 4 by norm_num] using e

private theorem dot_le_three (v w : Coeff) : v ⬝ᵥ w ≤ 3*‖v‖*‖w‖ := calc
  _ ≤ ∑ _i : Fin 3, ‖v‖*‖w‖ := Finset.sum_le_sum fun i _ => calc
    _ ≤ |v i*w i| := le_abs_self _
    _ = ‖v i‖*‖w i‖ := abs_mul _ _
    _ ≤ _ := mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ i) (norm_nonneg _) (norm_nonneg _)
  _ = _ := by simp; ring

theorem inverse_of_coercive (A : PeriodMatrix) {d : ℝ} (hd : 0 < d)
    (h : ∀ v : Coeff, d*‖v‖^2 ≤ v ⬝ᵥ A.mulVec v) :
    A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ 3/d := by
  have lower (v : Coeff) : ‖v‖ ≤ (3/d)*‖A.mulVec v‖ := by
    by_cases hv : v=0
    · simp [hv]
    have h1 := (h v).trans (dot_le_three v (A.mulVec v))
    have h2 : d*‖v‖ ≤ 3*‖A.mulVec v‖ := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp (by
      nlinarith only [h1])
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  have inj : Function.Injective A.mulVec := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa [Matrix.mulVec_sub, hvw] using lower (v-w)) (norm_nonneg _)
  have hu := A.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  refine ⟨isUnit_iff_ne_zero.mp hu, ?_⟩
  rw [Matrix.linfty_opNorm_eq_opNorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖A⁻¹.mulVec v‖ ≤ _
  simpa only [Matrix.mulVec_mulVec, A.mul_nonsing_inv hu, Matrix.one_mulVec] using lower (A⁻¹.mulVec v)
end Ricci5.PeriodMoments
