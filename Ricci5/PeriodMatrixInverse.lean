import Ricci5.PeriodMoments
import Mathlib.Analysis.Matrix.Normed

/-! Quantitative inversion of the three by three period matrix.
All matrix norms in this file are maximum absolute row sums. -/
noncomputable section
open Filter Topology
open scoped Matrix.Norms.Operator
namespace Ricci5.PeriodMoments

/-- Convert a bound on the nine real entries to the row-sum norm. -/
theorem norm_le_three_of_entries {A : PeriodMatrix} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i j, |A i j| ≤ d) : ‖A‖ ≤ 3*d := by
  let b : NNReal := ⟨d,hd⟩
  have hsup : (Finset.univ.sup fun i : Fin 3 => ∑ j : Fin 3, ‖A i j‖₊) ≤ 3*b := by
    apply Finset.sup_le
    intro i _
    calc
      _ ≤ ∑ _j : Fin 3, b := Finset.sum_le_sum fun j _ => (show ‖A i j‖ ≤ d from h i j)
      _ = _ := by simp
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast hsup

/-- Change of test and multiplier fields in one entry, measured in the material Hilbert norm. -/
theorem pairing_entry_difference {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q m u v : Fin 3 → H) (i j : Fin 3) :
    |pairingMatrix q m i j - pairingMatrix u v i j| ≤
      ‖q i-u i‖*‖m j‖ + ‖u i‖*‖m j-v j‖ := by
  have h : pairingMatrix q m i j - pairingMatrix u v i j =
      inner ℝ (q i-u i) (m j) + inner ℝ (u i) (m j-v j) := by
    simp only [pairingMatrix, Matrix.of_apply, inner_sub_left, inner_sub_right]
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

theorem pairing_norm_difference {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q m u v : Fin 3 → H) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i j, ‖q i-u i‖*‖m j‖ + ‖u i‖*‖m j-v j‖ ≤ d) :
    ‖pairingMatrix q m - pairingMatrix u v‖ ≤ 3*d := by
  apply norm_le_three_of_entries hd
  intro i j
  exact (pairing_entry_difference q m u v i j).trans (h i j)

/-- A left approximate inverse with defect at most one half gives an actual inverse. -/
theorem inverse_of_left_defect (A B : PeriodMatrix) (h : ‖1 - B*A‖ ≤ 1/2) :
    A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ 2*‖B‖ := by
  have lower (v : Coeff) : ‖v‖ ≤ 2*‖B‖*‖A.mulVec v‖ := by
    have split : (1-B*A).mulVec v + B.mulVec (A.mulVec v) = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]
    have est := calc
      ‖v‖ = ‖(1-B*A).mulVec v + B.mulVec (A.mulVec v)‖ := congrArg norm split.symm
      _ ≤ ‖1-B*A‖*‖v‖ + ‖B‖*‖A.mulVec v‖ :=
        (norm_add_le _ _).trans (add_le_add (Matrix.linfty_opNorm_mulVec _ _)
          (Matrix.linfty_opNorm_mulVec _ _))
      _ ≤ (1/2)*‖v‖ + ‖B‖*‖A.mulVec v‖ := by gcongr
    linarith
  have inj : Function.Injective A.mulVec := by
    intro v w heq
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa [Matrix.mulVec_sub, heq] using lower (v-w)) (norm_nonneg _)
  have unit := A.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  have split : (1-B*A)*A⁻¹ + B = A⁻¹ := by
    rw [sub_mul, one_mul, A.mul_nonsing_inv_cancel_right B unit, sub_add_cancel]
  have est := calc
    ‖A⁻¹‖ = ‖(1-B*A)*A⁻¹ + B‖ := congrArg norm split.symm
    _ ≤ ‖1-B*A‖*‖A⁻¹‖ + ‖B‖ := (norm_add_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
    _ ≤ (1/2)*‖A⁻¹‖ + ‖B‖ := by gcongr
  exact ⟨isUnit_iff_ne_zero.mp unit, by linarith⟩

/-- A comparison with an invertible model. The admissible error is explicit. -/
theorem inverse_near_model {G A : PeriodMatrix} (hg : G.det ≠ 0)
    (h : ‖G⁻¹‖*‖G-A‖ ≤ 1/2) : A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ 2*‖G⁻¹‖ := by
  apply inverse_of_left_defect A G⁻¹
  have eq : G⁻¹*(G-A) = 1-G⁻¹*A := by rw [mul_sub, G.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hg)]
  rw [← eq]
  exact (norm_mul_le _ _).trans h

/-- The inverse matrix has the same modulus of continuity, up to two inverse factors. -/
theorem inverse_difference {A B : PeriodMatrix} (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    ‖A⁻¹-B⁻¹‖ ≤ ‖A⁻¹‖*‖A-B‖*‖B⁻¹‖ := by
  have ua := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha)
  have ub := B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hb)
  rw [Matrix.inv_sub_inv (iff_of_true ua ub), norm_sub_rev A B]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

theorem inverse_difference_near_model {G A B : PeriodMatrix} (hg : G.det ≠ 0)
    (ha : ‖G⁻¹‖*‖G-A‖ ≤ 1/2) (hb : ‖G⁻¹‖*‖G-B‖ ≤ 1/2) :
    ‖A⁻¹-B⁻¹‖ ≤ (2*‖G⁻¹‖)^2 * ‖A-B‖ := by
  obtain ⟨hda,hna⟩ := inverse_near_model hg ha
  obtain ⟨hdb,hnb⟩ := inverse_near_model hg hb
  calc
    ‖A⁻¹-B⁻¹‖ ≤ ‖A⁻¹‖*‖A-B‖*‖B⁻¹‖ := inverse_difference hda hdb
    _ ≤ (2*‖G⁻¹‖)*‖A-B‖*(2*‖G⁻¹‖) := by gcongr
    _ = _ := by ring

/-- The same inverse bound holds along any filter on the parameter set. -/
theorem eventually_inverse_bound {ι : Type*} {l : Filter ι} {A : ι → PeriodMatrix}
    {G : PeriodMatrix} (hg : G.det ≠ 0) (hlim : Tendsto A l (𝓝 G)) :
    ∀ᶠ p in l, (A p).det ≠ 0 ∧ ‖(A p)⁻¹‖ ≤ 2*‖G⁻¹‖ := by
  have hzero : Tendsto (fun p => ‖G⁻¹‖*‖G-A p‖) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim).norm :
      Tendsto (fun p => ‖G⁻¹‖*‖G-A p‖) l (𝓝 (‖G⁻¹‖*‖G-G‖)))
  filter_upwards [hzero.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with p hp
  exact inverse_near_model hg hp.le

/-- The cutoff model can have any scalar mass s ≥ d > 0. -/
theorem inverse_near_scalar {s d : ℝ} (A : PeriodMatrix) (hd : 0 < d) (hm : d ≤ s)
    (herr : ‖s • (1 : PeriodMatrix) - A‖ ≤ d/2) :
    A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ 2/d := by
  have hs : 0 < s := hd.trans_le hm
  have hu : (s • (1 : PeriodMatrix)).det ≠ 0 := by simp [hs.ne']
  have hinv : (s • (1 : PeriodMatrix))⁻¹ = s⁻¹ • (1 : PeriodMatrix) := by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul, hs.ne']
  have hn : ‖(s • (1 : PeriodMatrix))⁻¹‖ = s⁻¹ := by
    rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), norm_one, mul_one]
  have close : ‖(s • (1 : PeriodMatrix))⁻¹‖ * ‖s • (1 : PeriodMatrix) - A‖ ≤ 1/2 := by
    rw [hn, ← div_eq_inv_mul, div_le_iff₀ hs]
    linarith
  obtain ⟨hA, hnorm⟩ := inverse_near_model hu close
  refine ⟨hA, hnorm.trans ?_⟩
  rw [hn, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hd hm

end Ricci5.PeriodMoments
