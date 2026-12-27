import Ricci5.KummerPatchReadings
import Ricci5.KummerPatchRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A component bound at the center of each rescaled patch controls
the physical weighted supremum, uniformly over small backgrounds. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice GaugeWeight

private theorem center_contract_bound {H : Matrix I I ℝ} {v : E} {K M : ℝ}
    (hk : 0 ≤ K) (hH : ∀ i j, |H i j| ≤ K) (hm : 0 ≤ M) (hv : ∀ j, |v j| ≤ M) :
    Bochner.contract H v v ≤ (Real.sqrt (16*K+1)*M)^2 := by
  calc
    Bochner.contract H v v ≤ ∑ _i : I, ∑ _j : I, K * (M * M) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hH i j) (mul_le_mul (hv i) (hv j) (abs_nonneg _) hm)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hk
    _ = 16*K*M^2 := by simp [I]; ring
    _ ≤ (16*K+1)*M^2 := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (sq_nonneg M)
    _ = (Real.sqrt (16*K+1)*M)^2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem uniform_center_weight {δ ν K : ℝ} (hd : 0 < δ) (lo : 0 < ν) (hk : 0 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {u : OneForm} {M : ℝ}, P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      (∀ y (i j : I), |((p y).metric P (p y).center)⁻¹ i j| ≤ K) →
      0 ≤ M → (∀ y (j : I), |(p y).read P (ν+2) u (p y).center j| ≤ M) →
      atWeight (geometry P) (ν+2) u (D*M) := by
  obtain ⟨k, hkp, upper⟩ := SchauderPatch.uniform_scale hd
  refine ⟨k^(ν+2) * Real.sqrt (16*K+1), by positivity, ?_⟩
  intro P p u M small valid metric hm comp y
  have hs := (valid y).scale_pos
  have hn : 0 ≤ Physical.length P.energy u y := Real.sqrt_nonneg _
  obtain ⟨χ, hit, _, lengths⟩ := (valid y).length_map hd (ν+2) u
  have eq := lengths.self_of_nhds
  rw [hit, ← mul_pow] at eq
  have scaled : (p y).scale P ^ (ν+2) * Physical.length P.energy u y ≤
      Real.sqrt (16*K+1) * M := by
    apply (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hs.le _) hn)
      (mul_nonneg (Real.sqrt_nonneg _) hm)).mp
    rw [← eq]
    exact center_contract_bound hk (metric y) hm (comp y)
  change (fourth P.a y)^((ν+2)/4) * Physical.length P.energy u y ≤ _
  rw [← radius_pow P.ha]
  have hr := P.ha.le.trans (radius_lower P.ha y)
  have hp := Real.rpow_le_rpow hr (upper P small y _ (valid y)) (by positivity : 0 ≤ ν+2)
  rw [Real.mul_rpow hkp.le hs.le] at hp
  apply (mul_le_mul_of_nonneg_right hp hn).trans
  rw [mul_assoc, mul_assoc (k^(ν+2)) (Real.sqrt _)]
  exact mul_le_mul_of_nonneg_left scaled (Real.rpow_nonneg hkp.le _)

end Ricci5.Kummer.RealGeometry
