import Ricci5.KummerB2Uniform
import Ricci5.EguchiHansonRealOverlap
import Ricci5.FibreRoughWeight

/-! # Pointwise comparison with the physical covector norm -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

open ShiftedSlice.Dilation
variable {A : Mx} {K : ℝ}

theorem dual_length_nn (A : Mx) (v : X) : 0 ≤ dualLength A v := Real.sqrt_nonneg _

theorem length_lower [FlatShape] (h : A.PosDef) (k : 1 ≤ K) (b : ∀ i, |A i i| ≤ K) (v : X) :
    ‖v‖ ≤ K * dualLength A v := by
  have z := dual_length_nn A v
  have t := zero_lt_one.trans_le k
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg t.le z)).mpr
  intro i
  change ‖v i‖ ≤ _
  rw [Real.norm_eq_abs]
  have e := EHMaximum.RealChart.dual_test h v (Pi.single i (v i/K))
  rw [dotProduct_single,single_dotProduct,
    show (A *ᵥ Pi.single i (v i/K)) i = A i i * (v i/K) by
      rw [Matrix.mulVec,dotProduct_single]] at e
  have u : (v i)^2/K ≤ (dualLength A v)^2 := by
    have t₁ : (v i)^2/K = 2 * (v i * (v i/K)) - K * (v i/K)^2 := by field_simp; ring
    rw [t₁]
    have n : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by simpa using EHMaximum.RealChart.dual_test h v 0
    rw [dualLength,Real.sq_sqrt n]
    apply le_trans _ e
    nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self _).trans (b i)) (sq_nonneg (v i/K))]
  apply le_of_sq_le_sq _ (mul_nonneg t.le z)
  rw [sq_abs,mul_pow]
  exact ((div_le_iff₀' t).mp u).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem length_upper (k : 1 ≤ K) (b : ∀ i j, |A⁻¹ i j| ≤ K) (v : X) :
    dualLength A v ≤ 4*K * ‖v‖ := by
  have t := zero_lt_one.trans_le k
  rw [dualLength,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have e (i j : IX) : v i * (A⁻¹ i j * v j) ≤ ‖v‖ * (K * ‖v‖) := by
    have a (l) : |v l| ≤ ‖v‖ := norm_le_pi_norm v l
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    gcongr
    · exact a _
    · exact b _ _
    · exact a _
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  calc
    _ ≤ ∑ _i : IX, ∑ _j : IX, ‖v‖ * (K * ‖v‖) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e i j
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      nlinarith [mul_le_mul_of_nonneg_right (show K ≤ K^2 from by nlinarith) (sq_nonneg ‖v‖)]

end Ricci5.Kummer.AxialGauge
