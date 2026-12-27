import Ricci5.KummerSchauderKernel

/-! A change of weight followed by a signed component projection is
a continuous linear functional with the same uniform cost. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder

theorem scaled_projection {a b D e ν H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 ≤ ν) (he : |e| = 1) (bound : b ≤ D*a) (cost : D^ν ≤ H) (j : I) :
    ∃ L : E →L[ℝ] ℝ, ‖L‖ ≤ H ∧ ∀ v : E, b^ν * (e * v j) = L (a^ν • v) := by
  have ratio := div_nonneg hb.le ha.le
  have nonneg := Real.rpow_nonneg ratio ν
  have le := (Real.rpow_le_rpow ratio ((div_le_iff₀ ha).mpr bound) hn).trans cost
  let L := ((b/a)^ν * e) • (ContinuousLinearMap.proj j : E →L[ℝ] ℝ)
  refine ⟨L,L.opNorm_le_bound (nonneg.trans le) ?_,?_⟩
  · intro v
    change ‖((b/a)^ν * e) * v j‖ ≤ H * ‖v‖
    rw [norm_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg nonneg,he,mul_one]
    exact mul_le_mul le (norm_le_pi_norm v j) (norm_nonneg _) (nonneg.trans le)
  · intro v
    change b^ν * (e * v j) = ((b/a)^ν * e) * (a^ν * v j)
    rw [mul_mul_mul_comm ((b/a)^ν) e,← Real.mul_rpow ratio ha.le,div_mul_cancel₀ _ ha.ne']

end Ricci5.Kummer.RealGeometry

