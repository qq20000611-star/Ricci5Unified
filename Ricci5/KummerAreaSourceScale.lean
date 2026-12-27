import Ricci5.KummerPatchRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover the scale of a weighted physical source from a normalized
chart estimate. The residual fourth power absorbs the weight since
a / radius is in (0,1] and the exponent ν + 1 is below four. -/
namespace Ricci5.Kummer.RealGeometry
open FibreWeight GaugeWeight Concentration Concentration.Physical.CutMetric

theorem area_source_scale {δ ν : ℝ} (hd : 0 < δ) (lo : 0 < ν) (hi : ν < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
      A.valid P y δ →
        A.scale P ^ (ν+1) * (P.a / radiusAt P.a y)^4 ≤ K * P.a^(ν+1) := by
  obtain ⟨C,hC,upper⟩ := SchauderPatch.uniform_radius hd
  refine ⟨C^(ν+1),Real.rpow_pos_of_pos hC _,?_⟩
  intro P A y valid
  have low := radius_lower P.ha y
  have hr := P.ha.trans_le low
  have hp := div_pos P.ha hr
  have small : (P.a / radiusAt P.a y)^4 ≤ (P.a / radiusAt P.a y)^(ν+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp ((div_le_one hr).mpr low) (by norm_num; linarith)
  have large := Real.rpow_le_rpow valid.scale_pos.le (upper P y A valid)
    (show 0 ≤ ν+1 by positivity)
  apply (mul_le_mul large small (pow_nonneg hp.le 4)
    (Real.rpow_nonneg (mul_pos hC hr).le _)).trans_eq
  rw [← Real.mul_rpow (mul_pos hC hr).le hp.le,mul_assoc,mul_div_cancel₀ _ hr.ne',
    Real.mul_rpow hC.le P.ha.le]

end Ricci5.Kummer.RealGeometry
