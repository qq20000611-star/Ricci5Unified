import Ricci5.KummerPatchRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The fourth-power loss in normalized patch coordinates is bounded
by a fixed multiple of the intrinsic area-scale decay at the center. -/
namespace Ricci5.Kummer.RealGeometry
open FibreWeight GaugeWeight Concentration Concentration.Physical.CutMetric

theorem area_scale_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
      P.a ≤ 1 → A.valid P y δ →
        (P.a / A.scale P)^4 ≤ C * (P.a / radiusAt P.a y)^4 := by
  obtain ⟨K,hK,up⟩ := SchauderPatch.uniform_scale hd
  refine ⟨K^4,pow_pos hK _,?_⟩
  intro P A y small valid
  have radius := P.ha.trans_le (radius_lower P.ha y)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (div_nonneg P.ha.le valid.scale_pos.le)
  rw [← mul_div_assoc,div_le_div_iff₀ valid.scale_pos radius,mul_comm K P.a,mul_assoc]
  exact mul_le_mul_of_nonneg_left (up P small y A valid) P.ha.le

end Ricci5.Kummer.RealGeometry
