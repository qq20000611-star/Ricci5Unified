import Ricci5.KummerBackgroundCover

/-! Coordinate description of a closed ball in the flat orbifold base. -/
noncomputable section
open Set Function
namespace Ricci5.Kummer
open CapMetric

variable [FlatShape] {l r : ℝ}

theorem closed_ball_iff (hl : 0 < l) (hr : 0 ≤ r) (hs : r < l * coreRadius)
    (b : Tip) (y : Resolved) :
    (∃ (j : Bool) (q : affineDomain), chartParam b j q = y ∧
      l^2 * radiusSq q.val ≤ r^2) ↔
    radius b (blowdown y) < gateRadius ∧ l^2 * denominator b (blowdown y) ≤ r^2 := by
  constructor
  · rintro ⟨j,q,rfl,h⟩
    exact ⟨(param_mem b j q).1,by rwa [(cap_radius_data b j q).2]⟩
  · rintro ⟨g,h⟩
    have d : denominator b (blowdown y) < coreRadius^2 := by
      apply (mul_lt_mul_iff_right₀ (pow_pos hl 2)).mp
      rw [←mul_pow]
      exact h.trans_lt (pow_lt_pow_left₀ hs hr (by decide))
    obtain ⟨j,hj⟩ : ∃ j : Bool, y ∈ chartSet b j := by
      rcases charts_cover_core b y g d with a|a
      · exact ⟨false,a⟩
      · exact ⟨true,a⟩
    let q := affineChart b j ⟨y,hj⟩
    have e : chartParam b j q = y :=
      congrArg Subtype.val ((affineChart b j).left_inv ⟨y,hj⟩)
    exact ⟨j,q,e,by rwa [←(cap_radius_data b j q).2,e]⟩

end Ricci5.Kummer
