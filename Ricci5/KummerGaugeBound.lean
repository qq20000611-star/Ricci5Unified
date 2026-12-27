import Ricci5.KummerCutInverse
import Ricci5.KummerGaugeWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Consequence of the B2 source estimates on the actual cutoffs.
The source can be any smooth covector satisfying the stated tests.
Identifying such a source with the Bianchi variation of a family of
Ricci-flat metrics is a separate problem. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open GaugeWeight

/-- The same linear inverse works simultaneously for every admissible
right hand side, and preserves the factor a^(ν+1) in the weighted norm. -/
theorem cut_gauge_bound {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ P : BackgroundScale, SmallScale P ε →
      ∃ G : Covector P ≃ₗ[ℝ] Covector P, (∀ f, rough P (G f) = f) ∧
        (∀ u, G (rough P u) = u) ∧
        ∀ {A : ℝ} {f : Covector P}, GaugeWeight.Source P ν α A f →
          ∀ y, Physical.length P.energy (readForm (G f)) y ≤
            C * (A * P.a^(ν+1)) / (radiusAt P.a y)^ν := by
  obtain ⟨ε,C,he,hc,H⟩ := cut_inverse lo hi ha hb
  obtain ⟨K,hk,src⟩ := source_bound lo hi ha hb
  refine ⟨min ε 1,C*K,lt_min he one_pos,mul_pos hc hk,?_⟩
  intro P small
  have m : SmallScale P ε :=
    ⟨small.1.trans_le (min_le_left _ _),small.2.1.trans_le (min_le_left _ _),
      small.2.2.trans_le (min_le_left _ _)⟩
  obtain ⟨G⟩ := H P m
  refine ⟨G.solve,G.right,G.left,?_⟩
  intro A f hf y
  have b := src P ((lt_min_iff.mp small.1).2.le) hf
  have v := (sup_bound (weight_finite P ν (read_smooth (G.solve f)).continuous) y).trans
    ((G.estimate f).trans (mul_le_mul_of_nonneg_left b hc.le))
  have hs := P.ha.trans_le (radius_lower P.ha y)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hs ν)).mpr
  rw [mul_comm (Physical.length _ _ _),radius_pow P.ha,mul_assoc C]
  exact v

end Ricci5.Kummer.RealGeometry
