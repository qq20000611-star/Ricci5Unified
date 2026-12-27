import Ricci5.KummerMarkedSites
import Ricci5.EguchiHansonRealGram

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A bound on the encoded affine slope keeps a compact annulus away
from the pole of the chosen coordinate. The closed condition uses the
two components of the lift directly, so no continuity at a pole is needed. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Concentration EHMaximum.RealChart

theorem encode_compact {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D) :
    ∃ K : Bool → Set C2, (∀ i, IsCompact (K i)) ∧ (∀ i, ∀ p ∈ K i, lead i p ≠ 0) ∧
      ∀ (i : Bool) (p : C2), lead i p ≠ 0 → 1/2 ≤ flatNorm p → flatNorm p ≤ 2*D^2 →
        ‖coord (encodeFlat i p)‖ ≤ δ⁻¹ → p ∈ K i := by
  let A := ‖coord.symm.toContinuousLinearMap‖ / δ
  let K (i : Bool) := closedBall (0:C2) (2*D) ∩
    ({p | 1/2 ≤ flatNorm p} ∩ {p | ‖other i p‖ ≤ A * ‖lead i p‖})
  refine ⟨K,?_,?_,?_⟩
  · intro i
    have lo : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
    have ot : Continuous (other i) := by cases i; exact continuous_snd; exact continuous_fst
    exact (isCompact_closedBall _ _).inter_right
      ((isClosed_le continuous_const flatNorm_continuous).inter
        (isClosed_le ot.norm (continuous_const.mul lo.norm)))
  · rintro i p ⟨_,low,bound⟩ zero
    have small : ‖other i p‖ ≤ A * ‖lead i p‖ := bound
    rw [zero,norm_zero,mul_zero] at small
    have oth := norm_le_zero_iff.mp small
    have eq : p = 0 := by
      cases i
      · exact Prod.ext zero oth
      · exact Prod.ext oth zero
    change 1/2 ≤ flatNorm p at low
    norm_num [eq,flatNorm] at low
  · intro i p nz low high size
    refine ⟨mem_closedBall_zero_iff.mpr ?_,low,?_⟩
    · rw [flatNorm,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at high
      exact max_le (by nlinarith [sq_nonneg ‖p.2‖]) (by nlinarith [sq_nonneg ‖p.1‖])
    · have bound : ‖encodeFlat i p‖ ≤ A := by
        have pull := coord.symm.toContinuousLinearMap.le_opNorm (coord (encodeFlat i p))
        rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at pull
        apply (le_div_iff₀ hd).mpr
        exact (mul_le_mul_of_nonneg_right (pull.trans
          (mul_le_mul_of_nonneg_left size (norm_nonneg _))) hd.le).trans_eq
            (inv_mul_cancel_right₀ hd.ne' _)
      have slope : ‖other i p / lead i p‖ ≤ A := (le_max_left _ _).trans bound
      rw [norm_div] at slope
      exact (div_le_iff₀ (norm_pos_iff.mpr nz)).mp slope

end Ricci5.Kummer.RealGeometry
