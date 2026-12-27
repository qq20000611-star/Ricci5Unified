import Ricci5.KummerCoreLiftReadRow
import Ricci5.KummerConePhysicalLift
import Ricci5.KummerPhysicalHomogeneity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Read a centered cap test on a chosen signed lift of the normalized
cone chart. The derivative is taken before normalizing by r/a, so the
functional has weight (r/a)^(-ν), including for nonintegral ν. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight EHMaximum.RealChart Schauder
open Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem core_lift_read {P : BackgroundScale} {b : Tip} {i : Bool} {p a : C2} {x : E}
    {r : ℝ} {L : C2 →L[ℂ] C2} (hr : 0 < r) (hl : lead i a ≠ 0)
    (eq : CenteredCap.location p x = encodeFlat i a)
    (dom : CapHodgeScale.linear P.a (CenteredCap.location p x) ∈ affineDomain)
    (der : (fderiv ℂ (encodeFlat i) a).comp L = (CenteredCap.adapted p).tangent)
    (k : Bool) (q : C2) (ν : ℝ) (u : OneForm) (j : I) :
    coreReal P (-ν) b i p u j x =
      ((r/P.a)^(-ν) • liftRow L j)
        ((SchauderPatch.cone b k r q).read P ν u (coord ((r/P.a)⁻¹ • a))) := by
  have nz : lead i (P.a • a) ≠ 0 := by
    rw [show lead i (P.a • a) = P.a • lead i a by cases i <;> rfl]
    exact smul_ne_zero P.ha.ne' hl
  have hd : encodeFlat i (P.a • a) ∈ affineDomain := by
    rw [encode_scaled P.ha,← eq]
    exact dom
  have read : (SchauderPatch.cone b k r q).read P ν u (coord ((r/P.a)⁻¹ • a)) =
      r^ν • coeff (inLift u b i (P.a • a)) := by
    change r^ν • lifted u b (0 + r • coord ((r/P.a)⁻¹ • a)) = _
    rw [zero_add,← map_smul,smul_smul,inv_div,mul_div_cancel₀ _ hr.ne',lifted_at u b i nz hd]
  have scale : (r/P.a)^(-ν) * r^ν = P.a^ν := by
    rw [Real.rpow_neg (div_pos hr P.ha).le,Real.div_rpow hr.le P.ha.le,inv_div,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr ν).ne']
  change capVector p (capNormal P.a (-ν) u b i) x j = _
  rw [cap_vector_value,eq,smul_apply,← map_smul,read,smul_smul,scale,
    ← coeff_smul,encode_cov_scaled P.ha ν u b i hl,liftRow_eval der]

end Ricci5.Kummer.RealGeometry
