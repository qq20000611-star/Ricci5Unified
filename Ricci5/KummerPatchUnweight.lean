import Ricci5.KummerPatchRadius
import Ricci5.KummerOnBallTools

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Separate the weight from covector components in the rescaled
coordinates. The factor from pulling a one-form back to a cap chart
is divided by the cap length before applying the radial weight. -/
noncomputable section
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Schauder Schauder.SecondOrder
namespace Physical.CutMetric.SchauderPatch

def unweighted (P : BackgroundScale) (u : OneForm) : SchauderPatch → R → R
  | .cap b i _ => asReal (fun z =>
      P.a⁻¹ • CapHodgeScale.pull P.a (representative u (.cap b i)) z)
  | .cone b _ r _ => Dilation.form 0 r (lifted u b) 1
  | .flat _ => onCover u

theorem multiplier_rpow {a : ℝ} (ha : 0 < a) (ν : ℝ) :
    multiplier a (-ν) = a ^ ν * a⁻¹ := by
  rw [multiplier_eq ha,show -(1 + -ν) = ν + -1 by ring,
    Real.rpow_add ha,Real.rpow_neg ha.le,Real.rpow_one]

theorem read_as_smul (A : SchauderPatch) (P : BackgroundScale) (ν : ℝ) (u : OneForm) :
    A.read P ν u = fun x => (A.scale P)^ν • A.unweighted P u x := by
  cases A with
  | flat x => simp [read,unweighted,scale]
  | cone b i r z =>
    funext x j
    simp only [read,unweighted,scale,Dilation.form,Pi.smul_apply,smul_eq_mul,one_mul]
  | cap b i z =>
    funext x
    simp only [read,unweighted,scale,realCap,asReal,capNormal,multiplier_rpow P.ha,
      coeff_smul,smul_smul]

/-- The physical radius need only be bounded above by a multiple of
the chart scale. The same conversion applies to the Hessian oscillation. -/
theorem unweight {A : SchauderPatch} {P : BackgroundScale} {ν α δ B s K : ℝ}
    {u : OneForm} (h : A.estimate P ν α δ B u) (hb : 0 ≤ B) (lo : 0 < ν)
    (hs : 0 < s) (hk : 0 < K) (ht : 0 < A.scale P) (comp : s ≤ K * A.scale P) :
    OnBall (A.unweighted P u) A.center δ α (K^ν * B / s^ν) := by
  have hp := Real.rpow_pos_of_pos ht ν
  have H := OnBall.smul h ((A.scale P)^ν)⁻¹
  rw [read_as_smul] at H
  simp only [smul_smul,inv_mul_cancel₀ hp.ne',one_smul] at H
  refine H.mono (Set.Subset.refl _) ?_
  rw [abs_of_nonneg (inv_nonneg.mpr hp.le),← div_eq_inv_mul,
    div_le_div_iff₀ hp (Real.rpow_pos_of_pos hs ν)]
  have hpow := Real.rpow_le_rpow hs.le comp lo.le
  rw [Real.mul_rpow hk.le ht.le] at hpow
  exact (mul_le_mul_of_nonneg_left hpow hb).trans_eq (by ring)

end Physical.CutMetric.SchauderPatch
end Ricci5.Kummer.Concentration

