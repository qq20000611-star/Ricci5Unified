import Ricci5.KummerAdditiveResidual
import Ricci5.KummerRawRaise

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Index raising in the metric of prescribed volume uses the unscaled
matrix of the selected tip on the covector divided by the volume factor. -/
noncomputable section
open Metric Matrix
namespace Ricci5.Kummer.RealGeometry
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder LocalMetric.ShiftedSlice

theorem additive_raise_eq {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {m ν α δ : ℝ} {u : Tip → ℝ} (hm : 0 < m) (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hits : ∀ t, additiveScales m P u t ∈ ball (1:ℝ) (1/2))
    (w : WeightedC2 P p ν α δ) (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    additiveShift m u w y x =
      rawRaise P p y x (additiveScales m P u (tipAt y))
        (chartGauge ((additiveFactor m P u)⁻¹ • w) y x) := by
  have reg := areaPath_regular_at sm valid le (hits (tipAt y)) y x hx
  let g := areaPath P p (additiveScales m P u (tipAt y)) y x
  have inv : (additiveFactor m P u • g)⁻¹ = (additiveFactor m P u)⁻¹ • g⁻¹ := by
    let := invertibleOfNonzero (additiveFactor_pos hm P u).ne'
    simpa only [invOf_eq_inv] using!
      Matrix.inv_smul g (additiveFactor m P u) (isUnit_iff_ne_zero.mpr reg.at_point.det_pos.ne')
  unfold additiveShift additiveCharts raisedOne scaledCharts tipwisePath rawRaise
  rw [act_apply,chartGauge_smul,Pi.smul_apply,inv,Matrix.smul_mulVec,Matrix.mulVec_smul]

end Ricci5.Kummer.RealGeometry
