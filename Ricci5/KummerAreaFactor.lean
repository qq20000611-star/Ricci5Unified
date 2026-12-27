import Ricci5.KummerRelativeMetric
import Ricci5.KummerSmoothProfileJoin
import Ricci5.KummerMixedPartial
import Ricci5.KummerPatchRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact separation of the fourth power of the scale ratio on a
fixed coordinate patch, including real germs at interior points. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem area_factor {P : BackgroundScale} {A : SchauderPatch} {δ b : ℝ} {y : Resolved}
    (valid : A.valid P y δ) (le : δ ≤ 1/4) {x : E} (hx : x ∈ closedBall A.center δ) :
    areaProfile (b,areaLabel P A) x - 1 =
      (P.a / A.scale P)^4 • areaExcessProfile (b,areaLabel P A) x := by
  cases A with
  | flat w =>
    simp [areaProfile,areaLabel,areaExcessProfile,FlatCone.flatMetric]
  | cap k i z =>
    simp [areaProfile,areaLabel,areaExcessProfile,SchauderPatch.scale,P.ha.ne']
  | cone k i r z =>
    have mem : coord z ∈ unitCenters := by
      change flatNorm (coord.symm (coord z)) = 1
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact valid.1.1.2.1
    have lo := unitCenters_lower mem (closedBall_subset_closedBall le hx)
    have hw : 0 < flatNorm (coord.symm x) := lt_of_lt_of_le (by norm_num) lo
    simp only [areaProfile,areaLabel,areaExcessProfile,joinMetric_left,SchauderPatch.scale]
    exact shellExcess_eq (v:=(b,coneLabel P r z)) (pow_nonneg
      (div_nonneg P.ha.le valid.1.1.1.le) 4) hw

def areaEntry (P : BackgroundScale) (A : SchauderPatch) (i j : I) (z : ℝ × E) :=
  areaMatrix P (capScaleChange P z.1) A z.2 i j

def areaEntryError (P : BackgroundScale) (A : SchauderPatch) (i j : I) (z : ℝ × E) :=
  areaEntry P A i j z - (1 : Square) i j

def excessEntry (q : AreaLabel) (i j : I) (z : ℝ × E) :=
  areaExcessProfile (z.1,q) z.2 i j

theorem area_mixed_factor {P : BackgroundScale} {A : SchauderPatch} {δ b : ℝ} {y : Resolved}
    (small : SmallScale P capScaleThreshold) (valid : A.valid P y δ)
    (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2)) {x : E} (hx : x ∈ ball A.center δ)
    (i j : I) (l : List (Option I)) :
    mixD l (areaEntryError P A i j) (b,x) =
      (P.a / A.scale P)^4 * mixD l (excessEntry (areaLabel P A) i j) (b,x) := by
  have germ : areaEntryError P A i j =ᶠ[𝓝 (b,x)]
      fun w => (P.a / A.scale P)^4 * excessEntry (areaLabel P A) i j w := by
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_ball.mem_nhds hb),
      continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hx)] with w hw hr
    have hit : w.1 ∈ closedBall (1:ℝ) (1/2) := ball_subset_closedBall hw
    have h := mem_closedBall.mp hit
    rw [Real.dist_eq,abs_le] at h
    have pos : 0 < w.1 := by linarith only [h.1]
    have loc : w.2 ∈ closedBall A.center δ := ball_subset_closedBall hr
    have eq := areaMatrix_eq valid le pos (capScaleChange_a small hit) (capScaleChange_S P w.1) loc
    have e := area_factor (b:=w.1) valid le loc
    rw [eq] at e
    exact congrArg (fun m : Square => m i j) e
  rw [mixD_germ germ l,mixD_const_mul]

end Ricci5.Kummer.RealGeometry
