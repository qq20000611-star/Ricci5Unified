import Ricci5.KummerCommonTipPair
import Ricci5.KummerAdditiveCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The rescaled pullback identity for two arbitrary interior charts
holds as a spatial germ simultaneously for all admissible parameters.
The centering of neither of the two coordinates is prescribed. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 2100000 in
theorem additive_metric_pair {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {δ m : ℝ} {y z : Resolved} {x : E} {F : E → E}
    (sm : SmallScale P capScaleThreshold) (valid : ∀ y, (p y).valid P y δ)
    (hd : 0 < δ) (le : δ ≤ 1/4)
    (hx : x ∈ ball (p y).center δ) (hy : F x ∈ ball (p z).center δ)
    (dF : ContDiffAt ℝ 3 F x)
    (pair : ∀ᶠ r in 𝓝 x, ∀ f v, (p y).read P 1 f r ⬝ᵥ v =
      (p z).read P 1 f (F r) ⬝ᵥ fderiv ℝ F r v) :
    ∀ᶠ r in 𝓝 x, ∀ u : Tip → ℝ,
      (∀ t, additiveScales m P u t ∈ ball (1:ℝ) (1/2)) →
      (p y).scale P ^ 2 • additiveCharts m P p u y r =
        (jac F r)ᵀ * ((p z).scale P ^ 2 • additiveCharts m P p u z (F r)) * jac F r := by
  filter_upwards [isOpen_ball.mem_nhds hx,dF.continuousAt.eventually (isOpen_ball.mem_nhds hy),
    dF.eventually (by norm_num),pair] with r hr hr' df pr
  have diff := df.differentiableAt (by norm_num)
  obtain ⟨t,useTip⟩ := common_tip_of_pair valid hd hr hr' diff pr
  intro u hits
  let b := additiveScales m P u
  obtain ⟨s⟩ := area_site (capScaleChange_S P (b t)) (valid y) hr
    (areaPath_regular_at sm valid le (hits t) y r hr).positive
  obtain ⟨q⟩ := area_site (capScaleChange_S P (b t)) (valid z) hr'
    (areaPath_regular_at sm valid le (hits t) z _ hr').positive
  have met : (p y).scale P ^ 2 • areaPath P p (b t) y r =
      (jac F r)ᵀ * ((p z).scale P ^ 2 • areaPath P p (b t) z (F r)) * jac F r :=
    site_metric_of_pairs s q diff pr
  unfold additiveCharts scaledCharts
  rw [(useTip b).1,(useTip b).2,smul_comm ((p y).scale P ^ 2),
    smul_comm ((p z).scale P ^ 2),met]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

end Ricci5.Kummer.RealGeometry
