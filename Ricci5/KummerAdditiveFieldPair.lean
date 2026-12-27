import Ricci5.KummerAdditiveMetricPair
import Ricci5.KummerRaisedScaledPair
import Ricci5.KummerAdditiveResidual
import Ricci5.KummerAreaLieChange

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Simultaneous descent of the raised field and its Lie derivative
for the actual normalized metric, without any centering assumption.
The shift has the vector law, the Lie term has the two metric weights. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 2600000 in
theorem additive_field_pair {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {δ m ν α : ℝ} {u : Tip → ℝ} {y z : Resolved} {x : E} {F : E → E}
    (hm : 0 < m) (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1/4)
    (hits : ∀ t, additiveScales m P u t ∈ ball (1:ℝ) (1/2))
    (w : WeightedC2 P p ν α δ)
    (hx : x ∈ ball (p y).center δ) (hy : F x ∈ ball (p z).center δ)
    (dF : ContDiffAt ℝ 3 F x)
    (pair : ∀ᶠ r in 𝓝 x, ∀ f v, (p y).read P 1 f r ⬝ᵥ v =
      (p z).read P 1 f (F r) ⬝ᵥ fderiv ℝ F r v) :
    jac F x *ᵥ additiveShift m u w y x = additiveShift m u w z (F x) ∧
    (p y).scale P ^ 2 • raisedLie (additiveCharts m P p u y) (chartGauge w y) x =
      (jac F x)ᵀ * ((p z).scale P ^ 2 •
        raisedLie (additiveCharts m P p u z) (chartGauge w z) (F x)) * jac F x := by
  let a := (p y).scale P ^ 2
  let d := (p z).scale P ^ 2
  have ha : 0 < a := sq_pos_of_pos (valid y).scale_pos
  have hd' : 0 < d := sq_pos_of_pos (valid z).scale_pos
  let g := additiveCharts m P p u
  have reg (q) (r) (hr : r ∈ ball (p q).center δ) : LocalMetric.RegularAt (g q) r :=
    regular_smul (areaPath_regular_at sm valid le (hits (tipAt q)) q r hr)
      (additiveFactor_pos hm P u)
  have met := (additive_metric_pair (m:=m) sm valid hd le hx hy dF pair).mono
    fun _ e => e u hits
  have e := chartGauge_pair w (valid y) (valid z) dF pair
  have c : Change.MetricChangeAt (fun r => a • g y r) (fun r => d • g z r) F x :=
    ⟨regular_smul (reg y x hx) ha,regular_smul (reg z _ hy) hd',dF,met⟩
  refine ⟨?_,raisedLie_scaled_change ha hd' c (u:=chartGauge w y) (v:=chartGauge w z)
    (contDiffAt_pi.mp (chartGauge_regular w y hx))
    (contDiffAt_pi.mp (chartGauge_regular w z hy)) e⟩
  exact raised_scaled_pair (w:=chartGauge w y x) (v:=chartGauge w z (F x)) ha hd'
    (isUnit_iff_ne_zero.mpr (reg y x hx).at_point.det_pos.ne') met.self_of_nhds e.self_of_nhds

end Ricci5.Kummer.RealGeometry
