import Ricci5.KummerRaisedLie
import Ricci5.KummerChartGauge
import Ricci5.KummerBianchiPair

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coordinate changes for the corrected area derivative. The metric
identity is obtained along the whole area path by testing covectors.
Its derivative and the raised Lie term have the same two scale factors. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change
open GaugeWeight

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ b : ℝ}
  {y z : Resolved} {x : E} {F : E → E}

def areaHorizontal (b : ℝ) (w : WeightedC2 P p ν α δ) (y : Resolved) : MetricField :=
  areaRate P (p y) b - raisedLie (areaPath P p b y) (chartGauge w y)

theorem chartGauge_scaled_read (w : WeightedC2 P p ν α δ) (va : (p y).valid P y δ) :
    (p y).scale P ^ 2 • chartGauge w y = (p y).read P 1 (WeightedC2.toForm w) := by
  rw [chartGauge_unweight w va,smul_smul,sq,mul_assoc,mul_inv_cancel₀ va.scale_pos.ne',
    mul_one,SchauderPatch.read_as_smul,Real.rpow_one]
  rfl

theorem chartGauge_pair (w : WeightedC2 P p ν α δ)
    (va : (p y).valid P y δ) (vb : (p z).valid P z δ)
    (dF : ContDiffAt ℝ 3 F x)
    (pair : ∀ᶠ r in 𝓝 x, ∀ f v, (p y).read P 1 f r ⬝ᵥ v =
      (p z).read P 1 f (F r) ⬝ᵥ fderiv ℝ F r v) :
    (p y).scale P ^ 2 • chartGauge w y =ᶠ[𝓝 x]
      pullForm F ((p z).scale P ^ 2 • chartGauge w z) := by
  rw [chartGauge_scaled_read w va,chartGauge_scaled_read w vb]
  filter_upwards [dF.eventually (by norm_num),pair] with r df hr
  exact form_of_pair (df.differentiableAt (by norm_num)) (hr (WeightedC2.toForm w))

set_option maxHeartbeats 1400000 in
theorem areaHorizontal_pair (w : WeightedC2 P p ν α δ) (sm : SmallScale P capScaleThreshold)
    (va : (p y).valid P y δ) (vb : (p z).valid P z δ) (le : δ ≤ 1/4)
    (hb : b ∈ ball (1:ℝ) (1/2)) (hx : x ∈ ball (p y).center δ)
    (hy : F x ∈ ball (p z).center δ)
    (ra : ∀ c ∈ ball (1:ℝ) (1/2), ∀ r ∈ ball (p y).center δ,
      LocalMetric.RegularAt (areaPath P p c y) r)
    (rb : ∀ c ∈ ball (1:ℝ) (1/2), ∀ r ∈ ball (p z).center δ,
      LocalMetric.RegularAt (areaPath P p c z) r)
    (dF : ContDiffAt ℝ 3 F x)
    (pair : ∀ᶠ r in 𝓝 x, ∀ f v, (p y).read P 1 f r ⬝ᵥ v =
      (p z).read P 1 f (F r) ⬝ᵥ fderiv ℝ F r v) :
    (p y).scale P ^ 2 • areaHorizontal b w y x =
      (jac F x)ᵀ * ((p z).scale P ^ 2 • areaHorizontal b w z (F x)) * jac F x := by
  let a := (p y).scale P ^ 2
  let d := (p z).scale P ^ 2
  have ha : 0 < a := sq_pos_of_pos va.scale_pos
  have hd : 0 < d := sq_pos_of_pos vb.scale_pos
  have met : ∀ᶠ r in 𝓝 x, ∀ c ∈ ball (1:ℝ) (1/2),
      a • areaPath P p c y r = (jac F r)ᵀ * (d • areaPath P p c z (F r)) * jac F r := by
    filter_upwards [isOpen_ball.mem_nhds hx,dF.continuousAt.eventually (isOpen_ball.mem_nhds hy),
      dF.eventually (by norm_num),pair] with r hr hr' df pr
    intro c hc
    obtain ⟨s⟩ := area_site (capScaleChange_S P c) va hr (ra c hc r hr).positive
    obtain ⟨t⟩ := area_site (capScaleChange_S P c) vb hr' (rb c hc _ hr').positive
    exact site_metric_of_pairs s t (df.differentiableAt (by norm_num)) pr
  have rate : a • areaRate P (p y) b x =
      (jac F x)ᵀ * (d • areaRate P (p z) b (F x)) * jac F x :=
    pull_derivative (G:=fun c => areaPath P p c y x) (H:=fun c => areaPath P p c z (F x))
      (area_rate_hasDerivAt sm va le hb hx) (area_rate_hasDerivAt sm vb le hb hy)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hb) met.self_of_nhds)
  have c : Change.MetricChangeAt (fun r => a • areaPath P p b y r)
      (fun r => d • areaPath P p b z r) F x :=
    ⟨regular_smul (ra b hb x hx) ha,regular_smul (rb b hb _ hy) hd,
      dF,met.mono fun _ h => h b hb⟩
  have lie := raisedLie_scaled_change ha hd c
    (u:=chartGauge w y) (v:=chartGauge w z)
    (contDiffAt_pi.mp (chartGauge_regular w y hx)) (contDiffAt_pi.mp (chartGauge_regular w z hy))
    (chartGauge_pair w va vb dF pair)
  simp only [areaHorizontal,Pi.sub_apply,smul_sub,Matrix.mul_sub,Matrix.sub_mul]
  exact congrArg₂ (· - ·) rate lie

end Ricci5.Kummer.RealGeometry
