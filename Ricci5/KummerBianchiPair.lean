import Ricci5.KummerBianchiChange
import Ricci5.KummerBianchiHomothety
import Ricci5.KummerSitePairs
import Ricci5.KummerPullDerivative
import Ricci5.KummerAreaRateRegular
import Ricci5.KummerAreaSite

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The change of coordinates comes from the reference atlas.
Comparison of all covector tests then forces the metric change for
every nearby background, so the same Jacobian pulls back the rate. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice

variable {P : BackgroundScale} {δ b : ℝ} {A B : SchauderPatch} {y z : Resolved}
    {x : E} {F : E → E}

def radialMetric (P : BackgroundScale) (A : SchauderPatch) (b : ℝ) :=
  areaMatrix P (capScaleChange P b) A

def radialGauge (P : BackgroundScale) (A : SchauderPatch) (b : ℝ) :=
  bianchi (radialMetric P A b) (areaRate P A b)

set_option maxHeartbeats 1400000 in
theorem bianchi_pair (sm : SmallScale P capScaleThreshold)
    (va : A.valid P y δ) (vb : B.valid P z δ) (le : δ ≤ 1/4)
    (hb : b ∈ ball (1:ℝ) (1/2)) (hx : x ∈ ball A.center δ) (hy : F x ∈ ball B.center δ)
    (ra : ∀ c ∈ ball (1:ℝ) (1/2), ∀ w ∈ ball A.center δ,
      LocalMetric.RegularAt (radialMetric P A c) w)
    (rb : ∀ c ∈ ball (1:ℝ) (1/2), ∀ w ∈ ball B.center δ,
      LocalMetric.RegularAt (radialMetric P B c) w)
    (dF : ContDiffAt ℝ 3 F x)
    (pair : ∀ᶠ w in 𝓝 x, ∀ f v, A.read P 1 f w ⬝ᵥ v =
      B.read P 1 f (F w) ⬝ᵥ fderiv ℝ F w v) :
    radialGauge P A b x = pullForm F (radialGauge P B b) x := by
  let a := (A.scale P)^2
  let d := (B.scale P)^2
  have ha : 0 < a := sq_pos_of_pos va.scale_pos
  have hd : 0 < d := sq_pos_of_pos vb.scale_pos
  have both : ∀ᶠ w in 𝓝 x,
      a • radialMetric P A b w = (jac F w)ᵀ * (d • radialMetric P B b (F w)) * jac F w ∧
      a • areaRate P A b w = (jac F w)ᵀ * (d • areaRate P B b (F w)) * jac F w := by
    filter_upwards [isOpen_ball.mem_nhds hx,dF.continuousAt.eventually (isOpen_ball.mem_nhds hy),
      dF.eventually (by norm_num),pair] with w hw hu df p
    have m (c : ℝ) (hc : c ∈ ball (1:ℝ) (1/2)) :
        a • radialMetric P A c w = (jac F w)ᵀ * (d • radialMetric P B c (F w)) * jac F w := by
      obtain ⟨s⟩ := area_site (capScaleChange_S P c) va hw (ra c hc w hw).positive
      obtain ⟨t⟩ := area_site (capScaleChange_S P c) vb hu (rb c hc _ hu).positive
      exact site_metric_of_pairs s t (df.differentiableAt (by norm_num)) p
    exact ⟨m b hb,pull_derivative (G:=fun c => radialMetric P A c w)
      (H:=fun c => radialMetric P B c (F w)) (area_rate_hasDerivAt sm va le hb hw)
      (area_rate_hasDerivAt sm vb le hb hu) (Filter.eventually_of_mem (isOpen_ball.mem_nhds hb) m)⟩
  have c : Change.MetricChangeAt (fun w => a • radialMetric P A b w)
      (fun w => d • radialMetric P B b w) F x :=
    ⟨regular_smul (ra b hb x hx) ha,regular_smul (rb b hb _ hy) hd,
      dF,both.mono fun _ h => h.1⟩
  have r : EntryDiff (fun w => d • areaRate P B b w) (F x) :=
    fun i j => (area_rate_regular sm vb le hb hy i j).const_mul d
  have e := bianchi_change (T:=fun w => a • areaRate P A b w) c r (both.mono fun _ h => h.2)
  rw [bianchi_homothety _ _ x ha,pullForm,bianchi_homothety _ _ _ hd] at e
  exact e

end Ricci5.Kummer.RealGeometry
