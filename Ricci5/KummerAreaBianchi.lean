import Ricci5.KummerAreaDecay
import Ricci5.KummerAreaRate
import Ricci5.KummerBianchiProfile
import Ricci5.KummerBianchiGerm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual Bianchi source of the radial deformation in the
fixed normalized charts. Both the trace and divergence use the
varied metric, and the tensor is its actual parameter derivative. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open LocalMetric.ShiftedSlice

def areaBianchi (P : BackgroundScale) (A : SchauderPatch) (i : I) (z : ℝ × E) : ℝ :=
  bianchi (areaMatrix P (capScaleChange P z.1) A) (areaRate P A z.1) z.2 i

def bianchiProfile (q : AreaLabel) (i : I) (z : ℝ × E) : ℝ :=
  bianchi (areaProfile (z.1,q)) (excessRate (z.1,q)) z.2 i

theorem area_bianchi_factor {P : BackgroundScale} {A : SchauderPatch} {δ b : ℝ} {y : Resolved}
    (small : SmallScale P capScaleThreshold) (valid : A.valid P y δ)
    (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2)) {x : E} (hx : x ∈ ball A.center δ) (i : I) :
    areaBianchi P A i (b,x) = (P.a / A.scale P)^4 * bianchiProfile (areaLabel P A) i (b,x) := by
  have hit := ball_subset_closedBall hb
  have h := mem_closedBall.mp hit
  rw [Real.dist_eq,abs_le] at h
  have pos : 0 < b := by linarith only [h.1]
  have m := areaMatrix_eq valid le pos (capScaleChange_a small hit) (capScaleChange_S P b)
  have g := m.symm.eventuallyEq_of_mem
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
  have t : areaRate P A b =ᶠ[𝓝 x] fun z => (P.a / A.scale P)^4 •
      excessRate (b,areaLabel P A) z :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hz =>
      area_rate_factor small valid le hb hz
  exact congrFun (bianchi_scale_germ g t) i

theorem area_bianchi_decay {δ : ℝ} (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : List (Option I), ∃ C : ℝ, 0 < C ∧
      AreaDecay δ r C l areaBianchi := by
  apply scaled_profile_decay hd le (H:=bianchiProfile)
  · intro ε h z hz i
    have rate (j k : I) : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : (ℝ × AreaLabel) × E => excessRate w.1 w.2 j k) z :=
      profile_mix_smooth (G:=fun v => areaExcessProfile v.1 v.2 j k)
        (relative_profile_smooth le z hz j k) [none]
    exact bianchi_profile_smooth (g:=areaProfile) (T:=excessRate) (h.smooth z hz) rate
      (h.pos z hz) i
  · intro P A b y small valid hb x hx i l
    have e : areaBianchi P A i =ᶠ[𝓝 (b,x)]
        fun w => (P.a / A.scale P)^4 * bianchiProfile (areaLabel P A) i w := by
      filter_upwards [continuous_fst.continuousAt.eventually (isOpen_ball.mem_nhds hb),
        continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hx)] with w hw hr
      exact area_bianchi_factor small valid le hw hr i
    rw [mixD_germ e l,mixD_const_mul]

end Ricci5.Kummer.RealGeometry
