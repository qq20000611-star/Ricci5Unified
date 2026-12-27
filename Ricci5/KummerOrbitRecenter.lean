import Ricci5.KummerOrbitJetEmbedding

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem jet_zoom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List C2) (x : C2) (c : ℝ) {B : C2 → E} (hb : ContDiffAt ℝ ∞ B x) :
    jetList l (B ∘ zoom x c c) 0 = c^l.length • jetList l B x := by
  let f := zoom x c c
  have z : f 0 = x := by simp [f,zoom]
  induction l generalizing B with
  | nil => change B (f 0) = _;rw [z];simp [jetList]
  | cons v l ih =>
    let L := c • ContinuousLinearMap.id ℝ E
    have ge : along v (B ∘ f) =ᶠ[𝓝 0] L ∘ (along v B ∘ f) := by
      have hf : Tendsto f (𝓝 0) (𝓝 x) := z ▸ (show ContinuousAt f 0 from (zoom_smooth x c c).continuous.continuousAt)
      filter_upwards [hf.eventually ((hb.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually
        (by simp))] with y hy
      have e := (hy.differentiableAt (by simp)).hasFDerivAt.comp y
        ((zoom_smooth x c c).differentiable (by simp) y).hasFDerivAt
      change fderiv ℝ (B ∘ zoom x c c) y v = c • fderiv ℝ B (f y) v
      rw [e.fderiv,zoom_deriv,ContinuousLinearMap.comp_apply,
        show stretchMap c c v = c • v from rfl,map_smul]
    have sm : ContDiffAt ℝ ∞ (along v B) x := jet_smooth [v] hb
    have sm' : ContDiffAt ℝ ∞ (along v B ∘ f) 0 :=
      ContDiffAt.comp 0 (by rw [z];exact sm) (zoom_smooth x c c).contDiffAt
    rw [jetList,(jet_germ l ge).self_of_nhds,jet_linear l L sm',ih sm]
    change c • (c^l.length • jetList l (along v B) x) = _
    rw [smul_smul,List.length_cons,pow_succ',jetList]

theorem recenter_chart (i : ChartIndex) (o x : C2) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (b : SmoothPotentialTriple) :
    chartTriple i (zoom o r r x) (r*c) (r*c) b = chartTriple i o r r b ∘ zoom x c c := by
  funext z j
  have e : zoom (zoom o r r x) (r*c) (r*c) z = zoom o r r (zoom x c c z) := by
    change o + r • x + (r*c) • z = o + r • (x + c • z)
    rw [smul_add,mul_smul,add_assoc]
  simp only [chartTriple,Function.comp_apply,scaledExact,liftTwo_same hr,liftTwo_same (mul_pos hr hc),e]

def CenterBound (M : IndependentMarking) (b : SmoothPotentialTriple) (S : ℝ) : Prop :=
  ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2) {r : ℝ}, 0 < r →
    closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r →
    ∀ l : List C2, Short l → l.length ≤ 4 →
      ‖jetList l (chartTriple (.window w) o r r b) 0‖^2 ≤ S

theorem CenterBound.local_small {M : IndependentMarking} {b : SmoothPotentialTriple} {S : ℝ}
    (h : M.CenterBound b S) (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2)
    {r : ℝ} (hr : 0 < r) (sub : closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r) :
    JetSmall (closedBall 0 (3/2)) (chartTriple (.window w) o r r b) (65536*S) := by
  intro l hs hl x hx
  let c : ℝ := 1/4
  have cp : 0 < c := by norm_num [c]
  have incl : closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) (zoom o r r x) (r*c) (r*c) := by
    intro y hy
    have e : zoom (zoom o r r x) (r*c) (r*c) y = zoom o r r (zoom x c c y) := by
      change o + r • x + (r*c) • y = o + r • (x + c • y)
      rw [smul_add,mul_smul,add_assoc]
    apply Set.mem_preimage.mpr
    rw [e]
    apply sub
    apply mem_closedBall_zero_iff.mpr
    change ‖x + c • y‖ ≤ 2
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp]
    unfold c
    linarith only [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy]
  have z := h w _ (mul_pos hr cp) incl l hs hl
  let i := ChartIndex.window w
  have dx : zoom o r r x ∈ i.domain :=
    i.chart_target ▸ (sub (closedBall_subset_closedBall (by norm_num : (3:ℝ)/2 ≤ 2) hx)).1
  rw [recenter_chart _ _ _ hr cp,jet_zoom l x c (chartTriple_smooth b dx),
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at z
  have pw : (c^4)^2 ≤ (c^l.length)^2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one cp.le (by norm_num [c]) hl) _
  have le := (mul_le_mul_of_nonneg_right pw (sq_nonneg _)).trans z
  unfold c at le
  linarith only [le]

end Ricci5.Kummer.Forms.IndependentMarking
