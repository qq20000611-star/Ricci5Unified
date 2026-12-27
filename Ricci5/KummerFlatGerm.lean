import Ricci5.KummerHomotheticCharts
import Ricci5.KummerExteriorPair

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The physical matrix on a patch centered in the exterior is locally
independent of the area parameter. This remains true if the chosen patch
is a cap or cone patch, and includes the endpoints of the closed interval. -/
noncomputable section
open Filter Topology Metric Function
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem radialMetric_pos_closed_at {P : BackgroundScale} {δ b : ℝ} {y : Resolved}
    {A : SchauderPatch} {x : E} (sm : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4) (hb : b ∈ closedBall (1:ℝ) (1/2))
    (hx : x ∈ ball A.center δ) : (radialMetric P A b x).PosDef := by
  have h := ball_subset_closedBall hx
  cases A with
  | flat z => exact (regular_flat x).at_point
  | cap k i z =>
    have bound := mem_closedBall.mp hb
    rw [Real.dist_eq,abs_le] at bound
    have pos : 0 < b := by linarith only [bound.1]
    rw [radialMetric, ← areaMatrix_eq valid le pos (capScaleChange_a sm hb) (capScaleChange_S P b) h]
    simp only [areaProfile,areaLabel,joinMetric_right,joinMetric_left]
    exact gram_positive pos _
  | cone k i r z =>
    have hr : 0 < r := valid.1.1.1
    have inside : x ∈ coneDomain i r := valid.2.2 h
    have ne : x ≠ 0 := by
      have hn : lead i (coord.symm x) ≠ 0 := inside.1
      rintro rfl
      cases i <;> simp [lead] at hn
    rw [radialMetric, areaMatrix, SchauderPatch.metric, LocalMetric.ShiftedSlice.Dilation.metric,
      LocalMetric.ShiftedSlice.Dilation.coord, zero_add]
    exact (regular_annulus (capScaleChange P b) (smul_ne_zero hr.ne' ne) inside.2).at_point

set_option maxHeartbeats 1500000 in
theorem exterior_area_germ {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ : ℝ}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1/4)
    (sm : SmallScale P capScaleThreshold) {y : Resolved} (hy : y ∈ exterior P.S)
    {b : ℝ} (hb : b ∈ closedBall (1:ℝ) (1/2)) :
    areaPath P p b y =ᶠ[𝓝 (p y).center] areaPath P p 1 y := by
  let x := (p y).center
  have hx : x ∈ ball (p y).center δ := mem_ball_self hd
  let g := fun c t => (p y).scale P ^ 2 • areaPath P p c y t
  let w := fun f => (p y).read P 1 f
  have sites (c : ℝ) (hc : c ∈ closedBall (1:ℝ) (1/2)) :
      ∀ᶠ z in 𝓝 x, Nonempty (RoughSite (capScaleChange P c) (g c) w z) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    apply area_site (capScaleChange_S P c) (valid y) hz
    filter_upwards [isOpen_ball.mem_nhds hz] with a ha
    exact radialMetric_pos_closed_at sm (valid y) le hc ha
  obtain ⟨s⟩ := (sites 1 (mem_closedBall_self (by norm_num))).self_of_nhds
  obtain ⟨q,hq,_⟩ := s.data.self_of_nhds
  let _ : Nonempty s.index.domain := ⟨q⟩
  let F := s.index.chart.symm ∘ s.param
  have center : F x = y := by
    change s.index.chart.symm (s.param x) = y
    rw [hq,s.index.chart_symm_param q]
    exact center_site_eq (valid y) hd (site_read_point s q hq)
  have near : ∀ᶠ z in 𝓝 x, F z ∈ exterior P.S := by
    have ct : ContinuousAt F x := s.pullback.self_of_nhds.1.continuousAt
    exact ct.eventually ((exterior_open _).mem_nhds (center.symm ▸ hy))
  let t := s.replaceMetric (sites b hb)
  let _ : Nonempty t.index.domain := ⟨q⟩
  filter_upwards [near,s.pullback,t.pullback] with z hz hs ht
  have pair (c : ℝ) (v r : TangentSpace realModel (F z)) :
      (smoothMetric (capScaleChange P c)).inner (F z) v r = pairing P (F z) v r := by
    rw [smoothMetric_pair]
    exact exterior_pairing_eq P _ (capScaleChange_S P c) hz v r
  ext i j
  apply mul_left_cancel₀ (sq_pos_of_pos (valid y).scale_pos).ne'
  change g b z i j = g 1 z i j
  rw [ht.2.2.1,hs.2.2.1]
  exact (pair b _ _).trans (pair 1 _ _).symm

end Ricci5.Kummer.RealGeometry
