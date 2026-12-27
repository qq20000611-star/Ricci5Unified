import Ricci5.KummerOrbitCapSymbol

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

def scaledFrame (M : IndependentMarking) (i : ChartIndex) (o : C2) (r t : ℝ) (x : C2) :
    ChartTriple := fun j => liftTwo r t (M.markedTest (component j) i (zoom o r t x))

theorem scaledFrame_smooth (M : IndependentMarking) (i : ChartIndex) (o : C2) (r t : ℝ) (x : C2) :
    ContDiffAt ℝ ∞ (M.scaledFrame i o r t) x := by
  apply contDiffAt_pi.mpr
  intro j
  have hj : ContDiffAt ℝ ∞ (M.markedTest (component j) i) (zoom o r t x) :=
    ((M.tip (index i)).field_exact (component j) i _).smooth
  exact (liftTwo r t).contDiff.contDiffAt.comp x (hj.comp x (zoom_smooth o r t).contDiffAt)

theorem cap_scaled_symbol (M : IndependentMarking) (b : Tip) (s : Bool) (o : C2)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    M.scaledRows (.cap b s) o r t = capSymbol ∘ M.scaledFrame (.cap b s) o r t := by
  let i := ChartIndex.cap b s
  have ac : Complex.normSq i.areaCoefficient = 1/4 := by
    unfold i
    cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  funext x
  apply ContinuousLinearMap.ext
  intro D
  funext k
  let F := M.markedTest (component k) i (zoom o r t x)
  change formPfCross (liftTwo r⁻¹ t⁻¹ D) F / (2*Complex.normSq i.areaCoefficient) =
    2 * formPfCross D (liftTwo r t F)
  have e := cross_liftTwo (inv_pos.mpr hr) (inv_pos.mpr ht) D (liftTwo r t F)
  rw [liftTwo_inverse hr ht] at e
  rw [ac,e];ring

theorem cap_frame_member (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose)
    (b : Tip) (u : Bool) [Nonempty (ChartIndex.cap b u).domain]
    (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {x : C2} (hx : x ∈ M.zoomDomain (.cap b u) o r t) {G : ℝ}
    (bd : ‖M.scaledFrame (.cap b u) o r t x‖ ≤ G) :
    M.scaledFrame (.cap b u) o r t x ∈ capFrameSet G := by
  let i := ChartIndex.cap b u
  let q : i.domain := ⟨zoom o r t x,i.chart_target ▸ hx.1⟩
  let F := i.atParam q
  let y := i.param q
  let B := M.scaledFrame i o r t x
  have act : y ∈ F.index.active M.atlas.S := mem_univ _
  have eq (j k : Fin 3) : 2 * formPfCross (B k) (B j) = M.wedgeDensity y j k := by
    have e : M.scaledRows i o r t x (B k) j = M.wedgeInFrame F j k := by
      simp only [B,scaledFrame,scaledRows,ContinuousLinearMap.comp_apply,liftTwo_inverse hr ht]
      exact M.marked_entry F act j k
    rw [show M.scaledRows i o r t = capSymbol ∘ M.scaledFrame i o r t from M.cap_scaled_symbol b u o hr ht] at e
    exact e.trans ((M.frame_sum h F act j k).trans (M.frame_sum h _ (M.atlas.frame_active y) j k).symm)
  refine ⟨mem_closedBall_zero_iff.mpr bd,?_⟩
  intro v
  have quad := frame_quadratic eq v
  obtain ⟨k,e⟩ := M.density_model h y
  have md := (abs_le.mp (det y)).1
  rw [e,raw_det _ (realizes_pos h k)] at md
  rw [e,raw_quadratic] at quad
  change (v ⬝ᵥ v)/8 ≤ formPf (tripleMap B v)
  linarith only [quad,unit_projection_sq (realizes_pos h k) v,
    mul_le_mul_of_nonneg_right md (sq_nonneg (unitCoord (p k) ⬝ᵥ v))]

end Ricci5.Kummer.Forms.IndependentMarking
