import Ricci5.KummerOrbitSpatialJet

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
open Metric


local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


theorem quantitative_patch :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (o : C2) (r t D : ℝ), closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t →
    ∀ (u : ℕ → SmoothPotentialTriple), (∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges u F) →
    (∀ n, SmoothWindow (chartTriple i o r t (u (n+1))) D) →
    SpatialBound (patchLimit i o r t u) (Real.sqrt (C*D)) := by
  obtain ⟨C,cp,bd⟩ := interior_jets
  refine ⟨C,cp,?_⟩
  intro M i inst o r t D dom u cv reg
  have h := classical_patch (M:=M) cv i o dom reg
  apply spatial_of_lists (Real.sqrt_nonneg _) h.1
  intro l hs len x hx
  have conv := (h.2.2 l hs len).1
  have xx := conv.tendsto_at hx
  constructor
  · apply le_of_tendsto xx.norm
    exact Eventually.of_forall fun n => Real.le_sqrt_of_sq_le
      (bd M i o r t dom _ (reg n) x (ball_subset_closedBall hx) l hs (by omega))
  intro y hy
  apply le_of_tendsto (xx.dist (conv.tendsto_at hy))
  apply Eventually.of_forall
  intro n
  let a := u (n+1)
  have ha := reg n
  have hx' := ball_subset_closedBall hx
  have hy' := ball_subset_closedBall hy
  let B := chartTriple i o r t a
  have sm (z) (hz : z ∈ closedBall (0:C2) (1/2)) : ContDiffAt ℝ ∞ B z :=
    chartTriple_smooth a (i.chart_target ▸ (dom
      (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) hz)).1)
  rw [dist_eq_norm,dist_eq_norm]
  apply (convex_closedBall (0:C2) (1/2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun z hz => (jet_smooth l (sm z hz)).differentiableAt (by simp)) _ hy' hx'
  intro z hz
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro v hv
  have sh : Short (l ++ [v]) := by
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact hs _ h
    rw [List.mem_singleton.mp h,hv]
  have e := bd M i o r t dom a ha z hz _ sh (by simp;omega)
  rw [jet_append] at e
  exact Real.le_sqrt_of_sq_le e



def approximateTriple (M : IndependentMarking) (A : Mat) (i : ChartIndex)
    (o : C2) (r t : ℝ) (x : C2) : ChartTriple :=
  fun j => liftTwo r t (M.markedTest (axis (A j)) i (zoom o r t x))

def tripleDifference (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (i : ChartIndex) (o : C2) (r t : ℝ) (x : C2) : ChartTriple :=
  (fun j => M.localTriple A u i o r t j x) - M.approximateTriple A i o r t x

theorem tripleDifference_eq (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (i : ChartIndex) (o : C2) (r t : ℝ) :
    M.tripleDifference A u i o r t = patchLimit i o r t u := by
  funext x j
  simp [tripleDifference,approximateTriple,localTriple]

def SpatialTriple (M : IndependentMarking) (A : Mat) (a θ C : ℝ) (u : ℕ → SmoothPotentialTriple) :=
  M.ScaleCover a θ fun y i o r t =>
    SpatialBound (M.tripleDifference A u i o r t)
      (C * a^(117/32:ℝ) / radiusAt a y^(5/4:ℝ))

theorem scaled_limit {J : ℝ} (jp : 0 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : IndependentMarking) (A : Mat) (a θ : ℝ)
      (u : ℕ → SmoothPotentialTriple), 0 < a → M.ScaledOrbit a θ J u →
      (∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges u F) → M.SpatialTriple A a θ C u := by
  obtain ⟨W,wp,bd⟩ := quantitative_patch
  refine ⟨Real.sqrt (W*J),Real.sqrt_nonneg _,?_⟩
  intro M A a θ u ap cover cv y
  obtain ⟨i,inst,o,r,t,eq,pr,pt,dom,geom,reg⟩ := cover y
  refine ⟨i,inst,o,r,t,eq,pr,pt,dom,geom,?_⟩
  have e := bd M i o r t _ dom u cv reg
  have ep : 0 < errorSize a := Real.rpow_pos_of_pos ap _
  rw [←mul_assoc,Real.sqrt_mul (mul_nonneg wp.le jp),localError,
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq ep.le,Real.sqrt_sq (physicalWeight_pos ap y).le,
    ←mul_div_assoc] at e
  dsimp only
  rw [tripleDifference_eq]
  exact e

end Ricci5.Kummer.Forms.IndependentMarking
