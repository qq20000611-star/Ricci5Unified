import Ricci5.KummerParametricMetric
import Ricci5.KummerParametricRough
import Ricci5.KummerParametricSlope
import Ricci5.KummerJetRegularPath

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform coefficients for the actual rough operator of a smooth
metric family. The constant precedes any choice of chart labels. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance boxJet1 : NormedAddCommGroup FullJet := inferInstance
local instance boxJet2 : NormedSpace ℝ FullJet := inferInstance
local instance boxJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance boxJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Set X} {o : X → E} {t ρ δ : ℝ} {g : (ℝ × X) → SecondOrder.MetricField}

def boxSlope (g : (ℝ × X) → SecondOrder.MetricField) (j : I) (z : (ℝ × X) × E) : FullJet →L[ℝ] ℝ :=
  deriv (fun b => roughCLM (g (b,z.1.2)) 1 j z.2) z.1.1

theorem SmoothMetricBox.slope (h : SmoothMetricBox S o t ρ δ g)
    (z : (ℝ × X) × E) (hz : z ∈ chartCylinder S o t ρ δ) (j : I) :
    HasDerivAt (fun b => roughCLM (g (b,z.1.2)) 1 j z.2) (boxSlope g j z) z.1.1 ∧
    ContDiffAt ℝ 1 (boxSlope g j) z :=
  parametric_slope (F:=fun v : (ℝ × X) × E => roughCLM (g v.1) 1 j v.2)
    (roughCLM_parametric_c2 (m:=g) (h.smooth z hz) (h.nonsingular z hz) j)

theorem SmoothMetricBox.slope_bound (h : SmoothMetricBox S o t ρ δ g) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ, ∀ j : I, ∀ x ∈ closedBall (o q) δ,
      ‖boxSlope g j ((b,q),x)‖ ≤ M ∧
      ‖boxSlope g j ((b,q),x) - boxSlope g j ((t,q),x)‖ ≤ M * dist b t ∧
      ∀ y ∈ closedBall (o q) δ,
        ‖boxSlope g j ((b,q),x) - boxSlope g j ((b,q),y)‖ ≤ M * dist x y := by
  choose A pos val time space using fun j : I =>
    cylinder_bound (F:=boxSlope g j) h.compact h.centers
      (fun z hz => (h.slope z hz j).2)
  obtain ⟨M,upper⟩ := (Set.finite_range A).bddAbove
  have up (j : I) : A j ≤ M := upper (Set.mem_range_self j)
  refine ⟨M,(pos 0).trans_le (up 0),?_⟩
  intro q hq b hb j x hx
  refine ⟨(val j ((b,q),x) ⟨hb,hq,hx⟩).trans (up j),?_,?_⟩
  · exact (time j q hq b hb t (mem_closedBall_self h.radius.le) x hx).trans
      (mul_le_mul_of_nonneg_right (up j) dist_nonneg)
  · intro y hy
    exact (space j q hq b hb x hx y hy).trans (mul_le_mul_of_nonneg_right (up j) dist_nonneg)

def boxMetrics (g : (ℝ × X) → SecondOrder.MetricField) (a : Resolved → X) (b : ℝ) : ChartMetrics :=
  fun y => g (b,a y)

def boxJet (g : (ℝ × X) → SecondOrder.MetricField) (a : Resolved → X) (b : ℝ) : JetRows :=
  fun y j x => boxSlope g j ((b,a y),x)

theorem SmoothMetricBox.lipschitz (h : SmoothMetricBox S o t ρ δ g)
    {p : Resolved → SchauderPatch} (a : Resolved → X) (mem : ∀ y, a y ∈ S)
    (center : ∀ y, o (a y) = (p y).center) :
    LipschitzJetDerivative p δ (boxMetrics g a) (boxJet g a) t := by
  obtain ⟨M,hm,bound⟩ := h.slope_bound
  intro s _ lt
  refine ⟨ρ,M,h.radius,hm.le,?_⟩
  intro b hb y j x hx
  rw [← center] at hx
  have inside := closedBall_subset_ball lt hx
  have full := ball_subset_closedBall inside
  have est := bound (a y) (mem y) b hb j x full
  refine ⟨h.regular (mem y) hb inside,
    (h.slope ((b,a y),x) ⟨hb,mem y,full⟩ j).1,est.2.1,?_⟩
  intro z hz
  rw [← center] at hz
  exact est.2.2 z (closedBall_subset_closedBall lt.le hz)

end Ricci5.Kummer.RealGeometry
