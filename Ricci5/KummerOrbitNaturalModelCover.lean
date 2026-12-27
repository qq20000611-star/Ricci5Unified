import Ricci5.KummerOrbitNaturalModel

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


open scoped Matrix.Norms.Operator

abbrev ChartModel := Labels → ChartIndex → C2 → ℝ → ℝ → C2 → ChartTriple

def SmoothComparison (M : Labels → IndependentMarking) (A : Labels → Mat)
    (u : Labels) (seq : ℕ → SmoothPotentialTriple) (F : ChartModel) (a θ B D : ℝ) : Prop :=
  (M u).ScaleCover a θ fun y i o r t =>
    let U := F u i o r t
    let V := fun x j => (M u).localTriple (A u) seq i o r t j x
    SpatialBound (V-U) (B*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ)) ∧
    SpatialBound (metricGap V U) (D*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ)) ∧
    ∀ x ∈ modeBall, DefiniteFrame (U x) ∧ UnitWedge (V x) ∧
      ContDiffAt ℝ ∞ (fun z : Labels × C2 => F z.1 i o r t z.2) (u,x) ∧
      ContDiffAt ℝ ∞ (fun z : Labels × C2 => metricEntries (F z.1 i o r t z.2)) (u,x)

theorem JointModel.comparisons {M : Labels → IndependentMarking} {A : Labels → Mat}
    {u : Labels} {seq : ℕ → SmoothPotentialTriple} {a θ B D Y N : ℝ}
    (h : JointModel M A u) (norm : (M u).MetricSpatial (A u) a θ B D seq)
    (raw : (M u).RawSpatial (A u) a θ Y N seq) :
    SmoothComparison M A u seq (fun v => (M v).scaledFrame) a θ Y N ∧
    SmoothComparison M A u seq (fun v => (M v).approximateTriple (A v)) a θ B D := by
  constructor
  · intro y
    obtain ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,tr,df,met⟩ := raw y
    refine ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,tr,met,?_⟩
    intro x hx
    have sm := (h i o r t x).1
    exact ⟨(df x hx).1,(df x hx).2,sm,(df x hx).1.entries_smooth.comp (u,x) (f:=fun z : Labels × C2 => (M z.1).scaledFrame i o r t z.2) sm⟩
  · intro y
    obtain ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,tr,df,met⟩ := norm y
    refine ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,tr,met,?_⟩
    intro x hx
    have sm := (h i o r t x).2
    exact ⟨(df x hx).1,(df x hx).2,sm,(df x hx).1.entries_smooth.comp (u,x) (f:=fun z : Labels × C2 => (M z.1).approximateTriple (A z.1) i o r t z.2) sm⟩

end Ricci5.Kummer.Forms.IndependentMarking
