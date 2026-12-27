import Ricci5.KummerB3Cohomology
import Ricci5.KummerB3DensityCup
import Ricci5.KummerB3Marking

/-! # Topological marking at one metric suffices

The reference representatives are specified only by their classes and
self-duality. The choices at all other metrics will be constructed.
-/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X] {m : Marking μ H ι κ}


structure Cohomology (m : Marking μ H ι κ) where
  L : End H
  star : StarOn m.F L
  exact : ∀ u ∈ m.F.exacts m.D, L u ∈ (m.F.exacts m.D)ᗮ
  basis : Classes (m.F.exacts m.D) L m.e m.k
  plus : ∀ i, m.A i - row m.e m.k m.p i ∈ m.F.exacts m.D
  minus : ∀ j, m.B j - row m.k m.e m.pᵀ j ∈ m.F.exacts m.D

namespace Cohomology
variable (q : Cohomology m)

theorem cup : Cup (m.F.exacts m.D) q.L :=
  ⟨q.star.symmetric,q.star.square,q.exact⟩

theorem signature : Signature (m.F.exacts m.D) q.L m.e m.k := q.basis.signature q.cup

theorem reference : Split (m.F.exacts m.D) q.L 1 m.e m.k m.p m.A m.B := by
  constructor
  · have f i := q.star.positive (a:=(m.plus i).a) (m.positive i)
    refine ⟨fun i => ⟨q.plus i,?_⟩,fun i => (f i).symm⟩
    have t := q.cup.closed (q.signature.positive.closed m.p i) (q.plus i)
    rw [f] at t
    exact t
  · have f j := q.star.negative (a:=(m.minus j).b) (m.negative j)
    refine ⟨fun j => ⟨q.minus j,?_⟩,fun j => (f j).symm⟩
    have t := q.cup.neg.closed (q.signature.negative.closed m.pᵀ j) (q.minus j)
    rw [f] at t
    exact t

include q in
theorem frame : Frame (m.F.exacts m.D) m.e m.k 1 m.p m.A m.B :=
  q.reference.frame q.signature (.one _)

def read (G : End H) := periods (m.F.exacts m.D) q.L m.e m.k G

variable [CompleteSpace H]

theorem center : q.read 1 = ⟨m.p,m.A,m.B⟩ := by
  let : CompleteSpace (m.F.exacts m.D) := (m.F.exacts_closed m.D).completeSpace_coe
  exact q.signature.unique (.one _) elliptic_one q.frame

/-- The whole graph germ, including the exact corrections, obtained
from only a curve of metrics. -/
def path (p : MetricPath m.F) : PeriodPath m where
  toMetricPath := p
  u t := (q.read (p.G t)).coord
  P i t := (q.read (p.G t)).self i
  N j t := (q.read (p.G t)).anti j
  period := by
    let : CompleteSpace (m.F.exacts m.D) := (m.F.exacts_closed m.D).completeSpace_coe
    exact q.signature.germ (p.compatible q.star) p.dG.self_of_nhds.continuousAt p.center
  graph := by rw [p.center,q.center]
  plus := by rw [p.center,q.center]
  minus := by rw [p.center,q.center]

theorem unique (p : PeriodPath m) :
    ∀ᶠ s in 𝓝 0, q.read (p.G s) = ⟨p.u s,fun i => p.P i s,fun j => p.N j s⟩ := by
  let : CompleteSpace (m.F.exacts m.D) := (m.F.exacts_closed m.D).completeSpace_coe
  filter_upwards [p.compatible q.star,near_id p.dG.self_of_nhds.continuousAt p.center,p.period]
    with t d h v
  exact q.signature.unique d h v

end Cohomology

end Ricci5.Kummer.Projection.Tensor

