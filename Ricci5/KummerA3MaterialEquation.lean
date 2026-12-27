import Ricci5.KummerA3TruncationData

/-! # Zero traces, the differential equation, and the actual integrals on all slices -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {D V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {b : Boundary D V Y}
variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
open scoped RealInnerProductSpace
open Fibre
variable {U E : Type} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure U} [IsFiniteMeasure μ] {ι : Type*}
variable [Fintype ι] {d : Ordinary b X Z} {m : Model d.problem ι μ E}

namespace Fibre
/-- All test integrals are with respect to a single fixed material measure
    and include the two time endpoints. -/
def Solves (r : Realization d m.material) (f : Y) (w : X) (v : Z) :=
  (∀ x ∈ b.initial, r.field w x (r.time x) (r.axis x) = 0) ∧
  (∀ x, b.gap x = 0 → r.field w x (r.time x) (r.axis x) = 0) ∧
  (∀ x ∈ r.interior,
    deriv (fun t => r.field w x t (r.axis x)) (r.time x) -
    m.s.c (r.time x) • iteratedDeriv 2 (r.field w x (r.time x)) (r.axis x) -
    r.transverse w x = b.atPoint x f + ∑ i, m.row i (r.time x) (r.axis x) v • r.mode i x) ∧
  ∀ i, ∀ t ∈ Icc m.s.lo m.s.hi, ∀ z, (∫ x, ⟪m.q i t z x,m.u w t z x⟫ ∂μ) = 0

theorem solves_iff (r : Realization d m.material) (f : Y) (w : X) (v : Z) :
    Solves r f w v ↔ d.P w = f + d.M v ∧ m.orthogonal w := by
  have e : Solves r f w v ↔ r.Solves f w v :=
    and_congr_right' (and_congr_right' (and_congr_right' (m.constraint w).symm))
  exact e.trans ((r.solves_iff f w v).trans (and_congr_right' (m.constraint w)))

theorem solution (r : Realization d m.material) {f : Y} (hf : b.Away f) (w : X) (v : Z) :
    Solves r f w v ↔ m.material.solves ⟨f,hf.mem⟩ w v :=
  (solves_iff r f w v).trans (and_congr (d.equation hf w v).symm (m.constraint w).symm)
end Fibre

end Ricci5.Kummer.MovingCap
