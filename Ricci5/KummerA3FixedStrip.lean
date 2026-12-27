import Ricci5.KummerA3FixedPair

/-! # The compact lower-order part on a single finite cylinder -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
open Metric
variable {U E D : Type} [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure U} [IsFiniteMeasure μ]
    {S : Set D} {c e α : ℝ}
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : Problem X Y Z} {ι : Type*}
variable {a : Model p ι μ E}

/-- t and z range over a compact rectangle containing a full axial
    period. D uses the parabolic distance. The unscaled constants in
    this chart can depend on the entire truncation. -/
structure Window (s : Slab) (D : Type) where
  t : D → ℝ
  z : D → ℝ
  S : Set D
  interior : ∀ x ∈ S, t x ∈ Ioo s.lo s.hi

namespace Model
variable (a : Model p ι μ E)
def firstJet (d : Window a.s D) (w : X) (x : D × U) :=
  (a.u w (d.t x.1) (d.z x.1) x.2,a.dz w (d.t x.1) (d.z x.1) x.2)

def zeroth (i : ι) := a.adj i + a.temporal i

/-- The lower coefficient multiplies u, the other coefficient multiplies
    its first axial derivative. Both use the very same tests as the
    moving moment. -/
structure Strip (D : Type) [PseudoMetricSpace D] (α : ℝ) where
  d : Window a.s D
  C : ℝ
  pos : 0 < C
  size : ∀ w : closedBall (0:X) 1, ∀ x, ‖a.firstJet d w.val x‖ ≤ C
  lip : ∀ w : closedBall (0:X) 1, ∀ x y,
    ‖a.firstJet d w.val x-a.firstJet d w.val y‖ ≤ C*dist x y
  low : ∀ i y, BoxBound d.S α (fun x => a.zeroth i (d.t x) (d.z x) y) C
  high : ∀ i y, BoxBound d.S α (fun x => a.mixed i (d.t x) (d.z x) y) C
  norming : ∀ v B, 0 ≤ B → (∀ i, BoxBound d.S α
    (fun x => a.row i (d.t x) (d.z x) v) B) → ‖v‖ ≤ C*B

theorem entry (i : ι) (w : X) {t : ℝ} (h : t ∈ Ioo a.s.lo a.s.hi) (z : ℝ) :
    a.row i t z (p.N w) = (∫ y, ⟪a.zeroth i t z y,a.u w t z y⟫ ∂μ) +
      ∫ y, ⟪a.mixed i t z y,a.dz w t z y⟫ ∂μ := by
  rw [a.lower _ _ _ h,←integral_add (finite (a.zeroth i t z) _) (finite _ _)]
  rfl
end Model

end Fibre

end Ricci5.Kummer.MovingCap
