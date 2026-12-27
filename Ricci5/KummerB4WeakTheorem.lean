import Ricci5.KummerB4HeatKummer
import Ricci5.KummerB4WeakEvaluation

/-! # The distributional residual and the sixteen-axis heat equation -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open MeasureTheory Testing FlatCylinder AxisHeat.ProductLattice
variable {Ξ : Type*} {L : Submodule ℤ Four} [DiscreteTopology L] [IsZLattice ℝ L]
  {circ : ℝ} {p : 0 < circ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {I J M U Y : Type*} [MeasurableSpace U]
  {d : Slabs Ξ} {a : Frame Four ι}
  {g : Mesh I (J × U)} {l : Mesh M d.Domain} {z : J × U → Zone}
  {T : Transfer z d.Domain (Form (Space Four)) (Form (Space Four))}
  {P : J × U → Form (Space Four)} {S : d.Domain → Form (Space Four)}
  {D B K : ℝ} {h v : d.Domain → Jet (Space Four)} {k : d.Domain → ℝ}
  {dt : d.Domain → Form (Space Four)}
  {y : Rows Y U J} {μ : Measure U} [IsFiniteMeasure μ] {C : ℝ}
  {Z : Testing.Field J U (Dual (Form Four))} {w : Testing.Field J U (Form Four)}
  {A Hcut : J → U → Form Four}
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {sites : J × U → Weak.Site Four N}
/-- The estimated residual is uniquely determined by compact tests in
    the original coordinates. Use Mesh.distributional_evaluation for the
    corresponding evaluations in the inner and outer charts of the cover. -/
theorem b4_distributional (ν : Measure (Weak.Chart (Space Four))) [ν.IsAddHaarMeasure]
    (mark : d.L = simultaneous L p) (data : (d.grid five).Inputs h v k)
    (symmetric : ∀ j, (v j).Sym) (jets : d.Differentiated five v dt)
    (size : (d.grid five).Amplitudes h v B)
    (small : ∀ ξ, d.ε ξ ≤ tolerance 1 B)
    (source : RegularGrid.Operator a.axial metric sharp v dt k S)
    (cover : Mesh.Input g l a T (Weak.evaluate a sites) S P D d.α d.β)
    (geometry : y.Geometry μ C) (moment : Observed κ a μ Z w (hh (Weak.evaluate a sites)) A Hcut)
    (tests : (y.samples d.α).Atlas (fun q => Patch q a Z w (hh (Weak.evaluate a sites)) A Hcut))
    (samples : d.Coverage l T.active K)
    (positive : 0 < d.T) (even : d.Invariant five fun j => (v j).val)
    (r : d.Deck T) (rx : r.Tensor five (Weak.evaluate a sites)) (px : r.Tensor five P) :
    ∃! R, Weak.Represents a ν sites R ∧
      let Q := S - RegularGrid.heatTensor a.axial sharp v dt
      let ER := T.exteriorError R S P
      (d.grid five).TensorSum Q ∧ Mesh.Canonical g l T R S P D d.α d.β ∧
      H (y.large d.α) (y.weight d.α) (fun i =>
        pairing μ Z.val (hh R) (y.point i) - pairing μ Z.val A (y.point i)) ∧
      d.Source (d.budget D) (Q+ER) ∧ d.Invariant five (Q+ER) ∧
      d.MarkedSolutions L p (d.budget D) (Q+ER) := by
  refine ⟨Weak.evaluate a sites,⟨Weak.represents,?_⟩,fun _ r => r.1.eq⟩
  exact b4_kummer mark data symmetric jets size small source cover geometry moment
    tests samples positive even r rx px

end Ricci5.Kummer.Residual
