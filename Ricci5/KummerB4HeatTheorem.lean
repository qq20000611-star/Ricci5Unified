import Ricci5.KummerB4HeatApplication
import Ricci5.KummerB4HeatComponents

/-! # From equivariant geometric data to the exterior heat solutions for all components -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open MeasureTheory Testing FlatCylinder
variable {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {I J M U Y : Type*} [MeasurableSpace U]
  {d : Slabs Ξ} {φ : Space X ≃ₗ[ℝ] AxisHeat.E} {a : Frame X ι}
  {g : Mesh I (J × U)} {l : Mesh M d.Domain} {z : J × U → Zone}
  {T : Transfer z d.Domain (Form (Space X)) (Form (Space X))}
  {R P : J × U → Form (Space X)} {S : d.Domain → Form (Space X)}
  {D B K : ℝ} {h v : d.Domain → Jet (Space X)} {k : d.Domain → ℝ}
  {dt : d.Domain → Form (Space X)} {f : Form (Space X)} {b : Sharp (Space X)} {c : ℝ}
  {y : Rows Y U J} {μ : Measure U} [IsFiniteMeasure μ] {C : ℝ}
  {Z : Testing.Field J U (Dual (Form X))} {w : Testing.Field J U (Form X)}
  {A Hcut : J → U → Form X}

/-- On a positive-length slab the reflection identities for the derivatives
    of the perturbation follow from that of the perturbation. Together with
    the two shell lifts this fixes the character of every heat problem. -/
theorem b4_components (data : (d.grid φ).Inputs h v k) (flat : (Jet.const f).Metric b)
    (chart : Euclidean φ f) (symmetric : ∀ j, (v j).Sym) (jets : d.Differentiated φ v dt)
    (p : 0 < c) (elliptic : Elliptic c f) (size : (d.grid φ).Amplitudes h v B)
    (small : ∀ ξ, d.ε ξ ≤ tolerance c B)
    (source : RegularGrid.Operator a.axial f b v dt k S)
    (cover : Mesh.Input g l a T R S P D d.α d.β)
    (geometry : y.Geometry μ C) (moment : Observed κ a μ Z w (hh R) A Hcut)
    (tests : (y.samples d.α).Atlas (fun q => Patch q a Z w (hh R) A Hcut))
    (period : d.L.Stable) (samples : d.Coverage l T.active K)
    (positive : 0 < d.T) (even : d.Invariant φ fun j => (v j).val)
    (unit : ∀ i, ‖φ.symm (AxisHeat.e i)‖ ≤ 1)
    (r : d.Deck T) (rx : r.Tensor φ R) (px : r.Tensor φ P) :
    let Q := S - RegularGrid.heatTensor a.axial b v dt
    let ER := T.exteriorError R S P
    d.Invariant φ (Q+ER) ∧ d.ComponentSolutions φ (d.budget D) (Q+ER) := by
  obtain ⟨_,_,_,_,sol,_⟩ := b4_to_a2 data flat chart symmetric jets p elliptic size
    small source cover geometry moment tests period samples
  obtain ⟨s,q⟩ := Slabs.regular_invariant data flat chart symmetric jets p elliptic size
    small source even positive
  have e := Slabs.Deck.error rx px s cover.marks.matching
  exact ⟨q.add e,sol.components (q.add e) unit⟩

end Ricci5.Kummer.Residual
