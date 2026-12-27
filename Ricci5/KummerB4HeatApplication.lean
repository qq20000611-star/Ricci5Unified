import Ricci5.KummerB4Uniform
import Ricci5.KummerB4HeatTrace
import Ricci5.KummerB4HeatCoupling

/-! # A single family of B4 data and the A2 heat problem for its exterior forcing -/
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

/-- In fixed periodic coordinates take S to be the full Ricci–DeTurck
    expression. Its difference from the heat tensor is Q_R(v).
    Mesh estimates only concern active regular shell images.
    No fixed point assertion about v is used or made. -/
theorem b4_to_a2 (data : (d.grid φ).Inputs h v k) (flat : (Jet.const f).Metric b)
    (chart : Euclidean φ f) (symmetric : ∀ j, (v j).Sym) (jets : d.Differentiated φ v dt)
    (p : 0 < c) (elliptic : Elliptic c f) (size : (d.grid φ).Amplitudes h v B)
    (small : ∀ ξ, d.ε ξ ≤ tolerance c B)
    (source : RegularGrid.Operator a.axial f b v dt k S)
    (cover : Mesh.Input g l a T R S P D d.α d.β)
    (geometry : y.Geometry μ C) (moment : Observed κ a μ Z w (hh R) A Hcut)
    (tests : (y.samples d.α).Atlas (fun q => Patch q a Z w (hh R) A Hcut))
    (period : d.L.Stable) (samples : d.Coverage l T.active K) :
    let Q := S - RegularGrid.heatTensor a.axial b v dt
    let ER := T.exteriorError R S P
    (d.grid φ).TensorSum Q ∧ Mesh.Canonical g l T R S P D d.α d.β ∧
    H (y.large d.α) (y.weight d.α) (fun i =>
      pairing μ Z.val (hh R) (y.point i) - pairing μ Z.val A (y.point i)) ∧
    d.Source (d.budget D) (Q + ER) ∧ d.Solutions (d.budget D) (Q + ER) ∧
    ∀ ξ l, AxisHeat.Jets (Icc 0 d.T) (d.tower φ v dt ξ l) 2 ∧
      d.component l (Q + ER) ξ = d.component l S ξ -
        AxisHeat.P (d.tower φ v dt ξ l) + d.component l ER ξ := by
  have sm : ∀ i, (d.grid φ).δ i ≤ tolerance c B := fun i => small i.1
  have e := source.split data flat p elliptic size sm symmetric
  obtain ⟨q,split,pair⟩ :=
    b4_uniform data flat p elliptic size sm e cover geometry moment tests
  obtain ⟨norm,solve⟩ :=
    Slabs.apply_errors cover.regular.1 split samples q period
  exact ⟨q,split,pair,norm,solve,fun ξ l =>
    ⟨jets.jets ξ l,Slabs.formula chart flat a.axial ξ l _⟩⟩

end Ricci5.Kummer.Residual
