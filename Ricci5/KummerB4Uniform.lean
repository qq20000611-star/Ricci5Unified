import Ricci5.KummerB4Application
import Ricci5.KummerB4FlatTolerance
import Ricci5.KummerB4BoxTolerance

/-! # B4 with an explicit uniform threshold and the canonical residual fields -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {I J M K U N W Y : Type*} [MeasurableSpace U]
open MeasureTheory
open Testing
variable {g : Mesh I (J × U)} {l : Mesh M K} {a : Frame X ι}
    {z : J × U → Zone} {T : Transfer z K (Form (Space X)) (Form (Space X))}
    {R P : J × U → Form (Space X)} {S : K → Form (Space X)}
    {D α β : ℝ} {d : RegularGrid K (Space X) N W}
    {h v : K → Jet (Space X)} {k : K → ℝ} {dt : K → Form (Space X)}
    {f : Form (Space X)} {b : Sharp (Space X)} {c : ℝ}
    {y : Rows Y U J} {μ : Measure U} [IsFiniteMeasure μ] {C : ℝ}
    {Z : Testing.Field J U (Dual (Form X))} {w : Testing.Field J U (Form X)}
    {A Hcut : J → U → Form X}



/-- In this version the smallness requirement on ε depends only on the
    flat ellipticity and the common amplitude constant. The resolved
    boxes use the same tolerance in Box.Data.uniform. -/
theorem b4_uniform {B : ℝ} (data : d.Inputs h v k) (flat : (Jet.const f).Metric b)
    (p : 0 < c) (elliptic : Elliptic c f) (size : d.Amplitudes h v B)
    (small : ∀ i, d.δ i ≤ tolerance c B)
    (source : ∀ j x y, S j x y =
      regularHeat a.axial b (v j) (dt j) x y +
        regularQ a.axial f b (v j) (k j) (RegularGrid.inv f v j) x y)
    (cover : Mesh.Input g l a T R S P D α β)
    (geometry : y.Geometry μ C) (moment : Observed κ a μ Z w (hh R) A Hcut)
    (tests : (y.samples α).Atlas (fun q => Patch q a Z w (hh R) A Hcut)) :
    d.TensorSum (S - RegularGrid.heatTensor a.axial b v dt) ∧
    Mesh.Canonical g l T R S P D α β ∧
    H (y.large α) (y.weight α) (fun i =>
      pairing μ Z.val (hh R) (y.point i) - pairing μ Z.val A (y.point i)) :=
  ⟨data.uniform flat p elliptic size small a.axial source,
    cover.canonical, true_mode cover.exponent.1.le geometry moment tests⟩

end Ricci5.Kummer.Residual
