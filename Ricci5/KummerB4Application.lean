import Ricci5.KummerB4ActualSlice
import Ricci5.KummerB4Normalized
import Ricci5.KummerB4ObserveWeak
import Ricci5.KummerB4ParameterBox
import Ricci5.KummerB4TensorSource
import Ricci5.KummerB4Splitting
import Ricci5.KummerB4Taper
import Ricci5.KummerB4TesterBuild
import Ricci5.KummerB4Threshold
import Ricci5.KummerB4Time
import Ricci5.KummerB4TrueMode

/-! # B4. Five-dimensional residual, regular forcing, and exact slice test -/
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

def hh (R : J × U → Form (Space X)) (j : J) (u : U) : Form X := restrictForm (R (j,u))

/-- The three estimates in B4 on the same family of data. The resolved
    field P is P_I w. In the slice identity Hcut is the HH block of
    P_I (χ w), including the derivatives of the cutoff. A is the uncut
    axial expression. Both are read from the scaled jets in Testing.Patch.
    All grid estimates include their two-point differences. -/
theorem b4 (data : d.Inputs h v k) (flat : (Jet.const f).Metric b)
    (p : 0 < c) (elliptic : Elliptic c f) (small : ∀ i, d.δ i ≤ data.threshold c)
    (source : ∀ j x y, S j x y =
      regularHeat a.axial b (v j) (dt j) x y +
        regularQ a.axial f b (v j) (k j) (RegularGrid.inv f v j) x y)
    (cover : Mesh.Input g l a T R S P D α β)
    (geometry : y.Geometry μ C) (moment : Observed κ a μ Z w (hh R) A Hcut)
    (tests : (y.samples α).Atlas (fun q => Patch q a Z w (hh R) A Hcut)) :
    d.TensorSum (S - RegularGrid.heatTensor a.axial b v dt) ∧
    Mesh.Conclusion g l T R S P D α β ∧
    H (y.large α) (y.weight α) (fun i =>
      pairing μ Z.val (hh R) (y.point i) - pairing μ Z.val A (y.point i)) :=
  ⟨data.quadratic flat p elliptic small a.axial source,
    Mesh.residual_splitting cover, true_mode cover.exponent.1.le geometry moment tests⟩

end Ricci5.Kummer.Residual
