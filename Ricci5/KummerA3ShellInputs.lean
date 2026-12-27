import Ricci5.KummerA3MaterialPartition

/-! # Pointwise data on the material shells before integration -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
open Ricci5.PeriodMoments
variable {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {μ : Measure U} [IsFiniteMeasure μ]
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : Problem X Y Z} {ι : Type*}
variable {a : Model p ι μ E} {i : ι}
variable {b : Box} {α K σ geo : ℝ} {r : Reference μ b K}

/-- Spatial support and scaled Hölder bounds before integration.
    No equality between a global moment and a sum of integrals is an
    input. The mixed coefficient includes the factor −2c. -/
structure Bounds (a : Model p ι μ E) (b : Box) (i : ι) (α σ K geo : ℝ) where
  ref : Reference μ b K
  times : ∀ x ∈ b.domain, b.t x ∈ Ioo a.s.lo a.s.hi
  defect : Defect b σ geo
  support : ∀ x ∈ b.domain, ∀ y ∉ ref.band, a.comm i (b.t x) (b.z x) y = 0
  test : ∀ j, ref.DualBound (a.q i) α (1/(b.radius j)^4) (ref.shell j)
  flow : ∀ j, ref.DualBound (a.temporal i) α (1/((b.radius j)^4*b.L^2)) (ref.shell j)
  mixed : ∀ j, ref.DualBound (a.mixed i) α (1/((b.radius j)^4*b.L)) (ref.shell j)
  normal : ∀ j, ref.DualBound (a.bulk i) α (defect.d j) (ref.shell j)
  cutoff : ref.DualBound (a.comm i) α (1/b.R^6) ref.band
  data : ∀ f j, ref.FieldBound (a.data f) α (b.A*b.decay σ j*‖f‖/(b.radius j)^2) (ref.shell j)
  value : ∀ w j, ref.FieldBound (a.u w) α (b.A*b.decay σ j*‖w‖) (ref.shell j)
  axial : ∀ w j, ref.FieldBound (a.dz w) α (b.A*b.decay σ j*‖w‖/b.radius j) (ref.shell j)
  edge : ∀ w, ref.FieldBound (a.u w) α (b.A*(b.a/b.R)^σ*‖w‖) ref.band

def Bounds.density (g : Bounds a b i α σ K geo) :
    Density a.material b i U E α σ K geo where
  times := g.times
  defect := g.defect
  data y j := g.ref.summand (a.q i) (a.data y) (g.ref.shell j)
  motion w j := g.ref.summand (a.temporal i) (a.u w) (g.ref.shell j)
  mixed w j := g.ref.summand (a.mixed i) (a.dz w) (g.ref.shell j)
  bulk w j := g.ref.summand (a.bulk i) (a.u w) (g.ref.shell j)
  cutoff w := g.ref.summand (a.comm i) (a.u w) g.ref.band
  q y j := g.ref.pairing (g.ref.volume j) (g.test j) (g.data y j)
  qt w j := g.ref.pairing (g.ref.volume j) (g.flow j) (g.value w j)
  qz w j := g.ref.pairing (g.ref.volume j) (g.mixed j) (g.axial w j)
  adj w j := g.ref.pairing (g.ref.volume j) (g.normal j) (g.value w j)
  boundary w := g.ref.pairing g.ref.annulus g.cutoff (g.edge w)
  source y _ h := a.source_sum g.ref i (g.times _ h) y
  evolution w _ h := a.time_sum g.ref i w (g.times _ h)
  cross w _ h := a.cross_sum g.ref i w (g.times _ h)
  normal w _ h := a.transverse_sum g.ref i w (g.times _ h) (g.support _ h)

end Fibre

end Ricci5.Kummer.MovingCap
