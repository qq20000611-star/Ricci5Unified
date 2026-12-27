import Ricci5.KummerA3MaterialIntegral

/-! # Classical material data and formulae on one fixed integration support -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
variable {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {μ : Measure U} [IsFiniteMeasure μ]
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : Problem X Y Z} {ι : Type*}

def heat (s : Slab) (t u : Section U E) : Section U E :=
  fun τ z => t τ z - s.c τ • u τ z

def cross (s : Slab) (u : Section U E) : Section U E :=
  fun τ z => (-(2*s.c τ)) • u τ z

/-- Use a fixed compact reference space U containing the support of all
    the moving tests on this finite truncation. The bundle metric and
    variable volume density are included in the E-valued dual q. The
    term comm is the transverse cutoff commutator. -/
structure Model (p : Problem X Y Z) (ι : Type*) (μ : Measure U)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  s : Slab
  row : ι → ℝ → ℝ → Z →ₗ[ℝ] ℝ
  separates : ∀ v, (∀ i, ∀ t ∈ Ioo s.lo s.hi, ∀ z, row i t z v = 0) → v = 0
  q : ι → Section U E
  qt : ι → Section U E
  qz : ι → Section U E
  qzz : ι → Section U E
  bulk : ι → Section U E
  comm : ι → Section U E
  u : X → Section U E
  dt : X → Section U E
  dz : X → Section U E
  dzz : X → Section U E
  lap : X → Section U E
  data : Y → Section U E
  tests : ∀ i, Rates s (q i) (qt i) (qz i) (qzz i)
  fields : ∀ w, Rates s (u w) (dt w) (dz w) (dzz w)
  initial : ∀ w z x, u w s.lo z x = 0
  op : ∀ w, ∀ t ∈ Ioo s.lo s.hi, ∀ z x,
    data (p.P w) t z x = dt w t z x - s.c t • dzz w t z x - lap w t z x
  adjoint : ∀ i w, ∀ t ∈ Ioo s.lo s.hi, ∀ z,
    (∫ x, ⟪q i t z x,lap w t z x⟫ ∂μ) =
      ∫ x, ⟪bulk i t z x + comm i t z x,u w t z x⟫ ∂μ
  source : ∀ i f, ∀ t ∈ Ioo s.lo s.hi, ∀ z, row i t z (p.C f) =
    ∫ x, ⟪q i t z x,data f t z x⟫ ∂μ
  lower : ∀ i w, ∀ t ∈ Ioo s.lo s.hi, ∀ z, row i t z (p.N w) =
    ∫ x, ⟪bulk i t z x + comm i t z x + heat s (qt i) (qzz i) t z x,u w t z x⟫ +
      ⟪cross s (qz i) t z x,dz w t z x⟫ ∂μ

end Fibre

end Ricci5.Kummer.MovingCap
