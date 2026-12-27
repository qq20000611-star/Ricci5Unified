import Ricci5.KummerA3MaterialModel

/-! # The zeroth and first order parts in the differentiated slice moment -/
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
variable {a : Model p ι μ E} {i : ι}

namespace Model
variable (a : Model p ι μ E)

def adj (i : ι) : Section U E := a.bulk i + a.comm i
def temporal (i : ι) : Section U E := heat a.s (a.qt i) (a.qzz i)
def mixed (i : ι) : Section U E := cross a.s (a.qz i)

theorem lower_order (i : ι) (w : X) {t : ℝ} (h : t ∈ Ioo a.s.lo a.s.hi) (z : ℝ) :
    a.row i t z (p.N w) =
      ⟪read μ a.s (a.adj i) t z,read μ a.s (a.u w) t z⟫ +
      ⟪read μ a.s (a.qt i) t z - a.s.c t • read μ a.s (a.qzz i) t z,
        read μ a.s (a.u w) t z⟫ -
      2*a.s.c t*⟪read μ a.s (a.qz i) t z,read μ a.s (a.dz w) t z⟫ := by
  let Z := a.adj i t z + a.temporal i t z
  have v : a.row i t z (p.N w) = (∫ x, ⟪Z x,a.u w t z x⟫ ∂μ) +
      ∫ x, ⟪a.mixed i t z x,a.dz w t z x⟫ ∂μ := by
    rw [a.lower i w t h z,← integral_add (finite Z _) (finite _ _)]
    rfl
  simp only [v,read_inside _ h,←pairing]
  unfold Z mixed temporal cross heat
  rw [map_add,inner_add_left,map_sub,map_smul,map_smul,real_inner_smul_left]
  ring

end Model

end Fibre

end Ricci5.Kummer.MovingCap
