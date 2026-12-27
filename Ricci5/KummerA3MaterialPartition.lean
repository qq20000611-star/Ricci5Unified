import Ricci5.KummerA3ShellIntegrals

/-! # All four identities for the actual unscaled tests and their restricted pairings -/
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

namespace Model
variable (a : Model p ι μ E) (r : Reference μ b K)
    (i : ι) (w : X) {x : AxialPoint} (h : b.t x ∈ Ioo a.s.lo a.s.hi)
include h

theorem source_sum (f : Y) :
    ⟪a.material.q i (b.t x) (b.z x),a.material.data f (b.t x) (b.z x)⟫ =
    ∑' j, r.summand (a.q i) (a.data f) (r.shell j) x := by
  exact (pair_eq (μ:=μ) _ _ (s:=a.s) (Ioo_subset_Icc_self h) _).trans (r.sum _ _ _)

theorem time_sum :
    ⟪a.material.qt i (b.t x) (b.z x) - a.material.s.c (b.t x) •
      a.material.qzz i (b.t x) (b.z x),a.material.u w (b.t x) (b.z x)⟫ =
    ∑' j, r.summand (a.temporal i) (a.u w) (r.shell j) x := by
  simp only [←r.sum,material,read_inside _ h,←map_smul,←map_sub,pairing]
  rfl

theorem cross_sum :
    -(2*a.material.s.c (b.t x)) *
      ⟪a.material.qz i (b.t x) (b.z x),a.material.dz w (b.t x) (b.z x)⟫ =
    ∑' j, r.summand (a.mixed i) (a.dz w) (r.shell j) x := by
  simp only [←r.sum,material,read_inside _ h]
  rw [←real_inner_smul_left,←map_smul,pairing]
  rfl

theorem transverse_sum (k : ∀ y ∉ r.band, a.comm i (b.t x) (b.z x) y = 0) :
    ⟪a.material.adj i (b.t x) (b.z x),a.material.u w (b.t x) (b.z x)⟫ =
    (∑' j, r.summand (a.bulk i) (a.u w) (r.shell j) x) +
      r.summand (a.comm i) (a.u w) r.band x := by
  rw [←r.sum,←r.annular _ _ x k]
  simp only [material,read_inside _ h,adj,Pi.add_apply,map_add,inner_add_left,pairing]

end Model

end Fibre

end Ricci5.Kummer.MovingCap
