import Ricci5.KummerA3MaterialLower

/-! # Commuting the slice calculus with the inclusion into material L² -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
variable {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {μ : Measure U} [IsFiniteMeasure μ]
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : Problem X Y Z} {ι : Type*}
variable {a : Model p ι μ E} {i : ι}

namespace Model
variable (a : Model p ι μ E)

def material : Material p ι (Lp E 2 μ) where
  s := a.s
  row := a.row
  separates := a.separates
  q i := read μ a.s (a.q i)
  qt i := read μ a.s (a.qt i)
  qz i := read μ a.s (a.qz i)
  qzz i := read μ a.s (a.qzz i)
  adj i := read μ a.s (a.adj i)
  u w := read μ a.s (a.u w)
  dt w := read μ a.s (a.dt w)
  dz w := read μ a.s (a.dz w)
  dzz w := read μ a.s (a.dzz w)
  L w := read μ a.s (a.lap w)
  data f := read μ a.s (a.data f)
  tests i := (a.tests i).strong _
  fields w := (a.fields w).strong _
  initial w z := by
    have h : a.s.lo ∈ closed a.s := ⟨le_rfl,a.s.duration.le⟩
    have e : a.u w a.s.lo z = 0 := ContinuousMap.ext (a.initial w z)
    rw [read_eq _ h,e,map_zero]
  op w t h z := by
    have v : a.data (p.P w) t z = a.dt w t z - a.s.c t • a.dzz w t z - a.lap w t z :=
      ContinuousMap.ext (a.op w t h z)
    simp only [read_inside _ h,v,map_sub,map_smul]
  adjoint i w t h z := by
    simp only [read_inside _ h,pairing]
    exact a.adjoint i w t h z
  source i f t h z := (a.source i f t h z).trans
    (pair_eq (μ:=μ) _ _ (s:=a.s) (Ioo_subset_Icc_self h) z).symm
  lower i w _ h z := a.lower_order i w h z

def orthogonal (w : X) :=
  ∀ i, ∀ t ∈ Icc a.s.lo a.s.hi, ∀ z, (∫ x, ⟪a.q i t z x,a.u w t z x⟫ ∂μ) = 0

theorem constraint (w : X) : a.material.constraint w ↔ a.orthogonal w :=
  forall_congr' fun i => integral_constraint (a.q i) (a.u w) a.s

theorem projected (w : X) : a.orthogonal w ↔ p.Projected w :=
  (a.constraint w).symm.trans (a.material.projected w)

theorem multiplier {f : Y} {w : X} {v : Z} (e : p.P w = f + p.M v) (g : a.orthogonal w) :
    v = -p.G.symm (p.C f + p.N w) :=
  a.material.formula ⟨e,(a.constraint w).mpr g⟩

end Model

end Fibre

end Ricci5.Kummer.MovingCap
