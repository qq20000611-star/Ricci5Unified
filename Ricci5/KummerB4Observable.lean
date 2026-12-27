import Ricci5.KummerB4TransverseTest

/-! # The pointwise density to estimate after differentiating the exact moment -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι κ J U : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace U]
open MeasureTheory Green
open scoped NNReal
variable {a : Frame X ι} {μ : Measure U}
    {Z : Field J U (Dual (Form X))} {w : Field J U (Form X)} {P : J → U → Form X}

variable {R A : J → U → Form X}

def error (R A P : J → U → Form X) (j : J) (x : U) := R j x - A j x - P j x

def density (Z : Field J U (Dual (Form X))) (w : Field J U (Form X))
    (R A P : J → U → Form X) (j : J) (x : U) :=
  component Z.val (error R A P) j x - component Z.time w.val j x +
    2 * component Z.axial w.axial j x + component Z.square w.val j x

structure Observed (κ : Type*) [Fintype κ] (a : Frame X ι) (μ : Measure U)
    (Z : Field J U (Dual (Form X))) (w : Field J U (Form X)) (R A P : J → U → Form X) : Prop where
  moment : Moment μ Z w
  slice : ∀ j, Nonempty (Slice κ a μ Z w P j)
  raw : ∀ j, Integrable (component Z.val R j) μ
  axial : ∀ j, Integrable (component Z.val A j) μ
  heat : ∀ j, Integrable (component Z.val P j) μ

namespace Observed
variable (c : Observed κ a μ Z w R A P)
include c

theorem bound_error (j : J) : Integrable (component Z.val (error R A P) j) μ := by
  change Integrable (fun x => Z.val j x (R j x - A j x - P j x)) μ
  simp only [map_sub]
  exact ((c.raw j).sub (c.axial j)).sub (c.heat j)

theorem error_integral (j : J) :
    pairing μ Z.val (error R A P) j = pairing μ Z.val R j - pairing μ Z.val A j -
      pairing μ Z.val P j := by
  have d : Integrable (fun x => component Z.val R j x - component Z.val A j x) μ :=
    (c.raw j).sub (c.axial j)
  rw [pairing,pairing,pairing,pairing,←integral_sub (c.raw j) (c.axial j),←integral_sub d (c.heat j)]
  simp only [component,error,map_sub]

variable [IsFiniteMeasure μ]
theorem integrable (j : J) : Integrable (density Z w R A P j) μ := by
  obtain ⟨_,_,f,g,h⟩ := c.moment.integrable j
  exact (((c.bound_error j).sub f).add (g.const_mul 2)).add h

theorem formula (j : J) :
    ∫ x, density Z w R A P j x ∂μ = pairing μ Z.val R j - pairing μ Z.val A j := by
  obtain ⟨_,_,f,g,h⟩ := c.moment.integrable j
  have u : Integrable (fun x => component Z.val (error R A P) j x - component Z.time w.val j x) μ :=
    (c.bound_error j).sub f
  have v : Integrable (fun x => component Z.val (error R A P) j x - component Z.time w.val j x +
    2 * component Z.axial w.axial j x) μ := u.add (g.const_mul 2)
  unfold density
  rw [integral_add v h,integral_add u (g.const_mul 2),integral_sub (c.bound_error j) f,
    integral_const_mul]
  change pairing μ Z.val (error R A P) j - pairing μ Z.time w.val j +
    2*pairing μ Z.axial w.axial j + pairing μ Z.square w.val j = _
  rw [c.error_integral j,(c.slice j).some.projected c.moment (c.heat j)]
  ring
end Observed
end Testing

end Ricci5.Kummer.Residual
