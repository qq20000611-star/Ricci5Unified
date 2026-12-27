import Ricci5.KummerB4Projection

/-! # The transverse term integrates to zero against the moving exact mode -/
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

namespace Slice
variable {j : J} (c : Slice κ a μ Z w P j)

theorem apply_test (x : U) :
    Z.val j x (c.diff x) =
      c.k * (c.density x • c.s.tested a (fun y => (c.h y).leaf) c.z x) := by
  rw [c.test]
  have e : inner (c.s.e x) (c.diff x) (c.z x).val =
      c.k * c.s.tested a (fun y => (c.h y).leaf) c.z x := by
    simp only [Green.inner,contract,components,Leaf.tested,apply_diff,Finset.mul_sum,mul_assoc]
  rw [e,NNReal.smul_def,NNReal.smul_def,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem orthogonal : ∫ x, Z.val j x (c.diff x) ∂μ = 0 := by
  have d := c.exact.paired c.smooth c.supported
  rw [integral_withDensity_eq_integral_smul c.measurable] at d
  simp_rw [c.apply_test]
  rw [integral_const_mul,d,mul_zero]

variable [IsFiniteMeasure μ]
include c in
theorem projected (p : Moment μ Z w) (e : Integrable (component Z.val P j) μ) :
    pairing μ Z.val P j =
    -pairing μ Z.time w.val j + 2*pairing μ Z.axial w.axial j + pairing μ Z.square w.val j := by
  have v := c.orthogonal
  obtain ⟨f,g,_⟩ := p.integrable j
  have h : (fun x => Z.val j x (c.diff x)) =
      (fun x => component Z.val w.time j x - component Z.val w.square j x - component Z.val P j x) := by
    ext x; simp only [component,diff,map_sub]
  have u : Integrable (fun x => component Z.val w.time j x - component Z.val w.square j x) μ := f.sub g
  rw [h,integral_sub u e,integral_sub f g] at v
  rw [← p.heat j]
  exact (sub_eq_zero.mp v).symm
end Slice
end Testing

end Ricci5.Kummer.Residual
