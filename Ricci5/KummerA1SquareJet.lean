import Ricci5.KummerA1Extension
import Ricci5.KummerA1Leibniz

/-! # The spatial two-jet of a squared normal extension -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D' : Set Y}


theorem Sampling.square_dx (s : Sampling (cyl S T R) D' u) (f : Smooth D' F)
    (i : Ix) (j : z ∈ cyl S T R) : X i (squareExt u F) (axis z) = 0 := by
  have g : Smooth (cyl S T R) u := fun _ _ => s.smooth.contDiffAt
  have h : Smooth (cyl S T R) (linearExt u F) := g.mul (s.smoothAvg moll_weight f)
  rw [squareExt,X,g.pmul h _ (axis_in j)]
  simp [s.onAxis,s.toScale.linear_zero]

theorem Sampling.square_dxx (s : Sampling (cyl S T R) D' u) (f : Smooth D' F)
    (i j : Ix) (x : z ∈ cyl S T R) :
    X i (X j (squareExt u F)) (axis z) = 2 * X i u 0 * X j u 0 * F (axis z) := by
  have g : Smooth (cyl S T R) u := fun _ _ => s.smooth.contDiffAt
  have h : Smooth (cyl S T R) (linearExt u F) := g.mul (s.smoothAvg moll_weight f)
  rw [squareExt,X,X,g.mul2 h _ _ (axis_in x)]
  simp only [s.onAxis,s.toScale.linear_zero,zero_mul,mul_zero,zero_add,add_zero]
  change X j u (axis z) * X i (linearExt u F) (axis z) +
    X i u (axis z) * X j (linearExt u F) (axis z) = _
  rw [s.linear_dx f i x,s.linear_dx f j x,s.space _ (axis z),s.space _ (axis z)]
  ring

def crossExt (i j : Ix) (F : Scalar) : Scalar :=
  fun z => (1/2) * ((squareExt (sp i + sp j) F - squareExt (sp i) F - squareExt (sp j) F) z)

theorem cross_zero {i j : Ix} (m : i ≠ 0) (n : j ≠ 0) (F : Scalar) (z : Y) :
    crossExt i j F (axis z) = 0 := by
  simp [crossExt,(pair_scale m n).square_zero,(normal_scale m).square_zero,
    (normal_scale n).square_zero]

end Ricci5.Kummer.AxisChart
