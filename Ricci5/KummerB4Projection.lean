import Ricci5.KummerB4GreenIntegral
import Ricci5.KummerB4Moment
import Ricci5.KummerB4Interior
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Exact projection data in the fixed material marking -/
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

structure Slice (κ : Type*) [Fintype κ] (a : Frame X ι) (μ : Measure U)
    (Z : Field J U (Dual (Form X))) (w : Field J U (Form X)) (P : J → U → Form X) (j : J) where
  s : Leaf U X κ
  density : U → ℝ≥0
  measurable : Measurable density
  z : U → Jet X
  h : U → Jet (Space X)
  dt : U → Form (Space X)
  k : ℝ
  pos : 0 < k
  C1 : (U → X → ℝ) → Prop
  exact : Leaf.Null a s (μ.withDensity fun x => density x) z C1
  supported : C1 (s.flux (fun x => (h x).leaf) z)
  smooth : s.Smooth (fun x => (h x).leaf)
  test : ∀ x A, Z.val j x A = density x • inner (s.e x) A (z x).val
  value : ∀ x, w.val j x = (h x).leaf.val
  time : ∀ x v u, w.time j x v u = dt x (up v) (up u)
  axial : ∀ x v u, w.axial j x v u = (h x).d axis (up v) (up u)
  square : ∀ x v u, w.square j x v u = (h x).dd axis axis (up v) (up u)
  physical : ∀ x v u,
    P j x v u = interior a (s.g x) (s.b x) k (h x) (dt x) (up v) (up u)

namespace Slice
variable {j : J} (c : Slice κ a μ Z w P j)

def diff (_ : Slice κ a μ Z w P j) (x : U) := (w.time j x - w.square j x) - P j x

theorem apply_diff (x : U) (v u : X) :
    c.diff x v u = c.k * lich a (c.s.g x) (c.s.b x) (c.h x).leaf v u := by
  rw [diff,sub_apply,sub_apply,sub_apply,sub_apply,c.physical,c.time,c.square,
    interior_HH _ _ _ _ _ c.pos (c.exact.vacuum x)]
  ring
end Slice
end Testing

end Ricci5.Kummer.Residual
