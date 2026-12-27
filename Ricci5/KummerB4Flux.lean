import Ricci5.KummerB4LeafMeasure
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Product rule for the Green one-form -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ] {g : Jet V} {b : Sharp V}

namespace Green
variable {U : Type*}

namespace Leaf
variable {s : Leaf U V κ} {h z : U → Jet V}
variable (p : s.Smooth h) (q : s.Smooth z)
include p q

theorem current_derivative (x : U) (v w : V) :
    HasDerivAt (fun t => s.current h z (s.path x v t) (s.move x v t w))
      (inner (s.e x) (s.DD h x v w) (z x).val +
        inner (s.e x) (s.D h x w) (s.D z x v)) 0 := by
  have r (t : ℝ) := invariant (s.e (s.path x v t)) (s.moved x v t)
    (s.D h (s.path x v t) (s.move x v t w)) (z (s.path x v t)).val
      (s.ortho _) (s.orthogonal x v t)
  simp_rw [current,r]
  simp only [inner,contract,components,moved,←Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [s.origin,s.initial] using!
    (p.second x v w ((s.e x).e i) ((s.e x).e j)).mul
      (q.first x v ((s.e x).e i) ((s.e x).e j))

theorem rate_flux (x : U) (v : V) :
    s.rate (s.flux h z) x v = inner (s.e x) (s.DD h x v v) (z x).val -
      inner (s.e x) (s.DD z x v v) (h x).val := by
  rw [rate]
  have e := ((current_derivative p q x v v).sub (current_derivative q p x v v)).deriv
  rw [symmetric _ (s.D z x v),add_sub_add_right_eq_sub] at e
  exact e
end Leaf
end Green

end Ricci5.Kummer.Residual
