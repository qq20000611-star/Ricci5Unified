import Ricci5.KummerSpatialDivergence
import Ricci5.KummerB4Christoffel
import Ricci5.KummerB4Pullback

/-! # Transport of the covariant derivative and its coordinate derivative through a metric change -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {G H : X → Form X} {B : X → Sharp X} {p : X}

variable {c : Change X} {g h r s : Jet X} {b d : Sharp X} {I : Type*} [Fintype I]

variable (e : c.Pulls g h) (m : g.Metric b) (n : h.Metric d) (t : c.Pulls r s)
include e m n t

theorem pull_grad (x y z : X) :
    grad (christ d h.d) s x y z = grad (christ b g.d) r (c.J x) (c.J y) (c.J z) := by
  rw [grad_apply,t.first,t.base,t.base,e.christoffel m n,e.christoffel m n,grad_apply]
  simp only [map_add,add_apply]
  ring

theorem pull_rate (u x y z : X) :
    gradD (christ d h.d) (dc d h) s u x y z =
    gradD (christ b g.d) (dc b g) r (c.J u) (c.J x) (c.J y) (c.J z) +
    grad (christ b g.d) r (c.K u x) (c.J y) (c.J z) +
    grad (christ b g.d) r (c.J x) (c.K u y) (c.J z) +
    grad (christ b g.d) r (c.J x) (c.J y) (c.K u z) := by
  rw [gradD_apply,t.second,t.first,t.first,t.base,t.base,eq_sub_of_add_eq (e.derivative m n u x y),
    eq_sub_of_add_eq (e.derivative m n u x z),e.christoffel m n,e.christoffel m n]
  simp only [gradD_apply,grad_apply,map_add,map_sub,add_apply,sub_apply]
  ring

theorem pull_hess (u x y z : X) :
    hess (christ d h.d) (dc d h) s u x y z =
    hess (christ b g.d) (dc b g) r (c.J u) (c.J x) (c.J y) (c.J z) := by
  simp only [hess_apply,pull_rate e m n t,pull_grad e m n t,e.christoffel m n,map_add,add_apply]
  ring

end Ricci5.Spatial
