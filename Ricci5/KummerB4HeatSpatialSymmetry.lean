import Ricci5.KummerB4HeatEquivariance

/-! # Differentiate the imposed symmetry of the field itself -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}
namespace Slabs
variable {a : Slabs Ξ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V ≃ₗ[ℝ] E}
variable {v : a.Domain → Jet V} {u : a.Domain → Form V}
variable [FiniteDimensional ℝ V] {ξ : Ξ} {F G : a.Domain → Form V}
variable {p : a.Differentiated φ v u}

theorem differentiate_reflection {F G : a.Domain → ℝ}
    (eq : ∀ ξ z, F (a.point ξ (mirror z)) = G (a.point ξ z))
    {P Q : a.Domain → V → ℝ}
    (f : ∀ j w, HasDerivAt (fun t => F (a.ray φ j w t)) (P j w) 0)
    (g : ∀ j w, HasDerivAt (fun t => G (a.ray φ j w t)) (Q j w) 0)
    (ξ : Ξ) (z : Y) (w : V) :
    P (a.point ξ (mirror z)) (flip φ w) = Q (a.point ξ z) w := by
  refine (f _ _).unique ((g _ _).congr_of_eventuallyEq (Eventually.of_forall ?_))
  intro t
  dsimp only
  rw [ray_mirror,ray_point,eq]

namespace Differentiated
variable (j : a.Differentiated φ v u) (h : a.Invariant φ fun n => (v n).val)
include j h

theorem first (ξ : Ξ) (z : Y) (w x y : V) :
    (v (a.point ξ (mirror z))).d (flip φ w) (flip φ x) (flip φ y) =
      (v (a.point ξ z)).d w x y := by
  let r := channel (flip φ x) (flip φ y)
  let s := channel x y
  exact differentiate_reflection (φ:=φ) (a:=a)
    (F:=fun n => r (v n).val) (G:=fun n => s (v n).val)
    (P:=fun n t => r ((v n).d t)) (Q:=fun n t => s ((v n).d t))
    (fun i p => h i p x y) (fun n t => r.hasFDerivAt.comp_hasDerivAt _ (j.space n t))
    (fun n t => s.hasFDerivAt.comp_hasDerivAt _ (j.space n t)) ξ z w

theorem second (ξ : Ξ) (z : Y) (w t x y : V) :
    (v (a.point ξ (mirror z))).dd (flip φ w) (flip φ t) (flip φ x) (flip φ y) =
      (v (a.point ξ z)).dd w t x y := by
  let r := channel (flip φ x) (flip φ y)
  let s := channel x y
  exact differentiate_reflection (φ:=φ) (a:=a)
    (F:=fun n => r ((v n).d (flip φ t))) (G:=fun n => s ((v n).d t))
    (P:=fun n w => r ((v n).dd w (flip φ t))) (Q:=fun n w => s ((v n).dd w t))
    (fun i p => j.first h i p t x y)
    (fun n w => r.hasFDerivAt.comp_hasDerivAt _ (j.twice n w _))
    (fun n w => s.hasFDerivAt.comp_hasDerivAt _ (j.twice n w t)) ξ z w
end Differentiated

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
