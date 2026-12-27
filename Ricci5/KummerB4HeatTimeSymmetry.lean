import Ricci5.KummerB4HeatSpatialSymmetry

/-! # Symmetry of the time derivative at both faces of a nondegenerate slab -/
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

theorem point_time (a : Slabs Ξ) (ξ : Ξ) (t : ℝ) (x : E) :
    a.point ξ ((projIcc 0 a.T a.duration t).val,x) = a.point ξ (t,x) := by
  simp only [point,projIcc_of_mem a.duration (projIcc 0 a.T a.duration t).property]

namespace Differentiated
variable (j : a.Differentiated φ v u) (h : a.Invariant φ fun n => (v n).val)
include j h

theorem temporal (t : 0 < a.T) : a.Invariant φ u := by
  rintro ξ ⟨s,z⟩ x y
  let r := channel (flip φ x) (flip φ y)
  let l := channel x y
  let q := projIcc 0 a.T a.duration s
  have f := r.hasFDerivAt.comp_hasDerivWithinAt q.val (j.time ξ (reflect z) q.val q.property)
  have g := l.hasFDerivAt.comp_hasDerivWithinAt q.val (j.time ξ z q.val q.property)
  have e : (fun t => r (v (a.point ξ (t,reflect z))).val) =
      fun t => l (v (a.point ξ (t,z))).val := funext fun t => h ξ (t,z) x y
  have unique := uniqueDiffOn_Icc t q.val q.property
  have left := f.derivWithin unique
  have right := g.derivWithin unique
  simp only [Function.comp_def,q,point_time,e] at left right
  exact left.symm.trans right

end Differentiated

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
