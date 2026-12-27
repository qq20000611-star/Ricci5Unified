import Ricci5.KummerB4HeatTimeSymmetry

/-! # Transverse inversion preserves the flat trace and the heat operator -/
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
variable {ι : Type*} [Fintype ι] {f : Form V} {b : Sharp V}
  {k : a.Domain → ℝ} {A : Frame V ι}

def flatTrace (A : Frame V ι) (b : Sharp V) (v : a.Domain → Jet V) (j : a.Domain) : Form V :=
  ∑ i, (v j).dd (A.e i) (b (A.l i))

namespace Differentiated
variable (j : a.Differentiated φ v u) (h : a.Invariant φ fun n => (v n).val)
include j h

theorem lap (d : Euclidean φ f) (m : (Jet.const f).Metric b) (A : Frame V ι) :
    a.Invariant φ (flatTrace A b v) := by
  intro ξ z x y
  simp only [flatTrace,d.trace m,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have w := j.second h ξ z (φ.symm (e i)) (φ.symm (e i)) x y
  simpa only [flip_e,map_smul,smul_apply,smul_eq_mul,←mul_assoc,reflectSign_sq,one_mul] using w

theorem heat (d : Euclidean φ f) (m : (Jet.const f).Metric b) (A : Frame V ι)
    (p : 0 < a.T) : a.Invariant φ (RegularGrid.heatTensor A b v u) :=
  (j.temporal h p).sub (j.lap h d m A)

end Differentiated

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
