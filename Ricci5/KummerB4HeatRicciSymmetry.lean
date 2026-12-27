import Ricci5.KummerB4HeatFlatPull

/-! # The nonlinear flat-reference source is an invariant tensor -/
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

variable {c B : ℝ} {reg : a.Domain → Jet V}

omit [FiniteDimensional ℝ V] in
theorem lapse (g : (a.grid φ).Inputs reg v k) (ξ : Ξ) (z : Y) :
    k (a.point ξ (mirror z)) = k (a.point ξ z) := by
  let w := φ.symm (reflect z.2 - z.2)
  have e := g.spatial (a.point ξ z) w 1
  simpa only [grid,ray_point,w,LinearEquiv.apply_symm_apply,one_smul,add_sub_cancel,mirror] using e

theorem regular_invariant
    (g : (a.grid φ).Inputs reg v k)
    (m : (Jet.const f).Metric b) (d : Euclidean φ f)
    (sym : ∀ j, (v j).Sym) (jets : a.Differentiated φ v u)
    (p : 0 < c) (elliptic : Elliptic c f) (size : (a.grid φ).Amplitudes reg v B)
    (small : ∀ ξ, a.ε ξ ≤ tolerance c B)
    (source : RegularGrid.Operator A f b v u k F)
    (h : a.Invariant φ fun n => (v n).val) (time : 0 < a.T) :
    a.Invariant φ F ∧ a.Invariant φ (F - RegularGrid.heatTensor A b v u) := by
  have metric := g.metric m p elliptic size (fun i => small i.1) sym
  have e : a.Invariant φ F := by
    intro ξ z x y
    rw [source,source,jets.temporal h time ξ z,lapse g ξ z,
      jets.modified_inv h d m A metric ξ z x y]
  exact ⟨e,e.sub (jets.heat h d m A time)⟩

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
