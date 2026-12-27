import Ricci5.KummerB4HeatJets
import Ricci5.KummerB4HeatRead
import Ricci5.KummerB4RegularEquation

/-! # The scalar heat and Ricci–DeTurck expressions in the same frame -/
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

variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
  {f : Form V} {b : Sharp V} {A : Frame V ι}
  {S : a.Domain → Form V} {k : a.Domain → ℝ}

theorem laplace (p : Euclidean φ f) (d : (Jet.const f).Metric b)
    (A : Frame V ι) (ξ : Ξ) (l : Form V →L[ℝ] ℝ) :
    AxisHeat.P (a.tower φ v u ξ l) =
      a.component l (RegularGrid.heatTensor A b v u) ξ := by
  funext z
  simp only [AxisHeat.P,dt,second,tower,tensorJet,component,read,Function.comp_apply,
    RegularGrid.heatTensor,p.trace d,map_sub,map_sum]

theorem remainder (p : Euclidean φ f) (d : (Jet.const f).Metric b)
    (A : Frame V ι) (ξ : Ξ) (l : Form V →L[ℝ] ℝ) :
    a.component l (S - RegularGrid.heatTensor A b v u) ξ =
      a.component l S ξ - AxisHeat.P (a.tower φ v u ξ l) := by
  rw [laplace p d A]
  funext z
  exact map_sub l _ _

theorem formula (p : Euclidean φ f) (d : (Jet.const f).Metric b)
    (A : Frame V ι) (ξ : Ξ) (l : Form V →L[ℝ] ℝ) (R : a.Domain → Form V) :
    a.component l (S - RegularGrid.heatTensor A b v u + R) ξ =
      a.component l S ξ - AxisHeat.P (a.tower φ v u ξ l) + a.component l R ξ := by
  rw [←remainder p d A]
  funext z
  exact map_add l _ _

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
