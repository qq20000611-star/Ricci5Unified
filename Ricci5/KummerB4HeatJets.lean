import Ricci5.KummerB4HeatGrid
import Ricci5.KummerB4HeatEuclidean

/-! # From physical regular jets on the flat quotient to actual component derivatives -/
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

/-- The three jet identities on a periodic chart. On the two time
    faces only derivatives within the closed interval are used. -/
structure Differentiated (a : Slabs Ξ) (φ : V ≃ₗ[ℝ] E)
    (v : a.Domain → Jet V) (u : a.Domain → Form V) : Prop where
  space : ∀ j x, HasDerivAt (fun r => (v (a.ray φ j x r)).val) ((v j).d x) 0
  twice : ∀ j x y, HasDerivAt (fun r => (v (a.ray φ j x r)).d y) ((v j).dd x y) 0
  time : ∀ ξ x, ∀ t ∈ Icc (0:ℝ) a.T,
    HasDerivWithinAt (fun r => (v (a.point ξ (r,x))).val) (u (a.point ξ (t,x))) (Icc 0 a.T) t

def tensorJet (φ : V ≃ₗ[ℝ] E) (v : Jet V) (u : Form V) : Word → Form V
  | [] => v.val
  | [none] => u
  | [some i] => v.d (φ.symm (e i))
  | [some i,some j] => v.dd (φ.symm (e i)) (φ.symm (e j))
  | _ => 0

def tower (a : Slabs Ξ) (φ : V ≃ₗ[ℝ] E) (v : a.Domain → Jet V) (u : a.Domain → Form V)
    (ξ : Ξ) (l : Form V →L[ℝ] ℝ) : Tower :=
  fun w z => l (tensorJet φ (v (a.point ξ z)) (u (a.point ξ z)) w)

theorem Differentiated.jets (p : a.Differentiated φ v u)
    (ξ : Ξ) (l : Form V →L[ℝ] ℝ) : Jets (Icc 0 a.T) (a.tower φ v u ξ l) 2 := by
  constructor
  · intro w hw i t _ x
    have q (j : Ix) := p.twice (a.point ξ (t,x)) (φ.symm (e i)) (φ.symm (e j))
    match w with
    | [] =>
      have h := p.space (a.point ξ (t,x)) (φ.symm (e i))
      simpa only [Function.comp_def,ray_basis,tower,tensorJet] using!
        l.hasFDerivAt.comp_hasDerivAt 0 h
    | [some j] =>
      simpa only [Function.comp_def,ray_basis,tower,tensorJet] using!
        l.hasFDerivAt.comp_hasDerivAt 0 (q j)
    | none :: r => simp only [degree_cons,cost] at hw; omega
    | some j :: k :: r =>
      cases k <;> simp only [degree_cons,cost] at hw <;> omega
  intro w hw x t e
  cases w with
  | nil => exact l.hasFDerivAt.comp_hasDerivWithinAt t (p.time ξ x t e)
  | cons i r => cases i <;> simp only [degree_cons,cost] at hw <;> omega

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
