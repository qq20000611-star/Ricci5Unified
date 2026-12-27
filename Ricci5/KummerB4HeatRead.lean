import Ricci5.KummerB4HeatPairs

/-! # The two global norms and the annular tests on the canonical grid -/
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
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : a.Domain → U} {l : U →L[ℝ] ℝ} {w : Ξ → ℝ}

def component (a : Slabs Ξ) (l : U →L[ℝ] ℝ) (F : a.Domain → U) (ξ : Ξ) : Field :=
  a.read (l ∘ F) ξ

theorem component_period (a : Slabs Ξ) (l : U →L[ℝ] ℝ) (F : a.Domain → U) (ξ : Ξ) :
    Periodic a.L a.T (a.component l F ξ) := a.periodic _ _

theorem first_test (h : H (a.grid φ).first ((a.grid φ).ε^2) (F ∘ (a.grid φ).point))
    (u : ‖l‖ ≤ 1) (ξ : Ξ) :
    Tested (slab a.T) (a.component l F ξ) (h.cost * a.ε ξ^2) (fun i => i.firstGap a.α) :=
  Tested.read h l u (fun i => (ξ,i)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem zero_test (h : H (a.grid φ).zero ((a.grid φ).ε^2) (F ∘ (a.grid φ).point))
    (u : ‖l‖ ≤ 1) (ξ : Ξ) :
    Tested (slab a.T) (a.component l F ξ) (h.cost * a.ε ξ^2) (fun i => i.h^a.α) :=
  Tested.read h l u (fun i => (ξ,i)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def weights (a : Slabs Ξ) (w : Ξ → ℝ) (i : a.Shell) := w i.1 * i.2.1.weight

def Regions (a : Slabs Ξ) (φ : V ≃ₗ[ℝ] E) (w : Ξ → ℝ) (F : a.Domain → U) :=
  H (a.grid φ).scaled (a.weights w) (F ∘ (a.grid φ).shell)

theorem region_test (h : a.Regions φ w F) (u : ‖l‖ ≤ 1) (ξ : Ξ) (b : a.Region) :
    Tested b.domain (a.component l F ξ) (H.cost h * w ξ * b.weight)
      (fun i => (i.h / b.radius)^a.α) :=
  Tested.read h l u (fun i => (ξ,⟨b,i⟩)) (fun _ => (mul_assoc _ _ _).symm)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
