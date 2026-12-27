import Ricci5.KummerB4HeatSolve
import Ricci5.KummerB4HeatTransfer
import Ricci5.KummerB4Canonical

/-! # From the canonical B4 errors to the right-hand side of the exterior heat problem -/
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
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I J M : Type*} {z : J → Zone} {g : Mesh I J} {l : Mesh M a.Domain}
    {T : Transfer z a.Domain (Form V) (Form (Space X))}
    {R P : J → Form (Space X)} {S Q : a.Domain → Form V} {D K : ℝ}

theorem relative_error (p : 0 ≤ D)
    (e : Mesh.Canonical g l T R S P D a.α a.β)
    (grid : a.Coverage l T.active K) (φ : V ≃ₗ[ℝ] E) :
    a.Regions φ (a.budget D) (T.exteriorError R S P) :=
  grid.regions p e.outerSupport e.outerEstimate φ

/-- The sign of both source terms can also be reversed by using −l
    as the component. The heat and Schauder constants are independent
    of the member of the chosen family. -/
theorem apply_errors (p : 0 ≤ D)
    (e : Mesh.Canonical g l T R S P D a.α a.β)
    (grid : a.Coverage l T.active K) (sum : (a.grid φ).TensorSum Q) (k : a.L.Stable) :
    a.Source (a.budget D) (Q + T.exteriorError R S P) ∧
      a.Solutions (a.budget D) (Q + T.exteriorError R S P) := by
  have f := tensor_source sum (relative_error p e grid φ) (a.budget_nn p)
  exact ⟨f,f.solutions k⟩

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
