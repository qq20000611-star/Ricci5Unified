import Ricci5.KummerOutsideReadParity

/-! # Single-valued periodic coefficients extended by zero only on the axes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

def component : Tensor →ₗ[ℝ] J → Field where
  toFun U j z := if 0 < ρ z.2 then observe U j z else 0
  map_add' U V := by
    funext j z
    by_cases m : 0 < ρ z.2 <;> simp [m]
  map_smul' r U := by
    funext j z
    by_cases m : 0 < ρ z.2 <;> simp [m]

theorem component_eq (h : 0 < ρ z.2) (U : Tensor) (j : J) :
    component U j z = observe U j z := ite_eq_left h

theorem component_near (h : 0 < ρ z.2) (U : Tensor) (j : J) :
    component U j =ᶠ[𝓝 z] observe U j :=
  ((Outer.physical.radius.cont.comp continuous_snd).continuousAt.eventually (lt_mem_nhds h)).mono
    fun _ m => component_eq m _ _

theorem component_periodic (h : ProductAtlas.Symmetric U)
    (m : v ∈ Outer.physical.Λ) (j : J) (z : Y) :
    component U j (z.1,z.2+v) = component U j z := by
  change (if 0 < ρ (z.2 + v) then _ else (0:ℝ)) = (if 0 < ρ z.2 then _ else _)
  rw [show ρ (z.2+v) = ρ z.2 from Outer.physical.periodic m z.2]
  split
  · rename_i k
    exact (observe_period h m j z.1 z.2).resolve_right (ne_of_gt k)
  rfl

theorem component_flip (U : Tensor) (j : J) :
    Transforms inversion (parity j) (component U j) := by
  intro z
  rw [invert_apply]
  change (if 0 < ρ (reflect z.2) then _ else (0:ℝ)) = _ * (if 0 < ρ z.2 then _ else _)
  rw [even]
  split
  · exact observe_reflect _ (by assumption) _ _
  rw [mul_zero]

end Ricci5.Outside
