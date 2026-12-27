import Ricci5.KummerProductAtlasCocycle

/-! # Pointwise labels for covariant symmetric tensors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

open Kummer.AxisHeat
variable [FlatShape]

namespace Site
variable {a b : Site} {p q : FiveManifold} {u v : E}

def base (p : FiveManifold) := (cover p).choose

theorem member_base (p : FiveManifold) : p ∈ (base p).chart.source := (cover p).choose_spec

def shift (m : p ∈ a.chart.source) (n : p ∈ b.chart.source) : Fibre ≃ₗ[ℝ] Fibre :=
  LinearEquiv.ofLinearMap (assign (a.jac b p)) (assign (b.jac a p))
    (by apply LinearMap.ext; intro h
        simp only [LinearMap.comp_apply,LinearMap.id_apply,←assign_comp,←jac_comp m n m,
          jac_self m,assign_id])
    (by apply LinearMap.ext; intro h
        simp only [LinearMap.comp_apply,LinearMap.id_apply,←assign_comp,←jac_comp n m n,
          jac_self n,assign_id])

def pick (a : Site) (p : FiveManifold) : Fibre ≃ₗ[ℝ] Fibre := by
  classical
  exact if m : p ∈ a.chart.source then shift m (member_base p) else LinearEquiv.refl _ _

theorem pick_eq (m : p ∈ a.chart.source) : a.pick p = shift m (member_base p) := by
  classical
  exact dite_eq_left m

theorem pick_convert (m : p ∈ a.chart.source) (n : p ∈ b.chart.source) (h : Fibre) :
    a.pick p ((b.pick p).symm h) = assign (a.jac b p) h := by
  rw [pick_eq m,pick_eq n,jac_comp m (member_base p) n,assign_comp]
  rfl

end Site

end Ricci5.ProductAtlas
