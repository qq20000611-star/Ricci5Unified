import Ricci5.KummerFiveManifold
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Lifted real axial coordinates on the actual circle of the five-manifold -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

structure Arc where
  map : OpenPartialHomeomorph Circle ℝ
  inv : ∀ t, map.symm t = Circle.exp t

theorem arc_at (t : ℝ) : ∃ a : Arc, t ∈ a.map.target := by
  obtain ⟨e,m,h⟩ := isLocalHomeomorph_circleExp t
  exact ⟨⟨e.symm,fun _ => congrFun h.symm _⟩,m⟩

namespace Arc
variable {a b : Arc}

theorem covers (x : Circle) : ∃ a : Arc, x ∈ a.map.source := by
  obtain ⟨a,m⟩ := arc_at (x : ℂ).arg
  have k := a.map.map_target m
  rw [a.inv,Circle.exp_arg] at k
  exact ⟨a,k⟩

theorem left (h : x ∈ a.map.source) : Circle.exp (a.map x) = x := by
  rw [←a.inv,a.map.left_inv h]

theorem right (h : t ∈ a.map.target) : a.map (Circle.exp t) = t := by
  rw [←a.inv,a.map.right_inv h]

theorem coordinate (h : Circle.exp t ∈ a.map.source) :
    ∃ n : ℤ, a.map (Circle.exp t) = t + n * (2*Real.pi) :=
  Circle.exp_eq_exp.mp (left h)

theorem between (h : Circle.exp t ∈ a.map.source) :
    ∃ n : ℤ, (a.map ∘ Circle.exp) =ᶠ[𝓝 t] fun s => s + n * (2*Real.pi) := by
  obtain ⟨n,g⟩ := coordinate h
  refine ⟨n,?_⟩
  have k := a.map.map_source h
  rw [g] at k
  filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
    (a.map.open_target.mem_nhds k)] with s l
  have p := right l
  change a.map (Circle.exp (s + n * (2*Real.pi))) = _ at p
  rw [Circle.exp_add,Circle.exp_int_mul_two_pi,mul_one] at p
  exact p

theorem periodic {Y : Type*} {f : ℝ → Y} (h : x ∈ a.map.source) (k : x ∈ b.map.source)
    (e : Function.Periodic f (2*Real.pi)) : f (a.map x) = f (b.map x) := by
  obtain ⟨n,q⟩ := Circle.exp_eq_exp.mp ((left h).trans (left k).symm)
  rw [q,← zsmul_eq_mul]
  exact e.zsmul n _

end Arc

end Ricci5.ProductAtlas
