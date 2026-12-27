import Ricci5.KummerB4HeatRead

/-! # The scaled grid implies the complete weighted forcing hypothesis of A2 -/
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

theorem Regions.tail (h : a.Regions φ w F) (p : ∀ ξ, 0 ≤ w ξ)
    (u : ‖l‖ ≤ 1) (ξ : Ξ) :
    Tail a.L.radius a.collar a.T a.α (a.α+a.β) (H.cost h * w ξ) (a.component l F ξ) := by
  have g := region_test h u ξ .away
  simp only [Region.domain,Region.weight,Region.radius,mul_one,div_one] at g
  refine ⟨a.exponents,mul_nonneg (H.pos h).le (p ξ),?_,?_,?_,g.bdd,g.osc⟩
  · intro z hz r
    have e := (region_test h u ξ .axis).bdd z ⟨hz,r⟩
    rw [Region.weight,mul_zero] at e
    exact abs_nonpos_iff.mp e
  · intro z hz r s
    exact (region_test h u ξ (.tip z hz r s)).bdd
  intro z hz r s
  have b := region_test h u ξ (.tip z hz r s)
  have e := b.annular (Region.radius_pos _)
  simp only [Region.domain,Region.weight,Region.radius] at e
  rw [Real.rpow_sub r,←mul_div_assoc]
  exact e

omit [NormedSpace ℝ U] in
theorem Regions.enlarge {v : Ξ → ℝ} (h : a.Regions φ w F) (k : ∀ ξ, w ξ ≤ v ξ) :
    a.Regions φ v F :=
  H.mono h fun i => mul_le_mul_of_nonneg_right (k i.1) i.2.1.range.1

omit [NormedSpace ℝ U] in
theorem Regions.add {v : Ξ → ℝ} {G : a.Domain → U} (h : a.Regions φ w F)
    (k : a.Regions φ v G) : a.Regions φ (w+v) (F+G) := by
  have p := H.add' h k
  unfold Regions
  refine p.mono fun i => ?_
  simp [weights,add_mul]

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
