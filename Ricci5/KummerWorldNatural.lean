import Ricci5.KummerWorldSolution

/-! # Naturality of the transported metric under changes of initial coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

open Metric
variable {f g : ℝ → X} {L : Atlas X U} {I K : Set ℝ}

variable {D : Strip X U} {σ : Space5 → X} {P Q : Space5 → Space5}

theorem natural {ρ : Space5 → X} (a : Admits D s σ x t) (b : Admits D s ρ (P x) t)
    (d : DifferentiableAt ℝ P x) (e : σ =ᶠ[𝓝 x] ρ ∘ P) :
    metric D s σ t x = (jac P x)ᵀ * metric D s ρ t (P x) * jac P x := by
  obtain ⟨A,Q,v⟩ := b
  have r : ∀ᶠ y in 𝓝 x, (t,(Q ∘ P) y) ∈ A.target ∧
      (t,D.go s t (σ y)) = A.point (t,(Q ∘ P) y) := by
    filter_upwards [d.continuousAt.eventually v.germ,e] with y h l
    rw [l]
    exact h
  rw [Represents.by_germ a v.member r,v.value]
  change (jac (Q ∘ P) x)ᵀ * A.metric t (Q (P x)) * jac (Q ∘ P) x =
    (jac P x)ᵀ * ((jac Q (P x))ᵀ * A.metric t (Q (P x)) * jac Q (P x)) * jac P x
  rw [jac_comp d (v.smooth.differentiableAt (by simp)),transpose_mul]
  simp only [Matrix.mul_assoc]

theorem Ready.of_open {S : Set Space5} (o : IsOpen S) (r : ∀ x ∈ S, Admits D s σ x s)
    (h : x ∈ S) : Ready D s σ x :=
  (show ∀ᶠ y in 𝓝 x, y ∈ S from o.mem_nhds h).mono r

variable [CompactSpace X] [T2Space X]

theorem Ready.at_time (h : Ready D s σ x) (hs : s ∈ U) (ht : t ∈ U) :
    Admits D s σ x t :=
  (show ∀ᶠ y in 𝓝 x, Admits D s σ y s from h).self_of_nhds.propagate hs ht

end Ricci5.World
