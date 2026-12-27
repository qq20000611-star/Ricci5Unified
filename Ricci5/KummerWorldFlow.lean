import Ricci5.KummerWorldSeed

/-! # A chart Ricci flow and the bijective map to its spacetime model -/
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

open scoped Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘(ℝ,Space5) ∞ M]

namespace Seed
variable [CompactSpace X] [T2Space X] (r : Seed D s M)

def flow (steps : ∀ t ∈ Ico 0 T, t+s ∈ U) : ChartRicciFlow M T where
  metric p t := r.view p (t+s)
  smooth := by
    intro p i j z m
    have c : ContDiff ℝ ∞ (fun y : Z => (y.1+s,y.2)) := by fun_prop
    exact (((r.solution p (steps _ m.1) m.2).smooth i j).comp z c.contDiffAt).contDiffWithinAt
  positive := fun p t u x h => (r.solution p (steps t u) h).positive
  overlap := fun p q t u y a b => r.compatible (steps t u) p q y a b
  evolution := by
    intro p t u x h i j
    have w := ((r.solution p (steps t u) h).equation i j).comp t ((hasDerivAt_id' t).add_const s)
    rw [mul_one] at w
    exact w.hasDerivWithinAt

omit [IsManifold 𝓘(ℝ,Space5) ∞ M] in
def position (t : ℝ) (h : t ∈ U) : M ≃ X where
  toFun p := D.go s t (r.label p)
  invFun x := r.label.symm (D.go t s x)
  left_inv p := by dsimp only; rw [D.inverse r.time h,r.label.symm_apply_apply]
  right_inv x := by dsimp only; rw [r.label.apply_symm_apply,D.inverse h r.time]

omit [IsManifold 𝓘(ℝ,Space5) ∞ M] in
theorem reading (ht : t ∈ U) (p : M) (m : A ∈ D.tiles)
    (b : (t,r.position t ht p) ∈ A.source) :
    ∃ P, MetricChangeAt (r.view p t) (A.metric t) P (chartAt Space5 p p) ∧
      P (chartAt Space5 p p) = A.code (t,r.position t ht p) := by
  have c := r.ready p (mem_chart_target Space5 p)
  obtain ⟨B,Q,h⟩ := c.at_time r.time ht
  have e : (t,D.go s t (root r.label p (chartAt Space5 p p))) = (t,r.position t ht p) := by
    simp only [root,Function.comp_apply,(chartAt Space5 p).left_inv (mem_chart_source Space5 p)]
    rfl
  rw [←e] at b ⊢
  have q := h.change m b
  exact ⟨_,q.coordinate r.time ht c,q.writes.symm⟩

end Seed

end Ricci5.World
