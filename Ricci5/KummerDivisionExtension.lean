import Ricci5.KummerDivisionQuadratic

/-! # Extension across a coordinate hyperplane by continuity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Division

open MeasureTheory Metric
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {t : ℝ} {f : E × ℝ → V}

omit [NormedSpace ℝ E] in
theorem plane {f g : E × ℝ → ℝ} (u : ContinuousAt f (x,0))
    (v : ContinuousAt g (x,0)) (e : ∀ᶠ p in 𝓝 (x,(0:ℝ)), p.2 ≠ 0 → f p = g p) :
    f (x,0) = g (x,0) := by
  have t : Tendsto (fun r : ℝ => (x,r)) (𝓝[≠] (0:ℝ)) (𝓝 (x,(0:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq (u.tendsto.comp t) (v.tendsto.comp t)
    (by filter_upwards [t.eventually e,self_mem_nhdsWithin] with r k z using k z)

theorem extend {f g : E × ℝ → ℝ}
    (u : ContDiffAt ℝ ∞ f (x,0)) (v : ContDiffAt ℝ ∞ g (x,0))
    (e : ∀ᶠ p in 𝓝 (x,(0:ℝ)), p.2 ≠ 0 → f p = g p) :
    f =ᶠ[𝓝 (x,0)] g := by
  filter_upwards [e.eventually_nhds,e,
    (u.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞))).eventually (by simp),
    (v.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞))).eventually (by simp)] with p h k l r
  rcases p with ⟨q,t⟩
  by_cases b : t = 0
  · subst t
    exact plane l.continuousAt r.continuousAt h
  exact k b

end Ricci5.Division
