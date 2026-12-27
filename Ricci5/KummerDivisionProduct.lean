import Ricci5.KummerDivisionSwap

/-! # Joint division by the product of two squared scales -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Division

open MeasureTheory Metric
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {t : ℝ} {f : E × ℝ → V}

variable {F G : Box E → ℝ}

def product (G : Box E → ℝ) (p : Box E) := twice (G ∘ swap) (swap p)

variable [FiniteDimensional ℝ E]

theorem rectangle (u : ContDiffAt ℝ ∞ G ((x,0),0))
    (k : ∀ᶠ p in 𝓝 ((x,(0:ℝ)),(0:ℝ)), F p = p.2^2 * G p)
    (v : ∀ᶠ p in 𝓝 (x,(0:ℝ)), F (pin p) = 0)
    (w : ∀ᶠ p in 𝓝 ((x,(0:ℝ)),(0:ℝ)), F p = F (neg p)) :
    ContDiffAt ℝ ∞ (product G) ((x,0),0) ∧
    ∀ᶠ p in 𝓝 ((x,(0:ℝ)),(0:ℝ)), F p = p.2^2 * p.1.2^2 * product G p := by
  have s : ContDiffAt ℝ ∞ swap ((x,0),0) := by unfold swap; fun_prop
  have g : ContDiffAt ℝ ∞ (G ∘ swap) ((x,0),0) := u.comp (f:=swap) ((x,0),0) s
  refine ⟨(smooth_twice g).comp (f:=swap) _ s,?_⟩
  have n := s.continuousAt.tendsto.eventually (even_quot u k w)
  have o : ContinuousAt (fun p : E × ℝ => (p,(0:ℝ))) (x,0) := by fun_prop
  have d : ∀ᶠ y in 𝓝 (x,(0:ℝ)), fderiv ℝ (G ∘ swap) (y,0) (0,1) = 0 := by
    filter_upwards [o.tendsto.eventually n.eventually_nhds,
      o.tendsto.eventually ((g.of_le (by simp : 1 ≤ (∞:WithTop ℕ∞))).eventually
        (by simp))] with y h t
    have a : ContinuousAt (fun z : ℝ => (y,z)) 0 := by fun_prop
    exact even_zero (t.differentiableAt one_ne_zero) (a.tendsto.eventually h)
  have a := second g (zero_quot u k v) d
  filter_upwards [k,s.continuousAt.tendsto.eventually a] with p l t
  rw [l,mul_assoc]
  exact congrArg (p.2^2 * ·) t

end Ricci5.Division
