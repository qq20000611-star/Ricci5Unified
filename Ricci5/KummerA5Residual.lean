import Ricci5.KummerA5Ball

/-! # The residual-dependent test and convergence of the forward iteration -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {ι : Type} [Fintype ι] {p : Params} {b : Pattern}
  {W : Vector ι} {P : Coefficients ι} {M L R K : ℝ}
  {F : Solution p b ι → Forcing p b ι}

namespace Coefficients.Controlled

theorem residual (a : P.Controlled p b M L) (h : Background p b W) (k : 0 ≤ K)
    (d : ∀ e, ‖e‖ ≤ R → ∀ v, ‖v‖ ≤ R → dist (F e) (F v) ≤ K * dist e v)
    (s : ‖J p b‖ * (perturbCost p ι M L + K) < 1) :
    BracketOn W (fun _ => P) (fun e => values (F e)) (fun e => a.bracket h (F e) e)
      (Metric.closedBall 0 R) (perturbCost p ι M L + K) := by
  refine ⟨fun _ _ => a.bracket_eq h _ _,add_nonneg a.cost_nn k,?_,s⟩
  intro e x v y
  simp only [Metric.mem_closedBall,dist_zero_right] at x y
  have z := (a.bracket_lip h (F e) e v)
  apply (dist_triangle _ (a.bracket h (F e) v) _).trans
  rw [add_mul]
  apply add_le_add z
  rw [bracket,bracket,dist_add_left]; exact d _ x _ y

theorem iterate (a : P.Controlled p b M L) (h : Background p b W) (f : Forcing p b ι)
    (l : threshold p b ι * (M+p.R^2*L) < 1) :
    ∃ y, Correct W P (values f) y ∧
      (∀ e, Tendsto (fun n : ℕ => (Jvec p b ι ∘ a.bracket h f)^[n] e) atTop (𝓝 y)) ∧
      ‖y‖ ≤ ‖Jvec p b ι (a.bracket h f 0)‖ / (1-‖J p b‖ * perturbCost p ι M L) := by
  have g := a.whole h f l
  let z := Jvec p b ι ∘ a.bracket h f
  have k : ContractingWith ⟨‖J p b‖ * perturbCost p ι M L,
      mul_nonneg (norm_nonneg _) a.cost_nn⟩ z :=
    ⟨g.small,LipschitzWith.of_dist_le_mul fun _ _ => g.dist_le _ (mem_univ _) _ (mem_univ _)⟩
  refine ⟨_,(a.fixed_iff h f _).mpr k.fixedPoint_isFixedPt.symm,
    k.tendsto_iterate_fixedPoint,?_⟩
  simpa only [dist_zero_left] using! k.dist_fixedPoint_le 0

end Coefficients.Controlled

end Ricci5.Kummer.Terminal
