import Ricci5.KummerA5Contraction

/-! # Full-space inversion and both closed-ball criteria -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {ι : Type} [Fintype ι] {p : Params} {b : Pattern}
  {W : Vector ι} {P : Solution p b ι → Coefficients ι}
  {F : Solution p b ι → ι → Fn} {G : Solution p b ι → Forcing p b ι}
  {R K : ℝ}

theorem BracketOn.ball (a : BracketOn W P F G (Metric.closedBall 0 R) K)
    (h : Background p b W) (r : 0 ≤ R)
    (m : ∀ e, ‖e‖ ≤ R → ‖Jvec p b ι (G e)‖ ≤ R) :
    ∃! e, ‖e‖ ≤ R ∧ Correct W (P e) (F e) e := by
  have z := a.solve h Metric.isClosed_closedBall.isComplete ⟨0,Metric.mem_closedBall_self r⟩
    (fun e v => by simpa [Metric.mem_closedBall] using m e (by simpa [Metric.mem_closedBall] using v))
  simpa only [Metric.mem_closedBall,dist_zero_right] using z

theorem BracketOn.center_test (a : BracketOn W P F G (Metric.closedBall 0 R) K)
    (h : Background p b W) (r : 0 ≤ R) (l : ‖Jvec p b ι (G 0)‖ ≤ (1-‖J p b‖*K)*R) :
    ∃! e, ‖e‖ ≤ R ∧ Correct W (P e) (F e) e := by
  have m := ball_self_map (f:=fun e => Jvec p b ι (G e)) r
    (mul_nonneg (norm_nonneg _) a.nn) a.dist_le l
  have z := a.solve h Metric.isClosed_closedBall.isComplete ⟨0,Metric.mem_closedBall_self r⟩ m
  simpa only [Metric.mem_closedBall,dist_zero_right] using z

def threshold (p : Params) (b : Pattern) (ι : Type) [Fintype ι] :=
  (‖J p b‖+1)*rowPrice ι

theorem threshold_pos (p : Params) (b : Pattern) (ι : Type) [Fintype ι] :
    0 < threshold p b ι := mul_pos (by positivity) (row_pos _)

variable {P₀ : Coefficients ι} {M L : ℝ}

theorem Coefficients.Controlled.whole (a : P₀.Controlled p b M L) (h : Background p b W)
    (v : Forcing p b ι) (l : threshold p b ι * (M+p.R^2*L) < 1) :
    BracketOn W (fun _ => P₀) (fun _ => values v) (a.bracket h v)
      univ (perturbCost p ι M L) := by
  refine ⟨fun e _ => a.bracket_eq h v e,a.cost_nn,fun _ _ _ _ => a.bracket_lip h v _ _,?_⟩
  unfold threshold at l
  rw [mul_assoc] at l
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    a.cost_nn) l

theorem Coefficients.Controlled.fixed (a : P₀.Controlled p b M L) (h : Background p b W)
    (v : Forcing p b ι) (l : threshold p b ι * (M+p.R^2*L) < 1) :
    ∃! e : Solution p b ι, Correct W P₀ (values v) e := by
  have y := (a.whole h v l).solve h isComplete_univ univ_nonempty (Set.mapsTo_univ _ _)
  simpa using y

theorem fixed_seed (amp : ℝ) {P₀ : Coefficients (Fin 2)} (a : P₀.Controlled p b M L)
    (v : Forcing p b (Fin 2)) (l : threshold p b (Fin 2) * (M+p.R^2*L) < 1) :
    ∃! e : Solution p b (Fin 2), Correct (seed p b amp) P₀ (values v) e :=
  a.fixed (seed_background _ _ _) v l

end Ricci5.Kummer.Terminal
