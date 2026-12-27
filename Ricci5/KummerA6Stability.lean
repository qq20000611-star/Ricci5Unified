import Ricci5.KummerA6Sewing

/-! # Continuity with a uniform defect bound, including variation of endpoints -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

variable {ι : Type*} {L : Filter ι} {G : ι → ℝ → ℝ → E} {s t : ι → ℝ}

variable [CompleteSpace E]

theorem Control.stable (h : Control A a b C q) (k : Sub a b x y)
    (u : ∀ᶠ i in L, Control (G i) a b C q ∧ Sub a b (s i) (t i))
    (g : ∀ n, Tendsto (fun i => sums (G i) n (s i) (t i)) L (𝓝 (sums A n x y))) :
    Tendsto (fun i => value (G i) (s i) (t i)) L (𝓝 (value A x y)) := by
  rw [Metric.tendsto_nhds]
  intro ε d
  have p : 0 < ε/3 := by positivity
  obtain ⟨n,r⟩ := ((small h.pos C a b).eventually (gt_mem_nhds p)).exists
  have m := (h.unif k n).trans_lt r
  filter_upwards [u,Metric.tendsto_nhds.mp (g n) _ p] with i b k'
  have w := (b.1.unif b.2 n).trans_lt r
  rw [dist_comm] at w
  exact (dist_triangle4 _ (sums (G i) n (s i) (t i)) (sums A n x y) _).trans_lt
    (by linarith only [w,k',m])

end Sewing

end Ricci5.A6
