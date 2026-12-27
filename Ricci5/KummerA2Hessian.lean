import Ricci5.KummerA2Potential

/-! # Global Hessian and first spatial derivative estimates up to the initial plane -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {B a M T : ℝ} {F : Field} {w : Word}

theorem basic_dominates (d : 0 < B) (a : ℝ) (m : 0 ≤ M) :
    fullCost B 2 a * (kernelCost * M) ≤ basicCost B a * M := by
  rw [basicCost,mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg (geom_pos (by norm_num)).le (by positivity)))
    (mul_nonneg kernelCost_pos.le m)

namespace Rough
variable (f : Rough T a M F) (d : 0 < B)
include f d

theorem hessian (s : HasSpace w) (l : degree w = 2) :
    Osc univ (potential B F w) a (basicCost B a*M) := by
  have c := mul_nonneg kernelCost_pos.le f.nn
  apply Osc.mono _ (basic_dominates d a f.nn)
  apply f.frac.osc d c (heat_coherent f.data) l (f.rate s (by omega))
  intro i
  exact f.rate (s.cons i) (by rw [degree_cons]; have := cost_two i; omega)

theorem partial_time (s : HasSpace w) (l : degree w = 1) :
    Tick univ (potential B F w) (1+a) (basicCost B a*M) := by
  have c := mul_nonneg kernelCost_pos.le f.nn
  apply Tick.mono _ (basic_dominates d a f.nn)
  exact f.frac.clock d c (heat_coherent f.data) (show degree w+1=2 by omega)
    (f.rate s (by omega)) (f.rate (s.cons none) (by rw [degree_cons,cost]; omega))

theorem trace_bound : Bdd univ (trace₅ (potential B F)) (5*(basicCost B a*M)) :=
  bdd_sum (G:=fun i => potential B F (second i))
    (fun i => f.space_bound d (second_space i) (by simp))

theorem trace_osc : Osc univ (trace₅ (potential B F)) a (5*(basicCost B a*M)) :=
  osc_sum (G:=fun i => potential B F (second i))
    (fun i => f.hessian d (second_space i) (by simp))

theorem trace_lim (z : Y) :
    Tendsto (fun n => trace₅ (low B (heatPart F) n) z) atTop (𝓝 (trace₅ (potential B F) z)) :=
  tendsto_finsetSum _ (fun i _ => (f.spaceSum d (second_space i) (by simp)).lim z)

theorem trace_partial (n : ℕ) (z : Y) :
    |trace₅ (low B (heatPart F) n) z| ≤ 5 * (geom a * B^a * (kernelCost*M)) := by
  suffices v : ∀ i, Bdd univ (low B (heatPart F) n (second i)) (geom a * B^a * (kernelCost*M))
    from bdd_sum v z trivial
  intro i y _
  have g := f.rate (second_space i) (by simp)
  rw [order_eq (degree_second i)] at g
  rw [mul_comm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (cost_sum
    (f:=fun b => heatPart F b (second i) y) d (mul_nonneg kernelCost_pos.le f.nn)
    (fun b j => g _ j _) (geo_sum d f.frac.pos) n)
end Rough

end Ricci5.Kummer.AxisHeat
