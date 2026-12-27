import Ricci5.KummerB4Ricci

/-! # Metric compatibility of the inverse and cancellation under a trace -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Jet V} {b : Sharp V}

omit [FiniteDimensional ℝ V] in
theorem Frame.slide (a : Frame V ι) (A : Bi V E) (b : Sharp V) (L : Lin V V) :
    ∑ i, A (L (a.e i)) (b (a.l i)) =
      ∑ i, A (a.e i) (b ((a.l i).comp L)) := by
  have dual (j) : (a.l j).comp L = ∑ i, a.l j (L (a.e i)) • a.l i :=
    (expand_dual a ((a.l j).comp L)).symm
  calc
    _ = ∑ i, A (∑ j, a.l j (L (a.e i)) • a.e j) (b (a.l i)) := by simp only [a.expand]
    _ = _ := by
      simp only [dual,map_sum,map_smul,sum_apply,smul_apply]
      exact Finset.sum_comm

theorem Jet.Metric.inverse_parallel (m : g.Metric b) (t : V) (l : Dual V) :
    derivInv b (g.d t) l = -christ b g.d t (b l) - b (l.comp (christ b g.d t)) := by
  apply m.ext
  intro z
  rw [derivInv_apply,map_neg,neg_apply,m.right,m.compatible,map_sub,sub_apply,map_neg,
    neg_apply,m.right,ContinuousLinearMap.comp_apply,m.base _ (b l),m.right]
  abel

theorem Jet.Metric.trace_parallel (m : g.Metric b) (a : Frame V ι)
    (t : V) (A : Bi V E) :
    a.trace (derivInv b (g.d t)) A =
      - (∑ i, A (christ b g.d t (a.e i)) (b (a.l i))) -
        ∑ i, A (a.e i) (christ b g.d t (b (a.l i))) := by
  rw [a.slide A]
  simp only [Frame.trace,m.inverse_parallel,map_sub,map_neg,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  abel

end Ricci5.Kummer.Residual
