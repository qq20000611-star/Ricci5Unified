import Ricci5.KummerA2Jets

/-! # Joint continuity from bounded spatial derivatives and the time derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {T a M : ℝ} {V : Tower} {k : ℕ}

theorem par_continuous (h : Par T V k a M) (q : 2 ≤ k) :
    ContinuousOn (V []) (slab T) := by
  intro z x
  have m : 0 ≤ M := (abs_nonneg _).trans (h.estimates.sup [] (by simp) z x)
  have c := (h.jets.time [] q z.2 z.1 x).continuousWithinAt
  rw [Metric.continuousWithinAt_iff] at c ⊢
  intro ε d
  obtain ⟨δ,u,l⟩ := c (ε/2) (by positivity)
  have b : 0 < 10*M+1 := by linarith
  refine ⟨min δ (ε/(10*M+1)),by positivity,fun y t p => ?_⟩
  rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub] at p
  have v := l t (show dist y.1 z.1 < δ by
    rw [dist_eq_norm]; exact (max_lt_iff.mp p).1.trans_le (min_le_left _ _))
  have g := space_mean (D:=fun i => V [some i])
    (fun i => h.jets.space [] (by simp; omega) i y.1 t)
    m (le_refl ‖y.2-z.2‖) (fun i w _ =>
      h.estimates.sup [some i] (by simp [cost]; omega) (y.1,w) t)
  have y₀ := (lt_div_iff₀ b).mp ((max_lt_iff.mp p).2.trans_le (min_le_right _ _))
  rw [Prod.mk.eta] at g
  rw [Real.dist_eq] at v ⊢
  apply (abs_sub_le _ (V [] (y.1,z.2)) _).trans_lt
  linarith [norm_nonneg (y.2-z.2)]

end Ricci5.Kummer.AxisHeat
