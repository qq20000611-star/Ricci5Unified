import Ricci5.KummerOuterTail

/-! # Recovery of the value at any continuity point from a positive-scale heat average -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

theorem bounded_lim (h : Data F) (c : ContinuousAt F z) (b : ℝ) :
    Tendsto (fun i => avg (scale b i) R F z) atTop (𝓝 (μ₀ * F z)) := by
  obtain ⟨M,_,m⟩ := h.bound
  have a (y : Y) : Tendsto (fun n => sample (scale b n) F z y) atTop (𝓝 (F z)) := by
    have d : Continuous (fun r => z - δ r y) := by unfold δ; fun_prop
    have e : Tendsto (fun n => z - δ (scale b n) y) atTop (𝓝 z) := by
      have v : δ 0 y = 0 := by ext <;> simp [δ]
      simpa only [Function.comp_def,v,sub_zero] using! (d.tendsto 0).comp (scale_lim b)
    exact c.tendsto.comp e
  have j := tendsto_integral_of_dominated_convergence (μ:=volume)
    (F:=fun n y => R y * sample (scale b n) F z y)
    (f:=fun y => R y * F z) (fun y => R y * M)
    (fun n => (bandR.kernel.integrable h (scale b n) z).aestronglyMeasurable)
    (integrable_R.mul_const M) (fun n => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (edge_nn _)]
      exact mul_le_mul_of_nonneg_left (m _) (edge_nn _))
    (Eventually.of_forall fun y => (a y).const_mul _)
  rw [integral_mul_const] at j
  exact j

theorem localize (h : Measurable F) (c : ContinuousAt F z) :
    ∃ d > 0, Data ((ball z d).indicator F) ∧
      ContinuousAt ((ball z d).indicator F) z := by
  obtain ⟨d,p,e⟩ := Metric.mem_nhds_iff.mp (c.abs.eventually
    (gt_mem_nhds (show |F z| < |F z| + 1 by linarith)))
  refine ⟨d,p,⟨h.indicator measurableSet_ball,|F z|+1,by linarith [abs_nonneg (F z)],?_⟩,?_⟩
  · intro y
    by_cases u : y ∈ ball z d
    · rw [indicator_of_mem u]; exact (e u : |F y| < _).le
    rw [indicator_of_notMem u,abs_zero]; positivity
  exact c.congr ((show ∀ᶠ y in 𝓝 z, y ∈ ball z d from ball_mem_nhds z p).mono
    fun _ u => (indicator_of_mem u F).symm)

theorem read (h : Order F) (c : ContinuousAt F z) (p : 0 < b) :
    Tendsto (fun i => approx (scale b i) F z) atTop (𝓝 (F z)) := by
  obtain ⟨n,m,M,g⟩ := h
  obtain ⟨d,q,f,k⟩ := localize g.meas c
  have h : Order F := ⟨n,m,M,g⟩
  have a := ((bounded_lim f k b).add (tail_lim h p q z)).div_const μ₀
  rw [add_zero,indicator_of_mem (mem_ball_self q),mul_div_cancel_left₀ _ mass_pos.ne'] at a
  refine a.congr' (Eventually.of_forall fun i => ?_)
  have r : Growth (remote d z F) 0 n m M := by
    refine ⟨g.meas.indicator measurableSet_ball.compl,g.pos,g.order,?_⟩
    intro y u
    refine le_trans ?_ (g.bound y u)
    unfold remote
    by_cases e : y ∈ (ball z d)ᶜ <;> simp [e]
  simp only [approx,avg]
  rw [← integral_add (bandR.kernel.integrable f _ _) ((r.sampled z (scale_pos p i)).band bandR)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_add,sample,sample,sample,remote]
  by_cases e : z - δ (scale b i) y ∈ ball z d <;> simp [e]

theorem Ancient.identity (r : Ancient T F) (a : z.1 < T) (h : 0 < radius 0 z) (p : 0 < b) :
    approx b F z = F z := by
  have k := read r.order (r.regular z a h) p
  simp_rw [r.mean p a.le] at k
  exact tendsto_nhds_unique tendsto_const_nhds k

end Ricci5.Outer
