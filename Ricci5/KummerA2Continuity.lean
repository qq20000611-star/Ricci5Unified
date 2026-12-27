import Ricci5.KummerA2NormOps

/-! # Continuity on arbitrary clipped sets and finite sums in the lifted norm -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {D : Set Y} {F : Field} {G : Ix → Field} {p M : ℝ}

theorem small_modulus (a : 0 < p) (M : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ M * h^p < ε := by
  have d := ((Real.continuous_rpow_const a.le).const_mul M).continuousWithinAt
    (x:=(0:ℝ)) (s:=Ioi 0)
  have x : M * (0:ℝ)^p < ε := by simpa [Real.zero_rpow a.ne'] using e
  have z : ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
  exact (z.and (d.tendsto.eventually (Iio_mem_nhds x))).exists

theorem near_of_dist {z y : Y} {h : ℝ} (d : dist y z < min h (h^2)) : Near z y h := by
  simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    max_lt_iff,lt_min_iff] at d
  exact ⟨d.1.2.le,d.2.1.le⟩

theorem Osc.cont (h : Osc D F p M) (a : 0 < p) : ContinuousOn F D := by
  intro z t
  apply Metric.continuousWithinAt_iff.mpr
  intro ε r
  obtain ⟨v,j,e⟩ := small_modulus a M r
  refine ⟨min v (v^2),by positivity,fun y s d => ?_⟩
  rw [Real.dist_eq]
  exact (h t s j (near_of_dist d)).trans_lt e

theorem bdd_sum (h : ∀ i, Bdd D (G i) M) :
    Bdd D (fun z => ∑ i, G i z) (5*M) := by
  intro z x
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [Ix] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i z x)

theorem osc_sum (h : ∀ i, Osc D (G i) p M) :
    Osc D (fun z => ∑ i, G i z) p (5*M) := by
  intro z x y l b r t
  rw [←Finset.sum_sub_distrib,mul_assoc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [Ix] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i x l r t)

theorem tick_sum (h : ∀ i, Tick D (G i) p M) :
    Tick D (fun z => ∑ i, G i z) p (5*M) := by
  intro z x y l b r t q
  rw [←Finset.sum_sub_distrib,mul_assoc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [Ix] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i x l r t q)

end Ricci5.Kummer.AxisHeat
