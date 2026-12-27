import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Local smoothing of Hölder data in finite-dimensional real coordinates.
Both the uniform bound and the two-point constant are preserved on the
smaller closed ball. The function outside the larger ball is irrelevant. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped Convolution
namespace Ricci5.Kummer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : E} {r R α C : ℝ} {f : E → F}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem holder_continuous_on {s : Set E} (ha : 0 < α)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * dist x y ^ α) :
    ContinuousOn f s := by
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have d : Tendsto (fun y => dist y x) (𝓝[s] x) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (tendsto_id.mono_left nhdsWithin_le_nhds)
  have lim : Tendsto (fun y => C * dist y x ^ α) (𝓝[s] x) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne',mul_zero] using
      (d.rpow_const (p:=α) (Or.inr ha.le)).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ lim
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (dist_eq_norm _ _).le.trans (h y hy x hx)

/-- A normalized bump of radius σ gives an approximation with uniform
error at most C σ^α, using no extension hypothesis at the outer boundary. -/
theorem holder_mollify_radius {σ : ℝ} (hs : 0 < σ) (hr : r + σ ≤ R)
    (ha : 0 < α) (hc : 0 ≤ C)
    (h : ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, ‖f x - f y‖ ≤ C * dist x y ^ α) :
    ∃ g : E → F, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r, ‖g x - g y‖ ≤ C * dist x y ^ α) ∧
      (∀ x ∈ closedBall p r, dist (g x) (f x) ≤ C * σ ^ α) ∧
      ∀ B : ℝ, (∀ x ∈ closedBall p R, ‖f x‖ ≤ B) → ∀ x ∈ closedBall p r, ‖g x‖ ≤ B := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let b : ContDiffBump (0 : E) := ⟨σ/2,σ,half_pos hs,half_lt_self hs⟩
  let u := (closedBall p R).indicator f
  have integ : Integrable u μ := (integrable_indicator_iff measurableSet_closedBall).mpr
    ((holder_continuous_on ha h).integrableOn_compact (isCompact_closedBall _ _))
  have near {x z : E} (hx : x ∈ closedBall p r) (hz : z ∈ ball x σ) :
      z ∈ closedBall p R := by
    have a := mem_closedBall.mp hx
    have c := mem_ball.mp hz
    exact mem_closedBall.mpr ((dist_triangle z x p).trans (by linarith))
  have shift {x t : E} (hx : x ∈ closedBall p r) (ht : t ∈ ball (0:E) σ) :
      x-t ∈ closedBall p R := by
    apply near hx
    have e : dist (x-t) x = dist t 0 := by simp
    exact mem_ball.mpr (e.trans_lt (mem_ball.mp ht))
  let k := b.normed μ
  have mass : (∫ t, k t ∂μ) = 1 := b.integral_normed
  have pos : ∀ t, 0 ≤ k t := b.nonneg_normed
  have supp : Function.support k ⊆ ball (0:E) σ := b.support_normed_eq.subset
  have compact : HasCompactSupport k := b.hasCompactSupport_normed
  have existsAt := compact.convolutionExists_left (lsmul ℝ ℝ) b.continuous_normed
    integ.locallyIntegrable
  refine ⟨k ⋆[lsmul ℝ ℝ, μ] u,compact.contDiff_convolution_left (lsmul ℝ ℝ)
    b.contDiff_normed integ.locallyIntegrable,?_,?_,?_⟩
  · intro x hx y hy
    rw [convolution_def,convolution_def,← integral_sub (existsAt x) (existsAt y)]
    let H := C * dist x y ^ α
    have hk : Integrable k μ := b.integrable_normed
    refine (norm_integral_le_of_norm_le (hk.mul_const H) ?_).trans_eq ?_
    · filter_upwards with t
      simp only [lsmul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg (pos t)]
      by_cases hz : k t = 0
      · simp [hz]
      apply mul_le_mul_of_nonneg_left _ (pos t)
      have ax := shift hx (supp hz)
      have ay := shift hy (supp hz)
      rw [show u (x-t) = f (x-t) from indicator_of_mem ax f,
        show u (y-t) = f (y-t) from indicator_of_mem ay f]
      simpa only [H,dist_sub_right] using h _ ax _ ay
    · rw [integral_mul_const,mass,one_mul]
  · intro x hx
    refine dist_convolution_le (mul_nonneg hc (Real.rpow_nonneg hs.le α))
      supp pos mass integ.aestronglyMeasurable ?_
    intro z hz
    have a := near hx hz
    rw [show u z = f z from indicator_of_mem a f,dist_eq_norm]
    exact (h _ a _ (near hx (mem_ball_self hs))).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hz).le ha.le) hc)
  · intro B hB x hx
    have nn := (norm_nonneg _).trans (hB _ (near hx (mem_ball_self hs)))
    rw [← dist_zero_right]
    refine dist_convolution_le nn supp pos mass integ.aestronglyMeasurable ?_
    intro z hz
    have a := near hx hz
    rw [show u z = f z from indicator_of_mem a f,dist_zero_right]
    exact hB _ a

theorem holder_mollify (hr : r < R) (ha : 0 < α) (hc : 0 ≤ C)
    (h : ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, ‖f x - f y‖ ≤ C * dist x y ^ α) :
    ∃ g : ℕ → E → F, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧
      (∀ n, ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r,
        ‖g n x - g n y‖ ≤ C * dist x y ^ α) ∧
      TendstoUniformlyOn g f atTop (closedBall p r) ∧
      ∀ B : ℝ, (∀ x ∈ closedBall p R, ‖f x‖ ≤ B) → ∀ n, ∀ x ∈ closedBall p r, ‖g n x‖ ≤ B := by
  let σ (n : ℕ) := min (R-r) (1 / ((n:ℝ)+1))
  have pos (n : ℕ) : 0 < σ n := lt_min (sub_pos.mpr hr) (by positivity)
  have small (n : ℕ) : r + σ n ≤ R := by
    have hle : σ n ≤ R-r := min_le_left _ _
    linarith
  have lim : Tendsto σ atTop (𝓝 0) :=
    squeeze_zero (fun n => (pos n).le) (fun _ => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have err : Tendsto (fun n => C * σ n ^ α) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne',mul_zero] using
      (lim.rpow_const (p:=α) (Or.inr ha.le)).const_mul C
  choose g smooth hold bound sup using fun n => holder_mollify_radius (pos n) (small n) ha hc h
  refine ⟨g,smooth,hold,Metric.tendstoUniformlyOn_iff.mpr ?_,fun B hB n => sup n B hB⟩
  intro ε he
  filter_upwards [err.eventually_lt_const he] with n hn x hx
  exact (dist_comm _ _).le.trans_lt ((bound n x hx).trans_lt hn)

end Ricci5.Kummer
