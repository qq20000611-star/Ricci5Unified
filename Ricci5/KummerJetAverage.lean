import Ricci5.KummerClassicalJet
import Ricci5.KummerHolderMollify

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Averaging a full second-order jet uses only data on the larger
closed ball. The value bound and the approximation error need no
assumptions on any extension of the jet outside that ball. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

variable {g : E → FullJet} {k : E → ℝ} {o x : E} {s σ R U M α : ℝ}

private theorem jet_shift_mem {t : E} (small : s + σ ≤ R)
    (hx : x ∈ closedBall o s) (ht : t ∈ ball (0:E) σ) :
    x - t ∈ closedBall o R := by
  have near : dist (x-t) x ≤ σ := by simpa using (mem_ball.mp ht).le
  exact mem_closedBall.mpr ((dist_triangle _ x _).trans
    ((add_le_add near (mem_closedBall.mp hx)).trans (by rwa [add_comm])))

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Truncation to the larger ball does not change the integrand. -/
theorem jet_average_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → V} (hg : ContinuousOn g (closedBall o R))
    (hk : Continuous k) (hc : HasCompactSupport k)
    (supp : Function.support k ⊆ ball (0:E) σ) (small : s + σ ≤ R)
    (hx : x ∈ closedBall o s) :
    Integrable (fun t => k t • g (x-t)) μ := by
  let u := (closedBall o R).indicator g
  have hi : Integrable u μ := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hg.integrableOn_compact (isCompact_closedBall _ _))
  have hu : Integrable (fun t => k t • u (x-t)) μ :=
    hc.convolutionExists_left (lsmul ℝ ℝ) hk hi.locallyIntegrable x
  apply hu.congr
  filter_upwards with t
  by_cases ht : k t = 0
  · simp [ht]
  · rw [show u (x-t) = g (x-t) from indicator_of_mem (jet_shift_mem small hx (supp ht)) g]

set_option backward.isDefEq.respectTransparency false in
/-- The zeroth component retains its own bound, independently of the
sizes of the first and second derivatives. -/
theorem jet_average_value (hg : ContinuousOn g (closedBall o R))
    (hk : Continuous k) (hc : HasCompactSupport k)
    (supp : Function.support k ⊆ ball (0:E) σ) (pos : ∀ t, 0 ≤ k t)
    (mass : (∫ t, k t ∂μ) = 1) (small : s + σ ≤ R)
    (bound : ∀ y ∈ closedBall o R, ‖(g y).1‖ ≤ U) (hx : x ∈ closedBall o s) :
    ‖(∫ t, k t • g (x-t) ∂μ).1‖ ≤ U := by
  have hi := jet_average_integrable μ (V:=FullJet) (g:=g) hg hk hc supp small hx
  have ki : Integrable k μ := hk.integrable_of_hasCompactSupport hc
  let L : FullJet →L[ℝ] E := ContinuousLinearMap.fst ℝ _ _
  change ‖L (∫ t, k t • g (x-t) ∂μ)‖ ≤ U
  have comm := ContinuousLinearMap.integral_comp_comm (𝕜:=ℝ) (E:=FullJet) (Fₗ:=E) L hi
  rw [← comm]
  refine (norm_integral_le_of_norm_le (ki.mul_const U) ?_).trans_eq ?_
  · filter_upwards with t
    rw [map_smul,norm_smul,Real.norm_of_nonneg (pos t)]
    by_cases ht : k t = 0
    · simp [ht]
    exact mul_le_mul_of_nonneg_left (bound _ (jet_shift_mem small hx (supp ht))) (pos t)
  · rw [integral_mul_const,mass,one_mul]

/-- Full-jet error controlled by the original Hölder modulus at the
support radius. -/
theorem jet_average_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {g : E → V} (hg : ContinuousOn g (closedBall o R))
    (hk : Continuous k) (hc : HasCompactSupport k)
    (supp : Function.support k ⊆ ball (0:E) σ) (pos : ∀ t, 0 ≤ k t)
    (mass : (∫ t, k t ∂μ) = 1) (small : s + σ ≤ R) (hs : 0 < σ)
    (ha : 0 < α) (hm : 0 ≤ M)
    (osc : ∀ y ∈ closedBall o R, ∀ z ∈ closedBall o R, dist (g y) (g z) ≤ M * dist y z ^ α)
    (hx : x ∈ closedBall o s) :
    ‖(∫ t, k t • g (x-t) ∂μ) - g x‖ ≤ M * σ ^ α := by
  have hi := jet_average_integrable μ hg hk hc supp small hx
  have ki : Integrable k μ := hk.integrable_of_hasCompactSupport hc
  have gx : (∫ t, k t • g x ∂μ) = g x := by rw [integral_smul_const,mass,one_smul]
  rw [← gx,← integral_sub hi (ki.smul_const (g x))]
  refine (norm_integral_le_of_norm_le (ki.mul_const (M * σ ^ α)) ?_).trans_eq ?_
  · filter_upwards with t
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (pos t)]
    by_cases ht : k t = 0
    · simp [ht]
    have tx : dist (x-t) x ≤ σ := by simpa using (mem_ball.mp (supp ht)).le
    have hxr : x ∈ closedBall o R :=
      closedBall_subset_closedBall ((le_add_of_nonneg_right hs.le).trans small) hx
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      ((osc _ (jet_shift_mem small hx (supp ht)) _ hxr).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg tx ha.le) hm)) (pos t)
  · rw [integral_mul_const,mass,one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Version matching the norm estimate for the classical jet. -/
theorem jet_average_error_norm (hg : ContinuousOn g (closedBall o R))
    (hk : Continuous k) (hc : HasCompactSupport k)
    (supp : Function.support k ⊆ ball (0:E) σ) (pos : ∀ t, 0 ≤ k t)
    (mass : (∫ t, k t ∂μ) = 1) (small : s + σ ≤ R) (hs : 0 < σ)
    (ha : 0 < α) (hm : 0 ≤ M)
    (osc : ∀ y ∈ closedBall o R, ∀ z ∈ closedBall o R, ‖g y - g z‖ ≤ M * dist y z ^ α)
    (hx : x ∈ closedBall o s) :
    ‖(∫ t, k t • g (x-t) ∂μ) - g x‖ ≤ M * σ ^ α := by
  refine jet_average_error μ (V:=FullJet) (g:=g) hg hk hc supp pos mass small hs ha hm ?_ hx
  intro y hy z hz
  rw [dist_eq_norm]
  exact osc y hy z hz

end Ricci5.Kummer.Schauder.SecondOrder

