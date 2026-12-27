import Ricci5.KummerClassicalJet
import Ricci5.KummerHolderMollify

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On an interior ball, a single smooth convolution realizes the
mollifications of the value, gradient and Hessian simultaneously.
The input field is only assumed to be twice differentiable near the
larger closed ball. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped Convolution
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

private theorem fderiv_smul_convolution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    {k : E → ℝ} {u : E → F} (hk : LocallyIntegrable k μ)
    (hu : HasCompactSupport u) (du : ContDiff ℝ 1 u) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, μ] u) = k ⋆[lsmul ℝ ℝ, μ] (fderiv ℝ u) := by
  funext x
  rw [(hu.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hk du x).fderiv,
    convolution_def,convolution_def]
  apply integral_congr_ae
  filter_upwards with t
  apply ContinuousLinearMap.ext
  intro y
  rfl

private theorem jet_convolution {μ : Measure E} [μ.IsAddHaarMeasure]
    {k : E → ℝ} {u : E → E} (hk : HasCompactSupport k) (ck : Continuous k)
    (hu : HasCompactSupport u) (du : ContDiff ℝ 2 u) (x : E) :
    fullJet (k ⋆[lsmul ℝ ℝ, μ] u) x = ∫ t, k t • fullJet u (x-t) ∂μ := by
  have ik : LocallyIntegrable k μ := ck.locallyIntegrable
  have d : ContDiff ℝ 1 u := du.of_le (by norm_num)
  have d' : ContDiff ℝ 1 (fderiv ℝ u) := du.fderiv_right (by norm_num)
  have int {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
      (cg : Continuous g) : Integrable (fun t => k t • g (x-t)) μ :=
    hk.convolutionExists_left (lsmul ℝ ℝ) ck cg.locallyIntegrable x
  have a := int du.continuous
  have b := int d'.continuous
  have c := int (d'.continuous_fderiv one_ne_zero)
  unfold fullJet
  rw [fderiv_smul_convolution ik hu d,fderiv_smul_convolution ik (hu.fderiv ℝ) d']
  exact ((integral_pair a (b.prodMk c)).trans (congrArg (Prod.mk _) (integral_pair b c))).symm

private theorem zero_smul_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x y : F) :
    (0 : ℝ) • x = (0 : ℝ) • y := by rw [zero_smul,zero_smul]

/-- A cutoff preserves the field on an open ball containing the translates
that contribute to the convolution. Its support stays inside the region
where the field is twice continuously differentiable. -/
theorem OnBall.mollify_jet {v : E → E} {o : E} {R α B s σ : ℝ}
    (h : OnBall v o R α B) (hs : 0 < s) (hσ : 0 < σ) (hr : s + σ < R)
    (μ : Measure E) [μ.IsAddHaarMeasure] {k : E → ℝ}
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (supp : Function.support k ⊆ ball 0 σ) :
    ∃ w : E → E, ContDiff ℝ (⊤ : ℕ∞) w ∧
      ∀ x ∈ closedBall o s, fullJet w x = ∫ t, k t • fullJet v (x-t) ∂μ := by
  let b : ContDiffBump o := ⟨s+σ,R,add_pos hs hσ,hr⟩
  let u : E → E := (b : E → ℝ) • v
  have hu : HasCompactSupport u := b.hasCompactSupport.smul_right
  have du : ContDiff ℝ 2 u := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (b : E → ℝ)
    · rw [b.tsupport_eq] at hx
      exact (b.contDiff (n:=2)).contDiffAt.smul (h.reg x hx)
    · apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change b y = 0 at hy
      exact show b y • v y = 0 by rw [hy,zero_smul]
  have compact : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:E) σ) (supp.trans ball_subset_closedBall)
  refine ⟨k ⋆[lsmul ℝ ℝ, μ] u,compact.contDiff_convolution_left (lsmul ℝ ℝ)
    hk du.continuous.locallyIntegrable,?_⟩
  intro x hx
  rw [jet_convolution compact hk.continuous hu du]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : k t = 0
  · rw [ht]
    exact zero_smul_eq (fullJet u (x-t)) (fullJet v (x-t))
  have inside : x-t ∈ ball o (s+σ) := by
    have dt : dist (x-t) x < σ :=
      (show dist (x-t) x = dist t 0 by simp).trans_lt (mem_ball.mp (supp ht))
    exact mem_ball.mpr ((dist_triangle (x-t) x o).trans_lt
      ((add_lt_add_of_lt_of_le dt (mem_closedBall.mp hx)).trans_eq (add_comm _ _)))
  have eq : u =ᶠ[𝓝 (x-t)] v := by
    filter_upwards [isOpen_ball.mem_nhds inside] with z hz
    exact show b z • v z = v z by rw [b.one_of_mem_closedBall (ball_subset_closedBall hz),one_smul]
  unfold fullJet
  rw [eq.eq_of_nhds,eq.fderiv_eq,eq.fderiv.fderiv_eq]

end Ricci5.Kummer.Schauder.SecondOrder
