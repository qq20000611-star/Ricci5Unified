import Ricci5.KummerOrbitExceptionalJetTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

variable {V : ℕ → C2 → ChartTriple} {W : C2 → ChartTriple} {n : ℕ} {D : ℝ}

theorem orbit_limit_order (sm : ∀ k, ∀ x ∈ closedBall (0:C2) 1, ContDiffAt ℝ ∞ (V k) x)
    (bd : ∀ k, EnergyJets 1 (V k) n D)
    (cw : ContinuousOn W (ball (0:C2) (1/2)))
    (cv : TendstoLocallyUniformlyOn V W atTop (ball (0:C2) (1/2))) (j : Fin 3) :
    InteriorOrder n 0 (1/2) (rowField W j) := by
  intro r hr L
  obtain ⟨s,rs,st⟩ := exists_between hr.2
  let χ : ContDiffBump (0:C2) := ⟨r,s,hr.1,rs⟩
  let S := closedBall (0:C2) s
  have hk : IsCompact S := isCompact_closedBall _ _
  have sub : S ⊆ ball (0:C2) (1/2) := closedBall_subset_ball st
  have small : S ⊆ closedBall (0:C2) 1 := closedBall_subset_closedBall (by linarith)
  have sup : tsupport (χ : C2 → ℝ) ⊆ S := χ.tsupport_eq.subset
  let F := fun k => rowField (V k) j
  have sf (k) (x) (hx : x ∈ closedBall (0:C2) 1) : ContDiffAt ℝ ∞ (F k) x :=
    contDiffAt_pi.mp (sm k x hx) j
  have en (k) : UnitJets (F k) n D := fun l hs a => bd k l hs a j
  let f (x : C2) := L (χ x • W x j)
  have cs : HasCompactSupport f := by
    apply HasCompactSupport.intro hk
    intro x hx
    simp [f,image_eq_zero_of_notMem_tsupport (mt (@sup x) hx)]
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ S
    · exact L.continuous.continuousAt.comp
        (χ.continuous.continuousAt.smul
          ((continuous_apply j).continuousAt.comp (cw.continuousAt (isOpen_ball.mem_nhds (sub hx)))))
    · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [f,image_eq_zero_of_notMem_tsupport (mt (@sup y) hy)]
  refine ⟨f,?_,cs,fun x hx => by simp [f,χ.one_of_mem_closedBall hx,rowField]⟩
  apply (cut_test_order L sf en χ.contDiff (sup.trans small)).limit
    (cf.memLp_of_hasCompactSupport cs)
  intro φ hp cp
  have uni := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp cv S sub hk
  obtain ⟨C,bc⟩ := hk.exists_bound_of_continuousOn (cw.mono sub)
  let A := ‖L‖ * (|C|+1)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => A * ‖φ x‖)
  · filter_upwards with k
    have hc : Continuous ((χ : C2 → ℝ) • F k) :=
      (mixed_cut_regular [] χ.contDiff (sup.trans small) (sf k)).1.continuous
    exact ((L.continuous.comp hc).mul hp.continuous).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp uni 1 zero_lt_one] with k h
    filter_upwards with x
    change ‖L (χ x • V k x j) * φ x‖ ≤ A * ‖φ x‖
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (L.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
    by_cases hx : x ∈ S
    · rw [norm_smul]
      have b : ‖χ x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg χ.nonneg];exact χ.le_one
      apply (mul_le_of_le_one_left (norm_nonneg _) b).trans
      apply (norm_le_pi_norm (V k x) j).trans
      have a := h x hx
      rw [dist_comm,dist_eq_norm] at a
      exact (norm_le_norm_sub_add (V k x) (W x)).trans (by linarith [bc x hx,le_abs_self C])
    · rw [image_eq_zero_of_notMem_tsupport (mt (@sup x) hx),zero_smul,norm_zero]
      positivity
  · exact (hp.continuous.integrable_of_hasCompactSupport cp).norm.const_mul A
  · filter_upwards with x
    change Tendsto (fun k => L (χ x • V k x j) * φ x) atTop (𝓝 (L (χ x • W x j) * φ x))
    by_cases hx : x ∈ S
    · exact ((L.continuous.tendsto _).comp
        (tendsto_const_nhds.smul ((continuous_apply j).continuousAt.tendsto.comp
          (cv.tendsto_at (sub hx))))).mul tendsto_const_nhds
    · simp [image_eq_zero_of_notMem_tsupport (mt (@sup x) hx)]

theorem patchLimit_five {i : ChartIndex} [Nonempty i.domain] {o : C2} {r t D : ℝ}
    {u : ℕ → SmoothPotentialTriple} {M : IndependentMarking}
    (dom : closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t)
    (reg : ∀ k, SmoothWindow (chartTriple i o r t (u (k+1))) D)
    (cl : ClassicalPatch i o r t D u) (j : Fin 3) :
    ContDiffOn ℝ 5 (rowField (patchLimit i o r t u) j) (ball (0:C2) (1/2)) := by
  let V := fun k => chartTriple i o r t (u (k+1))
  have sm (k) (x) (hx : x ∈ closedBall (0:C2) 1) : ContDiffAt ℝ ∞ (V k) x :=
    chartTriple_smooth _ (i.chart_target ▸
      (dom (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hx)).1)
  have order := orbit_limit_order (n:=8) sm (fun k => (reg k).1) cl.1.continuousOn
    (cl.2.2 [] (by simp [Short]) (by simp)).1 j
  obtain ⟨G,hg,eq⟩ := InteriorOrder.representative (n:=5) order
  exact hg.congr (Measure.eqOn_open_of_ae_eq eq.symm isOpen_ball
    (contDiffOn_pi.mp cl.1 j).continuousOn hg.continuousOn)

theorem localTriple_five {i : ChartIndex} [Nonempty i.domain] {o : C2} {r t D : ℝ}
    {u : ℕ → SmoothPotentialTriple} {M : IndependentMarking}
    (dom : closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t)
    (reg : ∀ k, SmoothWindow (chartTriple i o r t (u (k+1))) D)
    (cl : ClassicalPatch i o r t D u) (A : Mat) (j : Fin 3) :
    ContDiffOn ℝ 5 (M.localTriple A u i o r t j) (ball (0:C2) (1/2)) := by
  let B := M.markedTest (axis (A j)) i
  let F := fun x => liftTwo r t (B (zoom o r t x))
  have bs : ContDiff ℝ ∞ B := (M.smooth_closed _ _).1
  have fs : ContDiff ℝ ∞ F := (liftTwo r t).contDiff.comp (bs.comp (zoom_smooth _ _ _))
  exact (fs.of_le (by simp : (5:WithTop ℕ∞) ≤ ∞)).contDiffOn.add
    (patchLimit_five dom reg cl j)

end Ricci5.Kummer.Forms.IndependentMarking
