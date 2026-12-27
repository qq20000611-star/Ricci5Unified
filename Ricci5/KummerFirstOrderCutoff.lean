import Ricci5.KummerFirstOrderChartData

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Cutoff for the actual distributional divergence system. The new data and
the unknown are globally in L², and the weak equation holds for all tests. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

def cutVector (χ : C2 → ℝ) (w : ChartVector) : ChartVector :=
  fun j x => χ x * w j x

def cutTestSource (A : C2 → SystemMatrix) (χ : C2 → ℝ) (w q : ChartVector) : ChartVector :=
  fun k x => χ x * q k x - matrixTest A w χ k x

theorem matrixTest_mul (A : C2 → SystemMatrix) (w : ChartVector)
    {χ φ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ φ)
    (k : Fin 4) (x : C2) :
    matrixTest A w (χ*φ) k x =
      matrixTest A (cutVector χ w) φ k x + φ x * matrixTest A w χ k x := by
  unfold matrixTest jetAction
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [pureJet,valueAt,cutVector,fderiv_mul (hc.differentiable (by simp) x)
    (hf.differentiable (by simp) x),_root_.add_apply,smul_apply,smul_eq_mul]
  ring

theorem memLp_of_compact_restrict {K : Set C2} (hk : IsCompact K) {u : C2 → ℝ}
    (hu : MemLp u 2 (windowHaar.restrict K)) (off : ∀ x, x ∉ K → u x = 0) :
    MemLp u 2 windowHaar := by
  have h := (memLp_indicator_iff_restrict hk.measurableSet).mpr hu
  rwa [show K.indicator u = u by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx,off x hx]] at h

theorem compact_chart_memLp {K : Set C2} (hk : IsCompact K)
    {u : C2 → ℝ} (hu : ContinuousOn u K) (p : ENNReal) :
    MemLp u p (windowHaar.restrict K) := by
  have : IsFiniteMeasure (windowHaar.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuousOn hu
  exact MemLp.of_bound (hu.aestronglyMeasurable hk.measurableSet) B
    (ae_restrict_of_forall_mem hk.measurableSet hb)

theorem LocalSystemData.cut_L2 {A : C2 → SystemMatrix} {w q : ChartVector} {U : Set C2}
    {K : ℝ} (h : LocalSystemData A w q U K)
    {χ : C2 → ℝ} (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (ht : tsupport χ ⊆ U)
    (j : Fin 4) :
    MemLp (cutVector χ w j) 2 windowHaar ∧
    MemLp (matrixTest A w χ j) 2 windowHaar ∧
    MemLp (cutTestSource A χ w q j) 2 windowHaar := by
  let D := tsupport χ
  have hd : IsCompact D := hc
  have cw (i) := h.weak.1 i D hd ht
  have cχ := compact_chart_memLp hd hs.continuous.continuousOn ⊤
  have cq : ContinuousOn (q j) D :=
    fun x hx => (h.source j x (ht hx)).continuousAt.continuousWithinAt
  have b : MemLp (matrixTest A w χ j) 2 windowHaar := by
    apply memLp_of_compact_restrict hd _ (fun x hx => matrixTest_off A w j hx)
    let T (d : JetIndex) (x : C2) := A x j d * (fderiv ℝ χ x (tangentBasis d.1) * w d.2 x)
    change MemLp (fun x => ∑ d, T d x) 2 (windowHaar.restrict D)
    apply memLp_finsetSum (f:=T)
    intro d _
    have ca : ContinuousOn (fun x => A x j d) D := fun x hx =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp (h.coefficients x (ht hx)) j) d).continuousAt.continuousWithinAt
    have cd : Continuous (fun x => fderiv ℝ χ x (tangentBasis d.1)) :=
      (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    have ge : MemLp (fun x => fderiv ℝ χ x (tangentBasis d.1) * w d.2 x) 2
        (windowHaar.restrict D) :=
      (compact_chart_memLp hd cd.continuousOn ⊤).mul (cw d.2)
    exact (compact_chart_memLp hd ca ⊤).mul ge
  have z (v : ChartVector) (x) (hx : x ∉ D) : cutVector χ v j x = 0 := by
    rw [cutVector,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have a : MemLp (cutVector χ q j) 2 windowHaar :=
    memLp_of_compact_restrict hd (cχ.mul (compact_chart_memLp hd cq 2)) (z q)
  exact ⟨memLp_of_compact_restrict hd (cχ.mul (cw j)) (z w),b,a.sub b⟩

theorem LocalSystemData.cut_weak {A : C2 → SystemMatrix} {w q : ChartVector} {U : Set C2}
    {K : ℝ} (h : LocalSystemData A w q U K)
    {χ : C2 → ℝ} (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (ht : tsupport χ ⊆ U) :
    MatrixWeakOn A (cutVector χ w) (cutTestSource A χ w q) univ := by
  refine ⟨fun j _ _ _ => (h.cut_L2 hs hc ht j).1.restrict _,?_⟩
  intro k φ hp cp _
  obtain ⟨it,ir,eq⟩ := h.weak.2 k (χ*φ) (hs.mul hp) hc.mul_right (tsupport_mul_subset_left.trans ht)
  let B := fun x => φ x * matrixTest A w χ k x
  have ib : Integrable B windowHaar := by
    have ip : MemLp φ 2 windowHaar := hp.continuous.memLp_of_hasCompactSupport cp
    exact ip.integrable_mul (h.cut_L2 hs hc ht k).2.1
  have e : matrixTest A (cutVector χ w) φ k = matrixTest A w (χ*φ) k - B := by
    funext x
    simp only [Pi.sub_apply,matrixTest_mul A w hs hp,B,add_sub_cancel_right]
  have f : (fun x => φ x * cutTestSource A χ w q k x) = (fun x => (χ*φ) x * q k x) - B := by
    funext x
    simp only [cutTestSource,Pi.sub_apply,Pi.mul_apply,B]
    ring
  rw [e,f]
  exact ⟨it.sub ib,ir.sub ib,by rw [integral_sub' it ib,integral_sub' ir ib,eq]⟩

end Ricci5.Kummer.Forms.IndependentMarking
