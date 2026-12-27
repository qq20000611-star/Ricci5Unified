import Ricci5.KummerFirstOrderWeakMatrix

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The same chart, domain and coefficient matrix serve both the smooth
estimate and the distributional equation. -/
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

structure LocalSystemData (A : C2 → SystemMatrix) (w q : ChartVector)
    (U : Set C2) (K : ℝ) : Prop where
  op : IsOpen U
  positive : 0 < K
  coefficients : ∀ x ∈ U, ContDiffAt ℝ ∞ A x
  source : ∀ k x, x ∈ U → ContDiffAt ℝ ∞ (q k) x
  estimate : ChartEstimate A U K
  weak : MatrixWeakOn A w q U

theorem chartTestSource_smooth (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f)
    {u : Resolved → Period} (hu : SmoothRows u) (c : ℝ) (v : Period)
    (i : ChartIndex) [Nonempty i.domain] (k : Fin 4) (x : C2) (hx : x ∈ i.domain) :
    ContDiffAt ℝ ∞ (M.chartTestSource f u c v i k) x := by
  let F := i.atParam ⟨x,hx⟩
  have scalar : ScalarSmoothOnK3 (fun z => (f z - c) * M.volumeFactor z) :=
    (hf.sub contMDiff_const).mul (M.volumeFactor_smooth h)
  have row (j) : ScalarSmoothOnK3 (fun z => -(u - M.basisTerm v) z j) :=
    ((hu j).sub (M.basisTerm_smooth h v j)).neg
  cases k using Fin.cases with
  | zero => exact smooth_inCoordinates scalar F
  | succ j => exact smooth_inCoordinates (row j) F

theorem marked_local_system (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) {a : RealCovector}
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f)
    {u : Resolved → Period} (hu : SmoothRows u) {c : ℝ} {v : Period}
    (w : M.ChartSystem g a f u c v) (y : Resolved) :
    let F := M.atlas.frame y
    letI : Nonempty F.index.domain := ⟨F.parameter⟩
    ∃ (H : GaugeFrame) (U : Set C2) (K : ℝ),
      F.parameter.val ∈ U ∧ U ⊆ M.chartPatch F.index ∧
      LocalSystemData (M.firstOrderMatrix g H F.index) (chartComponents a F.index)
        (M.chartTestSource f u c v F.index) U K := by
  intro F
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  obtain ⟨H,U,K,op,ctr,sub,hk,cf,est⟩ := M.marked_chart_estimate h g y
  have dom (x) (hx : x ∈ U) : x ∈ F.index.domain := F.index.chart_target ▸ (sub hx).1
  exact ⟨H,U,K,ctr,sub,op,hk,
    fun x hx => (M.firstOrderMatrix_smooth h g H F.index).contDiffAt
      (F.index.domain_open.mem_nhds (dom x hx)),
    fun k x hx => M.chartTestSource_smooth h hf hu c v F.index k x (dom x hx),
    est,M.chart_to_matrix w F H sub cf⟩

theorem system_cutoff_exists {U : Set C2} {p : C2} (hu : U ∈ 𝓝 p) :
    ∃ χ : C2 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ᶠ x in 𝓝 p, χ x = 1 := by
  obtain ⟨r,hr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨χ,sm,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n:=(⊤ : ℕ∞))
    (show IsOpen (Metric.ball p r) from Metric.isOpen_ball)
    (show IsClosed (Metric.closedBall p (r/2)) from Metric.isClosed_closedBall)
    (Metric.closedBall_subset_ball (half_lt_self hr))
  have sub : tsupport χ ⊆ Metric.closedBall p r := by
    unfold tsupport
    rw [supp]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  refine ⟨χ,sm,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sub,
    sub.trans inc,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p (half_pos hr)] with x hx
  exact (one x).mp hx

end Ricci5.Kummer.Forms.IndependentMarking
