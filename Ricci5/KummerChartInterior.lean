import Ricci5.KummerChartBootstrap

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Interior regularity at every Sobolev order. The quantifier over cutoffs
is inside the induction, so the final extension and patch are independent of n. -/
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


theorem CompactMatrixSystem.interior_order {A : C2 → SystemMatrix} {w q : ChartVector}
    {V U : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    (src : ∀ k x, x ∈ U → ContDiffAt ℝ ∞ (q k) x) (n : ℕ)
    {χ : C2 → ℝ} (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (ht : tsupport χ ⊆ U) :
    ∀ j, ChartOrder n (cutVector χ w j) := by
  induction n generalizing χ with
  | zero => exact fun j => ((h.recut hs hc).unknown j).1
  | succ n ih =>
    apply (h.recut hs hc).gain_order n
    intro k
    have sq : ContDiff ℝ ∞ (χ * q k) := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact hs.contDiffAt.mul (src k x (ht hx))
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change χ y = 0 at hy
      simp [hy]
    let b (d : JetIndex) := (fun y => -(A y k d)) * jetKernelDir χ (tangentBasis d.1)
    have low (d : JetIndex) : ChartOrder n (b d * w d.2) := by
      have sb : ContDiff ℝ ∞ (b d) :=
        (h.smooth_entry k d).neg.mul (chartDir_smooth hs _)
      have sub : tsupport (b d) ⊆ tsupport χ := by
        apply closure_minimal _ (isClosed_tsupport _)
        intro x hx
        by_contra no
        apply hx
        simp [b,jetKernelDir,fderiv_of_notMem_tsupport ℝ no]
      exact ih sb (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) sub)
        (sub.trans ht) d.2
    have eq : cutTestSource A χ w q k =
        (χ * q k) + (fun x => ∑ d, (b d * w d.2) x) := by
      funext x
      simp only [cutTestSource,Pi.add_apply,Pi.mul_apply,sub_eq_add_neg]
      congr 1
      unfold matrixTest jetAction
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro d _
      simp only [b,pureJet,valueAt,jetKernelDir,Pi.mul_apply]
      ring
    rw [eq]
    exact (chartOrder_smooth sq hc.mul_right n).add
      (chartOrder_sum (f:=fun d => b d * w d.2) low)

def AllOrdersNear (w : ChartVector) (p : C2) (U : Set C2) : Prop :=
  ∃ (V : Set C2) (v : ChartVector), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
    (∀ j, EqOn (v j) (w j) V) ∧
    (∀ j, HasCompactSupport (v j) ∧ tsupport (v j) ⊆ U) ∧
    ∀ n : ℕ, ∀ j, ChartOrder n (v j)

theorem LocalSystemData.interior_all_orders {A : C2 → SystemMatrix}
    {w q : ChartVector} {U : Set C2} {K : ℝ} (h : LocalSystemData A w q U K)
    {p : C2} (hp : p ∈ U) : AllOrdersNear w p U := by
  obtain ⟨B,v,r,W,ctr,sub,_,sys,near⟩ := h.localize hp
  obtain ⟨O,inc,op,mem⟩ := mem_nhds_iff.mp (inter_mem (sys.op.mem_nhds ctr) near)
  have ou : O ⊆ U := fun x hx => sub (inc hx).1
  have src (k) (x) (hx : x ∈ O) : ContDiffAt ℝ ∞ (r k) x := by
    apply (h.source k x (ou hx)).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds hx] with z hz
    exact (inc hz).2.2 k
  obtain ⟨χ,hs,hc,ht,one⟩ := system_cutoff_exists (op.mem_nhds mem)
  obtain ⟨V,iv,ov,pv⟩ := mem_nhds_iff.mp (inter_mem (op.mem_nhds mem) one)
  refine ⟨V,cutVector χ v,ov,pv,fun x hx => ou (iv hx).1,?_,?_,
    fun n => sys.interior_order src n hs hc ht⟩
  · intro j x hx
    rw [cutVector,show χ x = 1 from (iv hx).2,one_mul]
    exact (inc (iv hx).1).2.1 j
  · intro j
    have b : tsupport (cutVector χ v j) ⊆ tsupport χ :=
      tsupport_mul_subset_left (f:=χ) (g:=v j)
    exact ⟨hc.isCompact.of_isClosed_subset (isClosed_tsupport _) b,b.trans (ht.trans ou)⟩

def LocalChartAllOrders (M : IndependentMarking) (a : RealCovector) : Prop :=
  ∀ y, let F := M.atlas.frame y
       letI : Nonempty F.index.domain := ⟨F.parameter⟩
       AllOrdersNear (chartComponents a F.index) F.parameter.val (M.chartPatch F.index)

theorem chart_system_all_orders (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) {a : RealCovector}
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f)
    {u : Resolved → Period} (hu : SmoothRows u) {c : ℝ} {v : Period}
    (w : M.ChartSystem g a f u c v) : M.LocalChartAllOrders a := by
  intro y F
  obtain ⟨H,U,K,ctr,sub,data⟩ := M.marked_local_system h g hf hu w y
  obtain ⟨V,b,op,mem,inc,eq,co,all⟩ := data.interior_all_orders ctr
  exact ⟨V,b,op,mem,inc.trans sub,eq,fun j => ⟨(co j).1,(co j).2.trans sub⟩,all⟩

end Ricci5.Kummer.Forms.IndependentMarking
