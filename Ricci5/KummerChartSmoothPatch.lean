import Ricci5.KummerChartFourierInversion

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Convert chart representatives to genuine smooth covectors on open
neighborhoods, and transfer the exceptional sets to the global measure. -/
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


theorem AllOrdersNear.represent {w : ChartVector} {p : C2} {U : Set C2}
    (h : AllOrdersNear w p U) :
    ∃ (V : Set C2) (β : One C2 ℝ), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ContDiff ℝ ∞ β ∧
      ∀ᵐ x ∂windowHaar, x ∈ V → β x = jetCovector (valueAt w x) := by
  obtain ⟨V,v,op,mem,sub,eq,co,reg⟩ := h
  choose u su eu using fun j => chart_smooth_representative (co j).1 (fun n => reg n j)
  refine ⟨V,fun x => jetCovector (valueAt u x),op,mem,sub,?_,?_⟩
  · exact ContDiff.sum (s:=Finset.univ) fun j _ => (su j).smul contDiff_const
  · filter_upwards [eventually_all.mpr eu] with x hx
    intro xv
    exact congrArg jetCovector (funext fun j => (hx j).trans (eq j xv))

open Classical in
def chartRealize (i : ChartIndex) [Nonempty i.domain] (β : One C2 ℝ) : RealCovector :=
  fun y => if h : y ∈ i.chart.source then
    let F : SurfaceFrame y := ⟨i,(i.source_rep h).choose,(i.source_rep h).choose_spec⟩
    (β (i.chart y)).comp (realFrame F).toContinuousLinearMap
  else 0

theorem chartRealize_eval (i : ChartIndex) [Nonempty i.domain] (β : One C2 ℝ)
    {x : C2} (hx : x ∈ i.domain) : covChart (chartRealize i β) i x = β x := by
  let p : i.domain := ⟨x,hx⟩
  have hs := i.param_mem_source p
  have eq : (i.source_rep hs).choose = p :=
    i.param_embedding.injective (i.source_rep hs).choose_spec
  have fr : (⟨i,(i.source_rep hs).choose,(i.source_rep hs).choose_spec⟩ :
      SurfaceFrame (i.param p)) = i.atParam p := by
    generalize_proofs h
    simp [eq,ChartIndex.atParam]
  apply ContinuousLinearMap.ext
  intro v
  change covChart (chartRealize i β) (i.atParam p).index (i.atParam p).parameter.val v = _
  rw [covChart_eval]
  simp only [chartRealize,dite_eq_left hs,fr,i.chart_param,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
  rfl

def ChartSmoothAtPoint (a : RealCovector) (y : Resolved) : Prop :=
  ∀ F : SurfaceFrame y, ContDiffAt ℝ ∞ (covChart a F.index) F.parameter.val

theorem chartRealize_smooth (i : ChartIndex) [Nonempty i.domain] {β : One C2 ℝ}
    (hs : ContDiff ℝ ∞ β) (y : Resolved) (hy : y ∈ i.chart.source) :
    ChartSmoothAtPoint (chartRealize i β) y := by
  obtain ⟨p,hp⟩ := i.source_rep hy
  let G : SurfaceFrame y := ⟨i,p,hp⟩
  have loc : ContDiffAt ℝ ∞ (covChart (chartRealize i β) G.index) G.parameter.val := by
    apply hs.contDiffAt.congr_of_eventuallyEq
    filter_upwards [i.domain_open.mem_nhds p.property] with x hx
    exact chartRealize_eval i β hx
  intro F
  apply ContDiffAt.congr_of_eventuallyEq _ (covChart_pull _ F G)
  apply pullOne_smoothAt (((chart_change_hol F G).restrict_scalars ℝ).of_le le_top)
  rwa [transition_value]

theorem covChart_eq_point {a b : RealCovector} {y : Resolved} (F : SurfaceFrame y)
    (e : covChart a F.index F.parameter.val = covChart b F.index F.parameter.val) : a y = b y := by
  apply ContinuousLinearMap.ext
  intro v
  have q := congrArg (fun T : ChartDual => T (realFrame F v)) e
  simpa only [covChart_eval,ContinuousLinearEquiv.symm_apply_apply] using q

theorem covChart_ae_transfer {a b : RealCovector} (i : ChartIndex) [Nonempty i.domain]
    {V : Set C2} (e : ∀ᵐ x ∂windowHaar, x ∈ V → covChart a i x = covChart b i x) :
    ∀ᵐ y ∂flatMeasure, y ∈ i.chart.source ∩ i.chart ⁻¹' V → a y = b y := by
  obtain ⟨N,sub,ms,z⟩ := exists_measurable_superset_of_null (ae_iff.mp e)
  have zero : flatMeasure (i.chart.symm '' (N ∩ i.chart.target)) = 0 := by
    rw [flat_chart_measure i (ms.inter i.chart.open_target.measurableSet) inter_subset_right,
      measure_mono_null inter_subset_left z,mul_zero]
  apply ae_iff.mpr
  apply measure_mono_null _ zero
  intro y hy
  change ¬(y ∈ i.chart.source ∩ i.chart ⁻¹' V → a y = b y) at hy
  obtain ⟨⟨src,mem⟩,ne⟩ := Classical.not_imp.mp hy
  obtain ⟨p,hp⟩ := i.source_rep src
  let F : SurfaceFrame y := ⟨i,p,hp⟩
  refine ⟨i.chart y,⟨sub ?_,i.chart.map_source src⟩,i.chart.left_inv src⟩
  intro hx
  apply ne
  apply covChart_eq_point F
  rw [←F.value]
  exact hx mem

theorem LocalChartAllOrders.smooth_patches {M : IndependentMarking} {a : RealCovector}
    (h : M.LocalChartAllOrders a) (y : Resolved) :
    ∃ (U : Set Resolved) (b : RealCovector), IsOpen U ∧ y ∈ U ∧
      (∀ z ∈ U, ChartSmoothAtPoint b z) ∧ ∀ᵐ z ∂flatMeasure, z ∈ U → b z = a z := by
  let F := M.atlas.frame y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  obtain ⟨V,β,op,mem,sub,sm,e⟩ := (h y).represent
  refine ⟨F.chart.source ∩ F.chart ⁻¹' V,chartRealize F.index β,
    F.chart.isOpen_inter_preimage op,⟨F.in_source,?_⟩,
    fun z hz => chartRealize_smooth _ sm z hz.1,?_⟩
  · change F.chart y ∈ V
    rw [F.value]
    exact mem
  apply covChart_ae_transfer F.index
  filter_upwards [e] with x hx
  intro xv
  have xd : x ∈ F.index.domain := F.index.chart_target ▸ (sub xv).1
  rw [chartRealize_eval _ _ xd,hx xv]
  exact jetCovector_reconstruct _

end Ricci5.Kummer.Forms.IndependentMarking
