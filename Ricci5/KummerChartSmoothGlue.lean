import Ricci5.KummerChartSmoothPatch

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Uniqueness and gluing of the local representatives. Chart changes are
handled by the actual pullback of one-forms. -/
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


theorem covChart_congr_point {a b : RealCovector} {y : Resolved} (F : SurfaceFrame y)
    (e : a y = b y) : covChart a F.index F.parameter.val = covChart b F.index F.parameter.val := by
  apply ContinuousLinearMap.ext
  intro v
  rw [covChart_eval,covChart_eval,e]

theorem covChart_congr_near {a b : RealCovector} {y : Resolved} (F : SurfaceFrame y)
    (e : ∀ᶠ z in 𝓝 y, a z = b z) :
    covChart a F.index =ᶠ[𝓝 F.parameter.val] covChart b F.index := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have c : Tendsto F.chart.symm (𝓝 F.parameter.val) (𝓝 y) := by
    simpa only [frame_inverse_parameter] using
      (F.chart.symm.continuousAt (frame_parameter_mem_target F)).tendsto
  filter_upwards [F.index.domain_open.mem_nhds F.parameter.property,c.eventually e] with x hx he
  let p : F.index.domain := ⟨x,hx⟩
  apply covChart_congr_point (F.index.atParam p)
  have q : F.chart.symm x = F.index.param p := F.index.chart_symm_param p
  rw [q] at he
  exact he

theorem ChartSmoothAtPoint.unique {a b : RealCovector} {y : Resolved} (F : SurfaceFrame y)
    (ha : ChartSmoothAtPoint a y) (hb : ChartSmoothAtPoint b y)
    {U : Set Resolved} (hy : U ∈ 𝓝 y) (e : ∀ᵐ z ∂flatMeasure, z ∈ U → a z = b z) :
    a y = b y := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let f (c : RealCovector) : Resolved → ChartDual := fun z => covChart c F.index (F.chart z)
  have cf (c) (h : ChartSmoothAtPoint c y) : ContinuousAt (f c) y := by
    have h' : ContinuousAt (covChart c F.index) (F.chart y) := by
      rw [F.value]
      exact (h F).continuousAt
    exact h'.comp (F.chart.continuousAt F.in_source)
  have eq : f a y = f b y := by
    by_contra ne
    have bad : {z | ¬(z ∈ U → a z = b z)} ∈ 𝓝 y := by
      filter_upwards [hy,F.chart.open_source.mem_nhds F.in_source,
        ((cf a ha).sub (cf b hb)).eventually_ne (sub_ne_zero.mpr ne)] with z hz hs hn
      intro he
      apply hn
      apply sub_eq_zero.mpr
      obtain ⟨p,hp⟩ := F.index.source_rep hs
      let G : SurfaceFrame z := ⟨F.index,p,hp⟩
      have val : F.chart z = p.val := G.value
      unfold f
      rw [val]
      exact covChart_congr_point G (he hz)
    exact (Measure.measure_pos_of_mem_nhds flatMeasure bad).ne' (ae_iff.mp e)
  unfold f at eq
  rw [F.value] at eq
  exact covChart_eq_point F eq

theorem LocalChartAllOrders.global_representative {M : IndependentMarking} {a : RealCovector}
    (h : M.LocalChartAllOrders a) :
    ∃ b : RealCovector, SmoothCovector b ∧ (∀ᵐ z ∂flatMeasure, b z = a z) ∧
      ∀ c : RealCovector, SmoothCovector c → (∀ᵐ z ∂flatMeasure, c z = a z) → c = b := by
  choose U β op mem sm eq using h.smooth_patches
  let b : RealCovector := fun y => β y y
  have agree (y z) (hz : z ∈ U y) : b z = β y z := by
    apply ChartSmoothAtPoint.unique (M.atlas.frame z) (sm z z (mem z)) (sm y z hz)
      (inter_mem ((op z).mem_nhds (mem z)) ((op y).mem_nhds hz))
    filter_upwards [eq z,eq y] with x hx hy
    exact fun hx' => (hx hx'.1).trans (hy hx'.2).symm
  have sb : SmoothCovector b := by
    intro y F
    have eg : ∀ᶠ z in 𝓝 y, b z = β y z := by
      filter_upwards [(op y).mem_nhds (mem y)] with z hz
      exact agree y z hz
    exact (sm y y (mem y) F).congr_of_eventuallyEq (covChart_congr_near F eg)
  have eb : ∀ᵐ z ∂flatMeasure, b z = a z := by
    have cover : (univ : Set Resolved) ⊆ ⋃ y, U y := fun y _ => mem_iUnion.mpr ⟨y,mem y⟩
    obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U op cover
    have all : ∀ᵐ z ∂flatMeasure, ∀ y ∈ s, z ∈ U y → β y z = a z :=
      (eventually_all_finset s).mpr fun y _ => eq y
    filter_upwards [all] with z hz
    obtain ⟨y,hy,zy⟩ := mem_iUnion₂.mp (sub (mem_univ z))
    exact (agree y z zy).trans (hz y hy zy)
  refine ⟨b,sb,eb,?_⟩
  intro c sc ec
  funext y
  apply ChartSmoothAtPoint.unique (M.atlas.frame y) (fun F => sc F) (fun F => sb F)
    (show (univ : Set Resolved) ∈ 𝓝 y from univ_mem)
  filter_upwards [ec,eb] with z hz he
  exact fun _ => hz.trans he.symm

end Ricci5.Kummer.Forms.IndependentMarking
