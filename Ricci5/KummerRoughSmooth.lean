import Ricci5.KummerWindowSource
import Ricci5.KummerHodgeForcingLinear

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The three local lifts of a smooth one-form are smooth. Near a
change of preferred affine chart, freeze a valid chart on an open
neighbourhood and use the overlap identity there. -/
noncomputable section
open Set Filter Topology Function Metric
open scoped ENNReal
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness
namespace Physical

open EHMaximum.RealChart
open FlatHodge hiding OneForm
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
variable {u : OneForm}

theorem original_c2 (hu : SmoothInCharts u) (b : Tip) (i : Bool)
    (q : affineDomain) (j : I) :
    ContDiffAt ℝ 2 (fun x => CapBlowup.original u b i x j) (coord q.val) := by
  have h : coord.symm (coord q.val)∈affineDomain := by simpa using! q.property
  have rep := ((hu (.cap b i)) _ h).contDiffAt (affineDomain_open.mem_nhds h)
  have d := rep.comp (coord q.val) coord.symm.contDiff.contDiffAt
  have r := (cone_component_smooth j).contDiffAt.comp (coord q.val) d
  exact r.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))

theorem lifted_c2 (hu : SmoothInCharts u) (b : Tip)
    {x : E} (hx : x≠0) (hr : Hopf.mass x < coreRadius^2) (j : I) :
    ContDiffAt ℝ 2 (fun y => lifted u b y j) x := by
  obtain ⟨i,q,hl,he⟩ := lift_site hx hr
  have rad : flatNorm (coord.symm x) < coreRadius^2 := by
    rw [← mass_coord,ContinuousLinearEquiv.apply_symm_apply]
    exact hr
  have lc : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
  have d := (hu.lift b i hl rad).comp x coord.symm.contDiff.contDiffAt
  have r := (cone_component_smooth j).contDiffAt.comp x d
  refine (r.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun (lc.comp coord.symm.continuous) continuous_const).mem_nhds hl,
    (isOpen_lt (flatNorm_continuous.comp coord.symm.continuous) continuous_const).mem_nhds rad]
    with y hy yr
  have dom : encodeFlat i (coord.symm y) ∈ affineDomain := by
    change radiusSq _ < coreRadius^2
    rw [(encode_pullbacks i hy).1]
    exact yr
  have e := lifted_at u b i hy dom
  rw [ContinuousLinearEquiv.apply_symm_apply] at e
  exact congrFun e j

theorem cover_c2 (hu : SmoothInCharts u) {x : E} (hr : quotientPoint (wrap x)∈regular)
    (j : I) : ContDiffAt ℝ 2 (fun y => onCover u y j) x := by
  have ok : wrap x∉range halfPeriod := by
    rintro ⟨b,hb⟩
    exact hr ⟨b,congrArg quotientPoint hb⟩
  exact (cover_component_smooth hu j ok).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))

end Physical
end Ricci5.Kummer.Concentration
