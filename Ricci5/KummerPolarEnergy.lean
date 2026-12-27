import Ricci5.KummerPolarRow

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Disjointness charges each point at most once. Only a local unweighted comparison remains for the energy step. -/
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


open Ricci5.EguchiHanson EHBolt

variable {M : IndependentMarking} {β : SmoothPotentialTriple} {p : Labels} {s : Tip → Bool}

theorem patch_energy_sum (h : M.Realizes p s) (β : SmoothPotentialTriple) {A : ℝ} (ha : 0 < A) :
    (∑ b, ∑ j, ∫ y in corePatch b (M.tip b).scale.S, M.weightedRow β A j y ∂flatMeasure)
      ≤ M.weightedTotal A β := by
  let U := fun b => corePatch b (M.tip b).scale.S
  let F := fun y => ∑ j, M.weightedRow β A j y
  have ms (b) : MeasurableSet (U b) := patch_meas b _
  have hi : Integrable F flatMeasure := integrable_finsetSum _ (fun j _ => row_int h ha β j)
  have eq : M.weightedTotal A β = ∫ y, F y ∂flatMeasure := by
    simp only [weightedTotal,tripleEnergy,F,weightedRow,Finset.mul_sum]
  have e (b : Tip) : (∑ j, ∫ y in U b, M.weightedRow β A j y ∂flatMeasure) =
      ∫ y, (U b).indicator F y ∂flatMeasure := by
    rw [integral_indicator (ms b)]
    exact (integral_finsetSum _ (fun j _ => (row_int h ha β j).restrict)).symm
  change (∑ b, ∑ j, ∫ y in U b, M.weightedRow β A j y ∂flatMeasure) ≤ _
  simp_rw [e]
  rw [eq,← integral_finsetSum _ (fun b _ => hi.indicator (ms b))]
  apply integral_mono (integrable_finsetSum _ (fun b _ => hi.indicator (ms b))) hi
  intro y
  change (∑ i, (U i).indicator F y) ≤ F y
  by_cases hy : ∃ b, y ∈ U b
  · obtain ⟨b,hb⟩ := hy
    rw [Finset.sum_eq_single b,indicator_of_mem hb]
    · intro c _ ne
      exact indicator_of_notMem (fun hc => ne (patch_separate hc hb)) _
    · simp
  · push Not at hy
    simp only [indicator_of_notMem (hy _),Finset.sum_const_zero]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (criticalWeight_pos ha y).le
      (M.exactEnergy_nonneg h (β.val j) y)

theorem cost_global (h : M.Realizes p s) (loc : M.LocalTangential β) {A : ℝ} (ha : 0 < A) :
    Integrable (M.capCost β A) M.radialSum ∧
    (∫ i, M.capCost β A i ∂M.radialSum) ≤ M.weightedTotal A β := by
  let f := M.regularRadii.indicator (M.capCost β A)
  have hm : Measurable f := by
    apply measurable_from_prod_countable_right
    rintro ⟨b,j⟩
    change Measurable (fun r => M.regularRadii.indicator (M.capCost β A) ((b,j),r))
    rw [funext (cost_slice M β A b j)]
    exact ((measured_cost (M.tip b).scale b (β.property j) A).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict Link.box)).measurable
  have hi : Integrable f (Measure.count.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,Integrable.of_finite⟩
    exact Eventually.of_forall (fun i => (cost_one_patch h loc ha i.1 i.2).1)
  refine ⟨(integrable_indicator_iff M.radii_measurable).mp hi,?_⟩
  unfold radialSum
  rw [← integral_indicator M.radii_measurable,integral_prod f hi,integral_count,Fintype.sum_prod_type]
  refine le_trans ?_ (patch_energy_sum h β ha)
  exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => (cost_one_patch h loc ha b j).2

theorem local_euler_tests (h : M.Realizes p s) (loc : M.LocalTangential β) {A : ℝ} (ha : 0 < A)
    (ang : ∀ᵐ i ∂M.radialSum, linkAdmissible (M.tipPull β i)) :
    M.EulerEnergyTests β A :=
  ⟨ang,(cost_global h loc ha).1,(cost_global h loc ha).2⟩

end Ricci5.Kummer.Forms.IndependentMarking
