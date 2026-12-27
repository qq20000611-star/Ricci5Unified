import Ricci5.KummerOrbitAtlas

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



def peakValue (M : IndependentMarking) (a : ℝ) (β : SmoothPotentialTriple) (y : Resolved) :=
  (physicalWeight a y)^2 * M.negativeTotal β y

/-- Only tested at a global maximum that exceeds the budget. -/
def PeakMean (M : IndependentMarking) (a K δ : ℝ) (s : Finset Resolved)
    (β : SmoothPotentialTriple) : Prop :=
  ∀ y, (∀ z, M.peakValue a β z ≤ M.peakValue a β y) →
    (K*errorSize a)^2/2 < M.peakValue a β y →
    ∃ x ∈ s, y ∈ (boxFrame x).chart.source ∧
      physicalBox x y a δ ⊆ (boxFrame x).chart.target ∧
      let U := (boxFrame x).chart.symm '' physicalBox x y a δ
      flatMeasure.real U * (criticalWeight a y * M.negativeTotal β y) ≤
        2 * ∫ z in U, criticalWeight a z * M.negativeTotal β z ∂flatMeasure

def PeakOrbit (M : IndependentMarking) (T : SmoothPotentialTriple → SmoothPotentialTriple)
    (a K δ : ℝ) (s : Finset Resolved) : Prop :=
  ∀ n : ℕ, (∀ k ≤ n, M.WeightedEnergyBall a K (T^[k] originTriple)) →
    M.PeakMean a K δ s (T^[n+1] originTriple)

def CoversBoxes (s : Finset Resolved) (δ : ℝ) : Prop :=
  ∀ y, ∃ x ∈ s, y ∈ (boxFrame x).chart.source ∧ ∀ a ∈ Ioc (0:ℝ) 1,
    physicalBox x y a δ ⊆ (boxFrame x).chart.target

/-- A one-sided estimate on one suitable chart is sufficient. -/
theorem peakMean_of_drop {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {a K δ : ℝ} {S : Finset Resolved} {β : SmoothPotentialTriple}
    (h : M.Realizes p s) (ha : 0 < a) (ha1 : a ≤ 1) (hd : 0 < δ) (cov : CoversBoxes S δ)
    (drop : ∀ y, (∀ z, M.peakValue a β z ≤ M.peakValue a β y) →
      (K*errorSize a)^2/2 < M.peakValue a β y →
      ∀ x ∈ S, y ∈ (boxFrame x).chart.source →
      (∀ t ∈ Ioc (0:ℝ) 1, physicalBox x y t δ ⊆ (boxFrame x).chart.target) →
      ∀ z ∈ (boxFrame x).chart.symm '' physicalBox x y a δ,
        (radiusAt a y)^4 * (criticalWeight a y * M.negativeTotal β y -
          criticalWeight a z * M.negativeTotal β z) ≤ (K*errorSize a)^2/4) :
    M.PeakMean a K δ S β := by
  intro y mx high
  obtain ⟨x,hx,hy,good⟩ := cov y
  have sub := good a ⟨ha,ha1⟩
  refine ⟨x,hx,hy,sub,?_⟩
  let f := fun z => criticalWeight a z * M.negativeTotal β z
  let U := (boxFrame x).chart.symm '' physicalBox x y a δ
  have le : ∀ z ∈ U, f y ≤ 2 * f z := by
    intro z hz
    apply le_of_mul_le_mul_left _ (pow_pos (ha.trans_le (radius_lower ha y)) 4)
    have dz := drop y mx high x hx hy good z hz
    rw [peakValue,←criticalWeight_scale ha y] at high
    unfold f
    linarith only [high,dz]
  have hi : Integrable f flatMeasure :=
    ((criticalWeight_cont ha).mul (M.negative_continuous h β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e := setIntegral_mono_on (integrable_const _).integrableOn (hi.const_mul 2).integrableOn
    (physical_volume ha hd sub).1 le
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at e
  exact e

theorem PeakMean.budget {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {a K δ : ℝ} {S : Finset Resolved} {β : SmoothPotentialTriple}
    (mean : M.PeakMean a K δ S β) (h : M.Realizes p s) (ha : 0 < a)
    (hd : 0 < δ)
    (bd : M.criticalNegative a β < boxMass δ*(K*errorSize a)^2/4) :
    M.NegativeBudget a K β := by
  intro w
  by_contra! bad
  have rc : Continuous (radiusAt a) :=
    (fourth_continuous a).rpow_const fun z => Or.inl (fourth_pos ha z).ne'
  have pc : Continuous (physicalWeight a) :=
    rc.rpow_const fun z => Or.inl (ha.trans_le (radius_lower ha z)).ne'
  have ct : Continuous (M.peakValue a β) := (pc.pow 2).mul (M.negative_continuous h β)
  obtain ⟨y,_,mx⟩ := isCompact_univ.exists_isMaxOn ⟨w,mem_univ _⟩ ct.continuousOn
  have high : (K*errorSize a)^2/2 < M.peakValue a β y := bad.trans_le (mx (mem_univ w))
  obtain ⟨x,_,_,sub,localMean⟩ := mean y (fun z => mx (mem_univ z)) high
  let U := (boxFrame x).chart.symm '' physicalBox x y a δ
  have vol := (physical_volume ha hd sub).2
  let f := fun z => criticalWeight a z * M.negativeTotal β z
  have nn (z) : 0 ≤ f z := mul_nonneg (criticalWeight_pos ha z).le
    (Finset.sum_nonneg fun j _ => (M.energy_signs h _ _).2)
  have hi : Integrable f flatMeasure :=
    ((criticalWeight_cont ha).mul (M.negative_continuous h β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have bp : 0 < boxMass δ := mul_pos (half_pos unitMass_pos) (pow_pos hd 4)
  have lo : boxMass δ * ((K*errorSize a)^2/2) < 2*M.criticalNegative a β := by
    calc
      _ < boxMass δ * M.peakValue a β y := mul_lt_mul_of_pos_left high bp
      _ = boxMass δ * (radiusAt a y)^4 * f y := by
        rw [peakValue,←criticalWeight_scale ha y]; unfold f;ring
      _ ≤ flatMeasure.real U * f y := mul_le_mul_of_nonneg_right vol (nn y)
      _ ≤ 2 * ∫ z in U, f z ∂flatMeasure := localMean
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (ae_of_all _ nn)) (by norm_num)
  linarith only [lo,bd]

end Ricci5.Kummer.Forms.IndependentMarking
