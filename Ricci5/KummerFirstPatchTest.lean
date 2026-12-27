import Ricci5.KummerFirstPatchEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A first-step criterion using only inner flux and local oscillation at every scale. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool} {R K L : ℝ}
    {β : SmoothPotentialTriple}

/-- The flux test is imposed only on the inner side of the gluing radius.
The exterior test only needs enough volume and one-sided oscillation. -/
def FirstPatchTest (M : IndependentMarking) (R K L : ℝ) (β : SmoothPotentialTriple) : Prop :=
  let a := R^8
  let E := (K*errorSize a)^2
  ∀ y, ∃ f : Resolved → ℝ, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f ∧ (∀ z, f z ∈ Icc (0:ℝ) 1) ∧
    let m := ∫ z, f z ∂flatMeasure
    let w := (physicalWeight a y)^2
    0 < m ∧
    (∀ z, 0 < f z → w * M.negativeTotal β y ≤ w * M.negativeTotal β z + E/32) ∧
    (R ≤ radiusAt a y → L * (radiusAt a y)^4 ≤ m*K^2/8) ∧
    (radiusAt a y < R → (∀ z, 0 < f z → w ≤ 2*(physicalWeight a z)^2) ∧
      w * (∫ z, M.tripleFlux f β z ∂flatMeasure) ≤ m * E/32)

theorem test_average {f G : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    (bounds : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (ig : Integrable (fun z => f z * G z) flatMeasure) {u w : ℝ}
    (bd : ∀ z, 0 < f z → u ≤ w*G z) :
    (∫ z, f z ∂flatMeasure) * u ≤ w * (∫ z, f z * G z ∂flatMeasure) := by
  rw [←integral_mul_const,←integral_const_mul]
  apply integral_mono ((hf.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mul_const _) (ig.const_mul _)
  intro z
  rcases (bounds z).1.eq_or_lt with e|e
  · simp [←e]
  change f z * u ≤ w * (f z * G z)
  rw [mul_left_comm w]
  exact mul_le_mul_of_nonneg_left (bd z e) e.le

theorem FirstPatchTest.bound (test : M.FirstPatchTest R K L β)
    (h : M.Realizes p s) (hr : 0 < R) (hl : 0 ≤ L)
    (base : M.energyGap β originTriple ≤ L*R^60)
    (pos : ∀ y, (physicalWeight (R^8) y)^2 * M.positiveTotal β y ≤
      9/128*(K*errorSize (R^8))^2) (y : Resolved) :
    (physicalWeight (R^8) y)^2 * M.negativeTotal β y ≤ 13/64*(K*errorSize (R^8))^2 := by
  obtain ⟨f,hf,bounds,mp,osc,out,inside⟩ := test y
  let w := (physicalWeight (R^8) y)^2
  let E := (K*errorSize (R^8))^2
  let m := ∫ z, f z ∂flatMeasure
  have nn : 0 ≤ m * E := mul_nonneg mp.le (sq_nonneg _)
  obtain ⟨ig,le⟩ := M.test_negative_le h β hf bounds
  have low : m * (w*M.negativeTotal β y - E/32) ≤
      w * (∫ z, f z * M.negativeTotal β z ∂flatMeasure) :=
    test_average hf bounds ig fun z hz => sub_le_iff_le_add.mpr (osc z hz)
  change w * M.negativeTotal β y ≤ 13/64*E
  apply le_of_mul_le_mul_left _ (show 0 < m from mp)
  rcases le_or_gt R (radiusAt (R^8) y) with hy|hy
  · have bd : w * (∫ z, f z * M.negativeTotal β z ∂flatMeasure) ≤ m*E/8 := by
      apply (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans
      apply (M.outer_scale_energy hr hl base y hy).trans
      apply (mul_le_mul_of_nonneg_right (out hy) (sq_nonneg _)).trans
      unfold m E
      exact le_of_eq (by ring)
    linarith only [nn,low,bd]
  obtain ⟨comp,flux⟩ := inside hy
  change w * (∫ z, M.tripleFlux f β z ∂flatMeasure) ≤ m*E/32 at flux
  have ip : Integrable (fun z => f z * M.positiveTotal β z) flatMeasure := by
    have ct : Continuous (M.positiveTotal β) :=
      continuous_finsetSum _ fun i _ => M.positiveEnergy_continuous h (β.property i)
    exact (hf.continuous.mul ct).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have up : m * (-(9/64*E)) ≤ (-w) * (∫ z, f z * M.positiveTotal β z ∂flatMeasure) := by
    apply test_average hf bounds ip
    intro z hz
    have pp : 0 ≤ M.positiveTotal β z := Finset.sum_nonneg fun i _ => (M.energy_signs h _ _).1
    have c : w ≤ 2*(physicalWeight (R^8) z)^2 := comp z hz
    unfold E
    linarith only [mul_le_mul_of_nonneg_right c pp,pos z]
  rw [M.local_balance h hf β] at low
  linarith only [up,low,flux]

end Ricci5.Kummer.Forms.IndependentMarking
