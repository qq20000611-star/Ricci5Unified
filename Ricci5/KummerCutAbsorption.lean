import Ricci5.KummerCutPlane

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Improved Caccioppoli estimate from separate projections and the integrated null identity. -/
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


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {b : RealCovector} {f : Resolved → ℝ}

theorem cut_row_bound (M : IndependentMarking) (f : Resolved → ℝ)
    (b : RealCovector) (y : Resolved) :
    M.rowEnergy (cutCov f b) y ≤
      4*(f y*f y*M.rowEnergy b y) + (4/3)*M.cutCost f b y := by
  let u := M.pairedDerivative b y
  let v := M.pairedDerivative (cutCov f b) y
  have nn : 0 ≤ (v - (4*f y) • u) ⬝ᵥ (v - (4*f y) • u) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  change v ⬝ᵥ v ≤ 4*(f y*f y*(u ⬝ᵥ u)) + (4/3)*((v - f y • u) ⬝ᵥ (v - f y • u))
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul] at nn ⊢
  linarith only [nn]

theorem cut_plane_integral (h : M.Realizes p s)
    (he : ∀ y, |(M.wedgeDensity y).det-1| ≤ 1/8)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (hb : SmoothCovector b) :
    (∫ y, f y*f y*M.negativeEnergy b y ∂flatMeasure) ≤
      10*(∫ y, f y*f y*M.positiveEnergy b y ∂flatMeasure) +
      6*(∫ y, M.cutCost f b y ∂flatMeasure) := by
  let c := cutCov f b
  have hc : SmoothCovector c := cutCov_smooth hf hb
  obtain ⟨ic,jc,eq⟩ := M.paired_energy_identity h hc
  obtain ⟨ip,im,_⟩ := M.paired_energy_identity h hb
  have cf : Continuous (fun y => f y * f y) := hf.continuous.mul hf.continuous
  obtain ⟨D,bd⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have mul {g : Resolved → ℝ} (ig : Integrable g flatMeasure) :
      Integrable (fun y => f y * f y * g y) flatMeasure :=
    ig.bdd_mul cf.aestronglyMeasurable (ae_of_all _ fun y => bd y (mem_univ y))
  have cost := (M.cutCost_continuous hf hb).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have nn (y) : 0 ≤ M.cutCost f b y := by
    unfold cutCost dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have point (y) : f y*f y*M.negativeEnergy b y + 2*M.positiveEnergy c y ≤
      2*M.negativeEnergy c y + (10*(f y*f y*M.positiveEnergy b y) + 6*M.cutCost f b y) := by
    have row := mul_le_mul_of_nonneg_left
      (M.energy_window h b y (he y) (by norm_num)).1 (mul_self_nonneg (f y))
    have co : M.rowEnergy c y ≤ _ := M.cut_row_bound f b y
    have neg := cut_plane_comparison h hf hb y (he y) (by norm_num)
    change _ ≤ 2*M.negativeEnergy c y + _ at neg
    linarith only [neg,co,row,(M.energy_window h c y (he y) (by norm_num)).2,nn y]
  have le := integral_mono ((mul im).add (ic.const_mul 2))
    ((jc.const_mul 2).add (((mul ip).const_mul 10).add (cost.const_mul 6))) point
  have I := integral_add (jc.const_mul 2) (((mul ip).const_mul 10).add (cost.const_mul 6))
  simp only [Pi.add_apply] at le I
  rw [integral_add (mul im) (ic.const_mul 2),I,
    integral_add ((mul ip).const_mul 10) (cost.const_mul 6)] at le
  simp only [integral_const_mul,eq] at le
  linarith only [le]

theorem gauge_plane_integral (h : M.Realizes p s)
    (he : ∀ y, |(M.wedgeDensity y).det-1| ≤ 1/8)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (hb : SmoothCovector b)
    {u : Resolved → ℝ} (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) :
    (∫ y, f y*f y*M.negativeEnergy b y ∂flatMeasure) ≤
      10*(∫ y, f y*f y*M.positiveEnergy b y ∂flatMeasure) +
      6*(∫ y, M.cutCost f (b - scalarDifferential M.atlas u) y ∂flatMeasure) := by
  let a := scalarDifferential M.atlas u
  have ha : SmoothCovector a := scalarDifferential_smooth M.atlas hu
  have hz : ClosedCovector a := scalarDifferential_closed M.atlas hu
  have pos : M.positiveEnergy (b-a) = M.positiveEnergy b := by
    funext y
    unfold positiveEnergy planeCoeff a
    rw [M.paired_gauge M.atlas hu hb]
  have neg : M.negativeEnergy (b-a) = M.negativeEnergy b := by
    funext y
    have eq : M.negativePart a y = 0 := by
      simp only [negativePart,positivePart,planeCoeff,hz (M.atlas.frame y),
        (M.paired_kernel_iff ha).mpr hz,Pi.zero_apply,Matrix.mulVec_zero,map_zero,sub_zero]
    rw [negativeEnergy,negativeEnergy,M.negativePart_sub hb ha,eq,sub_zero]
  have le := cut_plane_integral h he hf (smoothCovector_sub hb ha)
  rw [pos,neg] at le
  exact le

end Ricci5.Kummer.Forms.IndependentMarking
