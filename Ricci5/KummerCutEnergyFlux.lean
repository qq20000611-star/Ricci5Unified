import Ricci5.KummerNegativeTransfer

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Local Stokes identity for the negative energy. The boundary term sees only df. -/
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


def cutEnergyFlux (M : IndependentMarking) (f : Resolved → ℝ) (b : RealCovector)
    (y : Resolved) : ℝ :=
  let F := M.atlas.frame y
  let x := F.parameter.val
  formPfCross (simpleTwo (fderiv ℝ (inCoordinates F f) x) (covChart b F.index x))
    (exactTest b F.index x) / (2*Complex.normSq F.index.areaCoefficient)

theorem cutEnergyFlux_eq (M : IndependentMarking) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) {b : RealCovector}
    (hb : SmoothCovector b) (y : Resolved) :
    M.cutEnergyFlux f b y =
      M.testMoment (cutCov f b) (exactTest b) y - f y * M.exactSquare b y := by
  let F := M.atlas.frame y
  have cross (B C : Two) (t : ℝ) :
      formPfCross (t • B+C) B = t * formPfCross B B + formPfCross C B := by
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply]
    ring
  unfold cutEnergyFlux exactSquare testMoment testCoordinate exactTest
  dsimp only
  rw [dOne_cut b hb hf F,cross,add_div,mul_div_assoc]
  ring

theorem localized_negative (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    {b : RealCovector} (hb : SmoothCovector b) :
    Integrable (M.cutEnergyFlux f b) flatMeasure ∧
    (∫ y, f y * M.negativeEnergy b y ∂flatMeasure) =
      (∫ y, f y * M.positiveEnergy b y ∂flatMeasure) +
      ∫ y, M.cutEnergyFlux f b y ∂flatMeasure := by
  have ip := M.positiveEnergy_continuous h hb
  have isq : Continuous (M.exactSquare b) := M.testMoment_continuous hb (M.exact_regular hb)
  have im : Continuous (M.negativeEnergy b) := by
    have eq : M.negativeEnergy b = M.positiveEnergy b - M.exactSquare b := by
      funext y
      rw [Pi.sub_apply,←M.energy_split h hb,sub_sub_cancel]
    rw [eq]
    exact ip.sub isq
  have i₁ := (hf.continuous.mul ip).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have i₂ := (hf.continuous.mul im).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have i₃ := (M.testMoment_continuous (cutCov_smooth hf hb) (M.exact_regular hb)).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have eq : M.cutEnergyFlux f b = fun y =>
      M.testMoment (cutCov f b) (exactTest b) y - (f y * M.positiveEnergy b y - f y * M.negativeEnergy b y) := by
    funext y
    rw [M.cutEnergyFlux_eq hf hb,←M.energy_split h hb,mul_sub]
  rw [eq]
  refine ⟨i₃.sub (i₁.sub i₂),?_⟩
  have I := integral_sub i₃ (i₁.sub i₂)
  rw [M.integral_exact_pair (cutCov_smooth hf hb) hb] at I
  have J := integral_sub i₁ i₂
  simp only [Pi.sub_apply,Pi.mul_apply] at I J
  rw [I,J]
  ring

def tripleFlux (M : IndependentMarking) (f : Resolved → ℝ) (β : SmoothPotentialTriple)
    (y : Resolved) := ∑ i, M.cutEnergyFlux f (β.val i) y

theorem local_balance (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    (β : SmoothPotentialTriple) :
    (∫ y, f y * M.negativeTotal β y ∂flatMeasure) =
      (∫ y, f y * M.positiveTotal β y ∂flatMeasure) +
      ∫ y, M.tripleFlux f β y ∂flatMeasure := by
  have bd := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C,hC⟩ := bd
  have mul {g : Resolved → ℝ} (ig : Integrable g flatMeasure) :
      Integrable (fun y => f y * g y) flatMeasure :=
    ig.bdd_mul hf.continuous.aestronglyMeasurable (ae_of_all _ fun y => hC y (mem_univ y))
  have E (i) := M.paired_energy_identity h (β.property i)
  have Z (i) := M.localized_negative h hf (β.property i)
  simp only [negativeTotal,positiveTotal,tripleFlux,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => mul (E i).2.1),
    integral_finsetSum _ (fun i _ => mul (E i).1),
    integral_finsetSum _ (fun i _ => (Z i).1),←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (Z i).2

end Ricci5.Kummer.Forms.IndependentMarking
