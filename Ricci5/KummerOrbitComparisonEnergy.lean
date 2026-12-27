import Ricci5.KummerOrbitComparisonSquare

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


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instComparisonEnergyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {b : Tip} {p : Labels} {σ : Tip → Bool}

theorem collar_active {y : Resolved} {i : ChartIndex} (h : y ∈ i.active M.collarAtlas.atlas.S) :
    y ∈ i.active M.atlas.S := by
  cases i with
  | cap => trivial
  | window w =>
    intro b hb
    exact h b ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))⟩

def comparisonEnergy (M : IndependentMarking) (b : Tip) (y : Resolved) :=
  M.formEnergy (M.collarAtlas.atlas.frame y) (M.collarAtlas.atFrame (M.comparisonTest b) y)

theorem comparison_rows (M : IndependentMarking) (b : Tip) (y : Resolved) :
    let F := M.collarAtlas.atlas.frame y
    M.pairRows F.index F.parameter.val (M.collarAtlas.atFrame (M.comparisonTest b) y) =
      fun j => M.comparisonRow b j y := by
  intro F
  funext j
  exact framePair_swap F _ _

theorem comparisonEnergy_continuous (r : M.Realizes p σ) (hs : (M.tip b).scale.S < modeShell) :
    Continuous (M.comparisonEnergy b) := by
  let X := M.collarAtlas.atFrame (M.comparisonTest b)
  let v := fun y j => M.comparisonRow b j y
  have c (j) : Continuous (fun y => v y j) := comparisonRow_continuous hs j
  have d (i) : Continuous (fun y => ((M.wedgeDensity y)⁻¹ *ᵥ v y) i) :=
    continuous_finsetSum Finset.univ fun j _ => (M.wedgeDensity_inv_smooth r i j).continuous.mul (c j)
  have e : M.comparisonEnergy b = fun y =>
      2 * (((M.wedgeDensity y)⁻¹ *ᵥ v y) ⬝ᵥ v y) - M.collarAtlas.modePairing X X y := by
    funext y
    unfold comparisonEnergy formEnergy frameCoeff
    rw [M.comparison_rows b y]
    rfl
  rw [e]
  exact (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => (d i).mul (c i))).sub
    ((comparison_probe hs).1.pair_continuous (comparison_probe hs).1)

theorem comparisonEnergy_nonneg (r : M.Realizes p σ) (b : Tip) (y : Resolved) :
    0 ≤ M.comparisonEnergy b y :=
  formEnergy_nonneg r (collar_active (M.collarAtlas.atlas.frame_active y)) _

def comparisonSize (M : IndependentMarking) (b : Tip) :=
  (M.tip b).scale.a^2 * (collarCost / (2*Real.pi))

theorem comparisonEnergy_mass (r : M.Realizes p σ) (d : M.densityClose)
    (hs : (M.tip b).scale.S < modeShell) (ha : (M.tip b).scale.S^4 = (M.tip b).scale.a) :
    Integrable (M.comparisonEnergy b) flatMeasure ∧
    (∫ y, M.comparisonEnergy b y ∂flatMeasure) ≤ 12 * (M.comparisonSize b)^2 + 1/2 := by
  let X := M.collarAtlas.atFrame (M.comparisonTest b)
  have i := (comparisonEnergy_continuous r hs).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  obtain ⟨j,eq⟩ := comparison_square hs
  have le (y) : M.comparisonEnergy b y + M.collarAtlas.modePairing X X y ≤
      12 * (M.comparisonSize b)^2 := by
    let F := M.collarAtlas.atlas.frame y
    have a := frameCoeff_bound (F:=F) r d (X y)
    have z : rowSquare (M.pairRows F.index F.parameter.val (X y)) ≤ 3 * (M.comparisonSize b)^2 := by
      rw [M.comparison_rows b y]
      exact rowSquare_le fun k => comparisonRow_bound hs ha k y
    change 2 * (M.frameCoeff F (X y) ⬝ᵥ M.pairRows F.index F.parameter.val (X y)) -
      framePair F (X y) (X y) + framePair F (X y) (X y) ≤ _
    linarith only [a,z]
  refine ⟨i,?_⟩
  have k := integral_mono (i.add j) (integrable_const _) le
  simp only [Pi.add_apply] at k
  rw [integral_add i j,eq] at k
  simp at k
  linarith

end Ricci5.Kummer.Forms.IndependentMarking
