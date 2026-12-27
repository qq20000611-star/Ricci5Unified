import Ricci5.KummerPrescribedSmoothCorrection

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The exact one-step defect and a pointwise quadratic difference estimate
in any active chart, normalized by the chart area coefficient. -/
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

open Matrix PeriodChart

theorem SolvesBalanceStep.linear {M : IndependentMarking} {g : GaugeMetric} {A G : Mat}
    {a b : SmoothPotentialTriple} (e : M.SolvesBalanceStep g A a b)
    (hn : A * G * Aᵀ = 1) (y : Resolved) :
    M.linearRows A b.val y = M.gramForcing A a.val y := by
  have r : A * (G * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans hn
  have inv : A⁻¹ = G * Aᵀ := Matrix.inv_eq_right_inv r
  funext i
  rw [M.linearRows_eq,(e i).2,balancedData,inv,mulVec_mulVec,r,one_mulVec]

theorem SolvesBalanceStep.gram_residual {M : IndependentMarking} {g : GaugeMetric} {A G : Mat}
    {a b : SmoothPotentialTriple} (e : M.SolvesBalanceStep g A a b)
    (hn : A * G * Aᵀ = 1) (y : Resolved) :
    M.correctedGram A b.val y - 1 = M.quadraticRows b.val y - M.quadraticRows a.val y := by
  rw [M.corrected_expansion,e.linear hn,M.gramForcing_symmetric]
  unfold gramForcing
  module

def entryBound (B : Two) (r : ℝ) : Prop :=
  ∀ i j : Fin 4, |B ![oriented i,oriented j]| ≤ r

theorem pf_cross_bound {B C : Two} {r s : ℝ} (hb : entryBound B r)
    (hc : entryBound C s) : |formPfCross B C| ≤ 6 * r * s := by
  let b (i j : Fin 4) := B ![oriented i,oriented j]
  let c (i j : Fin 4) := C ![oriented i,oriented j]
  have p (i j k l) : |b i j * c k l| ≤ r * s := by
    rw [abs_mul]
    exact mul_le_mul (hb i j) (hc k l) (abs_nonneg _) ((abs_nonneg _).trans (hb i j))
  have de : formPfCross B C =
      b 0 1 * c 2 3 + b 2 3 * c 0 1 - b 0 2 * c 1 3 - b 1 3 * c 0 2 +
        b 0 3 * c 1 2 + b 1 2 * c 0 3 := by
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,b,c]
    ring
  rw [de,abs_le]
  have h₁ := abs_le.mp (p 0 1 2 3)
  have h₂ := abs_le.mp (p 2 3 0 1)
  have h₃ := abs_le.mp (p 0 2 1 3)
  have h₄ := abs_le.mp (p 1 3 0 2)
  have h₅ := abs_le.mp (p 0 3 1 2)
  have h₆ := abs_le.mp (p 1 2 0 3)
  constructor <;> linarith

theorem pf_cross_variation (U V X Y : Two) :
    formPfCross U V - formPfCross X Y =
      formPfCross (U-X) V + formPfCross X (V-Y) := by
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply]
  ring

def frameExact (a : SmoothPotentialTriple) {y : Resolved} (F : SurfaceFrame y)
    (i : Fin 3) : Two := exactTest (a.val i) F.index F.parameter.val

def frameDerivativeBound (a : SmoothPotentialTriple) {y : Resolved} (F : SurfaceFrame y)
    (r : ℝ) : Prop :=
  ∀ i, entryBound (frameExact a F i) (r * ‖F.index.areaCoefficient‖)

def frameDifferenceBound (b a : SmoothPotentialTriple) {y : Resolved} (F : SurfaceFrame y)
    (d : ℝ) : Prop :=
  ∀ i, entryBound (frameExact b F i - frameExact a F i) (d * ‖F.index.areaCoefficient‖)

theorem quadraticRows_frame (M : IndependentMarking) (a : SmoothPotentialTriple)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) (i j : Fin 3) :
    M.quadraticRows a.val y i j = formPfCross (frameExact a F i) (frameExact a F j) /
      (2 * Complex.normSq F.index.areaCoefficient) :=
  M.testMoment_frame (a.property i) (M.exact_regular (a.property j)) F hf

theorem quadraticRows_difference_bound (M : IndependentMarking) {a b : SmoothPotentialTriple}
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    {r s d : ℝ} (ha : frameDerivativeBound a F r) (hb : frameDerivativeBound b F s)
    (hd : frameDifferenceBound b a F d) (i j : Fin 3) :
    |M.quadraticRows b.val y i j - M.quadraticRows a.val y i j| ≤ 3 * (r+s) * d := by
  have pos : 0 < 2 * Complex.normSq F.index.areaCoefficient :=
    lt_of_le_of_ne (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
      (area_nonzero F.index).symm
  rw [M.quadraticRows_frame b F hf,M.quadraticRows_frame a F hf,←sub_div,abs_div,
    abs_of_pos pos,div_le_iff₀ pos,pf_cross_variation]
  apply (abs_add_le _ _).trans
  apply (add_le_add (pf_cross_bound (hd i) (hb j)) (pf_cross_bound (ha i) (hd j))).trans
  rw [Complex.normSq_eq_norm_sq]
  exact le_of_eq (by ring)

theorem SolvesBalanceStep.residual_bound {M : IndependentMarking} {g : GaugeMetric}
    {A G : Mat} {a b : SmoothPotentialTriple} (e : M.SolvesBalanceStep g A a b)
    (hn : A * G * Aᵀ = 1) {y : Resolved} (F : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) {r s d : ℝ} (ha : frameDerivativeBound a F r)
    (hb : frameDerivativeBound b F s) (hd : frameDifferenceBound b a F d) (i j : Fin 3) :
    |M.correctedGram A b.val y i j - (1:Mat) i j| ≤ 3 * (r+s) * d := by
  rw [←Matrix.sub_apply,e.gram_residual hn,Matrix.sub_apply]
  exact M.quadraticRows_difference_bound F hf ha hb hd i j

theorem gramForcing_difference_bound (M : IndependentMarking) (A : Mat)
    {a b : SmoothPotentialTriple} {y : Resolved} (F : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) {r s d : ℝ} (ha : frameDerivativeBound a F r)
    (hb : frameDerivativeBound b F s) (hd : frameDifferenceBound b a F d) (i j : Fin 3) :
    |M.gramForcing A b.val y i j - M.gramForcing A a.val y i j| ≤ (3/2) * (r+s) * d := by
  have eq : M.gramForcing A b.val y i j - M.gramForcing A a.val y i j =
      -(1/2:ℝ) * (M.quadraticRows b.val y i j - M.quadraticRows a.val y i j) := by
    simp only [gramForcing,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
    ring
  rw [eq,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (mul_le_mul_of_nonneg_left (M.quadraticRows_difference_bound F hf ha hb hd i j)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
