import Ricci5.KummerSmoothStepResidual

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Equation and pointwise forcing bound for the difference of two outputs
of the correction map. The normalization matrix is kept explicit. -/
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

open PeriodChart Matrix

theorem balancedData_difference_bound (M : IndependentMarking) (A : Mat)
    {a b : SmoothPotentialTriple} {y : Resolved} (F : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) {r s d : ℝ} (ha : frameDerivativeBound a F r)
    (hb : frameDerivativeBound b F s) (hd : frameDifferenceBound b a F d) (i j : Fin 3) :
    |(M.balancedData A b.val i - M.balancedData A a.val i) y j| ≤
      (∑ k, |A⁻¹ j k|) * ((3/2)*(r+s)*d) := by
  simp only [Pi.sub_apply,balancedData,Matrix.mulVec,dotProduct]
  rw [←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (M.gramForcing_difference_bound A F hf ha hb hd i k)
    (abs_nonneg _)

theorem weightedCoulomb_sub (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) {a b : RealCovector}
    (ha : SmoothCovector a) (hb : SmoothCovector b)
    (ea : M.weightedCodifferential g a = 0) (eb : M.weightedCodifferential g b = 0) :
    M.weightedCodifferential g (a-b) = 0 := by
  have da : M.ScalarEquation (M.dualFlux g a) 0 0 := (M.scalarEquation_iff h g ha 0 0).mpr (by simp [ea])
  have db : M.ScalarEquation (M.dualFlux g b) 0 0 := (M.scalarEquation_iff h g hb 0 0).mpr (by simp [eb])
  have z : IsFlatDivergence (M.dualFlux g a - M.dualFlux g b) 0 := divergence_sub (M.dualFlux_smooth h g ha) (M.dualFlux_smooth h g hb) da db
  have de : M.ScalarEquation (M.dualFlux g (a-b)) 0 0 := by
    rw [M.dualFlux_sub]
    intro y F
    simpa using z F
  funext y
  simpa using (M.scalarEquation_iff h g (smoothCovector_sub ha hb) 0 0).mp de y

theorem SolvesBalanceStep.difference_solve {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {a b u v : SmoothPotentialTriple} (ea : M.SolvesBalanceStep g A a u)
    (eb : M.SolvesBalanceStep g A b v) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (i : Fin 3) :
    let f := M.balancedData A b.val i - M.balancedData A a.val i
    M.SmoothAugmented g 0 f (v.val i - u.val i,0,0) ∧
      ∀ t, M.SmoothAugmented g 0 f t → t = (v.val i - u.val i,0,0) := by
  intro f
  have dv : SmoothCovector (v.val i) := v.property i
  have du : SmoothCovector (u.val i) := u.property i
  have z := M.weightedCoulomb_sub h g dv du (eb i).1 (ea i).1
  have eq : M.pairedDerivative (v.val i - u.val i) = f := by
    rw [M.pairedDerivative_sub dv du,(eb i).2,(ea i).2]
  have sol : M.SmoothAugmented g 0 f (v.val i - u.val i,0,0) := by
    have bv : M.basisTerm 0 = 0 := by funext y; simp [basisTerm]
    exact ⟨smoothCovector_sub dv du,by simp [z],by simp [eq,bv]⟩
  exact ⟨sol,fun _ ht => M.smooth_augmented_unique h hp ht sol⟩

theorem SolvesBalanceStep.increment_eq {M : IndependentMarking} {g : GaugeMetric}
    {A G : Mat} {a b c : SmoothPotentialTriple} (ea : M.SolvesBalanceStep g A a b)
    (eb : M.SolvesBalanceStep g A b c) (hn : A * G * Aᵀ = 1)
    (y : Resolved) (i : Fin 3) :
    M.pairedDerivative (c.val i - b.val i) y =
      A⁻¹ *ᵥ ((-(1/2):ℝ) • ((M.correctedGram A b.val y - 1) i)) := by
  rw [M.pairedDerivative_sub (c.property i) (b.property i),Pi.sub_apply,(eb i).2,(ea i).2,
    balancedData,balancedData,←Matrix.mulVec_sub,ea.gram_residual hn]
  congr 1
  funext j
  simp only [gramForcing,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    Pi.sub_apply,Pi.smul_apply]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
