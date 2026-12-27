import Ricci5.KummerOrbitScaledRows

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

abbrev ChartTriple := Fin 3 → Two
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def chartTriple (i : ChartIndex) (o : C2) (r t : ℝ) (a : SmoothPotentialTriple)
    (x : C2) : ChartTriple := fun j => scaledExact i o r t (a.val j) x

/-- The constant bilinear part of the equation before dividing by the
chart volume and undoing the period normalizer. -/
def crossRow (j : Fin 3) : ChartTriple →L[ℝ] ChartTriple →L[ℝ] Period :=
  let _ := two_finite
  LinearMap.toContinuousLinearMap {
    toFun := fun B => LinearMap.toContinuousLinearMap {
      toFun := fun D k => formPfCross (B j) (D k)
      map_add' := by
        intro D Y;funext k
        simp only [Pi.add_apply,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply];ring
      map_smul' := by
        intro c D;funext k
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,formPfCross,formPf,pf,
          ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply];ring }
    map_add' := by
      intro B Y;ext D k
      change formPfCross (B j + Y j) (D k) = formPfCross (B j) (D k) + formPfCross (Y j) (D k)
      simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply];ring
    map_smul' := by
      intro c B;ext D k
      change formPfCross (c • B j) (D k) = c * formPfCross (B j) (D k)
      simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply];ring }

theorem inverse_period_norm {A : Mat} {p : Labels} (hn : A * intersection p * Aᵀ = 1)
    (v : Period) : ‖A⁻¹ *ᵥ v‖ ≤ 2 * ‖v‖ := by
  let u := A⁻¹ *ᵥ v
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ‖v‖)).mpr
  intro i
  have l : u i * u i ≤ u ⬝ᵥ u :=
    Finset.single_le_sum (f:=fun j => u j * u j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have r : v ⬝ᵥ v ≤ ∑ _ : Fin 3, ‖v‖^2 := by
    apply Finset.sum_le_sum
    intro j _
    rw [←sq,←sq_abs,←Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) _
  have bd := (l.trans (normalizer_inverse_nonexpansive hn v)).trans r
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at bd
  change ‖u i‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs]
  nlinarith only [bd,sq_nonneg ‖v‖]

def chartCorrection (i : ChartIndex) (A : Mat) : Period →L[ℝ] Period :=
  (4 * Complex.normSq i.areaCoefficient)⁻¹ • (Matrix.toLin' A⁻¹).toContinuousLinearMap

theorem correction_norm (i : ChartIndex) {A : Mat} {p : Labels}
    (hn : A * intersection p * Aᵀ = 1) (v : Period) :
    ‖chartCorrection i A v‖ ≤ 2 * ‖v‖ := by
  have s : 1 ≤ 4 * Complex.normSq i.areaCoefficient := by
    cases i with
    | window _ => norm_num [ChartIndex.areaCoefficient]
    | cap _ b => cases b <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  change ‖(4 * Complex.normSq i.areaCoefficient)⁻¹ • (A⁻¹ *ᵥ v)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (zero_lt_one.trans_le s)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ s)).trans (inverse_period_norm hn v)

def chartNonlinear (i : ChartIndex) (A : Mat) (j : Fin 3) (B : ChartTriple) :=
  chartCorrection i A (crossRow j B B)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def bilinearSize (W : E →L[ℝ] E →L[ℝ] F) := ‖W‖

theorem bilinearSize_nonneg (W : E →L[ℝ] E →L[ℝ] F) : 0 ≤ bilinearSize W := norm_nonneg W

theorem square_estimate (W : E →L[ℝ] E →L[ℝ] F)
    (L : F →L[ℝ] F) (hl : ∀ y, ‖L y‖ ≤ 2 * ‖y‖)
    {B : C2 → E} {x : C2} (db : DifferentiableAt ℝ B x) (v : C2) :
    ‖fderiv ℝ (fun z => L (W (B z) (B z))) x v‖ ≤
      4 * bilinearSize W * ‖B x‖ * ‖fderiv ℝ B x v‖ := by
  let V := fderiv ℝ B x v
  have dw := W.hasFDerivAt.comp x db.hasFDerivAt
  have dc := L.hasFDerivAt.comp x (dw.clm_apply db.hasFDerivAt)
  rw [show fderiv ℝ (fun z => L (W (B z) (B z))) x = _ from dc.fderiv]
  change ‖L (W (B x) V + W V (B x))‖ ≤ _
  apply (hl _).trans
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (W.le_opNorm₂ _ _) (W.le_opNorm₂ _ _)))
    (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  unfold bilinearSize V
  exact le_of_eq (by ring)

end

def crossBound := 4 * ∑ j : Fin 3, bilinearSize (crossRow j)

theorem nonlinear_deriv_le {i : ChartIndex} {A : Mat} {p : Labels}
    (hn : A * intersection p * Aᵀ = 1) (j : Fin 3)
    {B : C2 → ChartTriple} {x : C2} (db : DifferentiableAt ℝ B x) (v : C2) :
    ‖fderiv ℝ (chartNonlinear i A j ∘ B) x v‖ ≤
      crossBound * ‖B x‖ * ‖fderiv ℝ B x v‖ := by
  apply (square_estimate (crossRow j) (chartCorrection i A) (correction_norm i hn) db v).trans
  have l : bilinearSize (crossRow j) ≤ ∑ k : Fin 3, bilinearSize (crossRow k) :=
    Finset.single_le_sum (f:=fun k => bilinearSize (crossRow k))
      (fun k _ => bilinearSize_nonneg _) (Finset.mem_univ j)
  unfold crossBound
  gcongr

end Ricci5.Kummer.Forms.IndependentMarking
