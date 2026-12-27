import Ricci5.KummerTriplePeriods
import Ricci5.KummerPfaffian
import Ricci5.KummerRadialEstimates
import Ricci5.KummerMetricMeasure

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Wedge products of the three actual reference two-forms. The Pfaffian
evaluates half the wedge square on the complex-oriented real coordinate frame.
Only the direction of the exceptional period can contribute a defect. -/
noncomputable section
open Function
open scoped Quaternion
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame MetricRigidity

private theorem hermitian_pf (A : Form) (h : ℂ) (e : ℍ) :
    pf (fun v w => e.imI*(matrixPair A v w).im+e.imJ*(h*area v w).re+e.imK*(h*area v w).im) oriented =
      e.imI^2*A.determinant+(e.imJ^2+e.imK^2)*Complex.normSq h := by
  simp [pf,oriented,matrixPair,area,Form.determinant,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]
  ring

theorem cap_pf (P : BackgroundScale) (b : Tip) (s : Bool) (e : ℍ) (x : C2) :
    pf (fun v w => dOne (referenceOne P (.cap b s) e) x ![v,w]) oriented =
      (e.imI^2*capD P.a P.S x+e.imJ^2+e.imK^2)/4 := by
  let h : ℂ := if s then 1/2 else -(1/2)
  have hv (v w : C2) : dOne (referenceOne P (.cap b s) e) x ![v,w]=
      e.imI*(matrixPair (backgroundMatrix P.a P.S x) v w).im+
        e.imJ*(h*area v w).re+e.imK*(h*area v w).im := by
    rw [reference_value,background_matrix_pair]; rfl
  simp_rw [hv]
  rw [hermitian_pf,background_determinant P.ha P.hS]
  have hn : Complex.normSq h=1/4 := by cases s <;> norm_num [h,Complex.normSq_apply]
  rw [hn]; ring

theorem window_pf (P : BackgroundScale) (b : Torus) (e : ℍ) (x : C2) :
    pf (fun v w => dOne (referenceOne P (.window b) e) x ![v,w]) oriented =
      e.imI^2+e.imJ^2+e.imK^2 := by
  let A : Form := ⟨1,1,0⟩
  have hv (v w : C2) : dOne (referenceOne P (.window b) e) x ![v,w]=
      e.imI*(matrixPair A v w).im+e.imJ*((1:ℂ)*area v w).re+e.imK*((1:ℂ)*area v w).im := by
    rw [reference_value]
    simp [A,matrixPair,chartFrame,euclideanFrame,HermitianCoframe.pair,ChartIndex.areaForm]
  simp_rw [hv]
  rw [hermitian_pf]
  simp [A,Form.determinant]; ring

theorem rotated_pf (P : BackgroundScale) (b : Tip) (s : Bool) {q e : ℍ} (hq : Quaternion.normSq q=1)
    (he : e.re=0) (x : C2) :
    4*pf (fun v w => dOne (referenceOne P (.cap b s) (star q*e*q)) x ![v,w]) oriented =
      Quaternion.normSq e+(capD P.a P.S x-1)*(star q*e*q).imI^2 := by
  have hn : Quaternion.normSq (star q*e*q)=Quaternion.normSq e := by simp only [map_mul,Quaternion.normSq_star,hq,one_mul,mul_one]
  have hp : (star q*e*q).re=0 := by
    simp [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,he]; ring
  rw [Quaternion.normSq_def',hp,zero_pow (by decide : 2≠0),zero_add] at hn
  rw [cap_pf]; linarith only [hn]

theorem cap_pf_pos (P : BackgroundScale) (b : Tip) (s : Bool) {e : ℍ} (he : e.re=0)
    (hn : e≠0) (x : C2) :
    0<pf (fun v w => dOne (referenceOne P (.cap b s) e) x ![v,w]) oriented := by
  have hd := capD_pos P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small x
  rw [cap_pf]
  have hsum : 0<e.imI^2+e.imJ^2+e.imK^2 := by
    have h : 0<Quaternion.normSq e := lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hn).symm
    simpa only [Quaternion.normSq_def',he,zero_pow (by decide : 2≠0),zero_add] using h
  by_cases hi : e.imI=0
  · simp only [hi,zero_pow (by decide : 2≠0),zero_mul,zero_add] at hsum ⊢
    positivity
  · exact div_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_ne_zero hi) hd) (sq_nonneg _)) (sq_nonneg _)) (by norm_num)

end Ricci5.Kummer.Forms
