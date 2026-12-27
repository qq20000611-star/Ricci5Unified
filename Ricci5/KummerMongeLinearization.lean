import Ricci5.KummerJetSymbol
import Ricci5.KummerActiveMongeCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The classical real second derivative recovers the Hermitian coefficients
of the complex Hessian in the Kummer coordinates. -/
noncomputable section
open Matrix Set Function
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity

theorem coefficients_are_leviJet {f : C2 → ℝ} {p : C2} (h : ContDiffAt ℝ 2 f p) :
    hermitianCoefficients (dOne (dc f) p)=leviJet (fderiv ℝ (fderiv ℝ f) p) := by
  have a : Complex.I • oriented 0=oriented 1 := by simp [oriented,Prod.smul_mk]
  have b : Complex.I • oriented 2=oriented 3 := by simp [oriented,Prod.smul_mk]
  have c : Complex.I • oriented 1= -oriented 0 := by rw [←a,smul_smul,Complex.I_mul_I,neg_one_smul]
  have d : Complex.I • oriented 3= -oriented 2 := by rw [←b,smul_smul,Complex.I_mul_I,neg_one_smul]
  apply Form.ext <;> simp [hermitianCoefficients,leviJet,jetEntry,upperEntry,ddc_at_two h,a,b,c,d,sub_neg_eq_add]

end Ricci5.Kummer.Forms
