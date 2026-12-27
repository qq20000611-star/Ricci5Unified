import Ricci5.KummerRelativeBox
import Ricci5.KummerShellMatrixProfile

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The relative radial family retains the original fourth-power shell
factor. Its coefficient is smooth even at zero amplitude, so the factor
can be kept when differentiating in the spatial and radial variables. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart Annular
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine

def shellExcess (v : ℝ × ShellLabel) (x : E) : Square :=
  v.1^4 • excessMatrix ((v.2.1.1*v.1^4,v.2.1.2),x)

theorem shellExcess_smooth {z : (ℝ × ShellLabel) × E}
    (ht : 0 ≤ z.1.2.1.1) (hw : 0 < flatNorm (coord.symm z.2)) (i j : I) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (ℝ × ShellLabel) × E => shellExcess w.1 w.2 i j) z := by
  let F : (ℝ × ShellLabel) × E → Variables :=
    fun w => ((w.1.2.1.1*w.1.1^4,w.1.2.1.2),w.2)
  have dF : ContDiffAt ℝ (⊤ : ℕ∞) F z := by unfold F; fun_prop
  have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (ℝ × ShellLabel) × E => w.1.1^4) z := by
    fun_prop
  have h : 0 ≤ (F z).1.1 := mul_nonneg ht (by positivity : 0 ≤ z.1.1^4)
  exact d.mul ((excessMatrix_smooth (w:=F z) h hw i j).comp z dF)

theorem shellExcess_eq {v : ℝ × ShellLabel} {x : E} (ht : 0 ≤ v.2.1.1)
    (hw : 0 < flatNorm (coord.symm x)) :
    shellMetric v x - 1 = v.2.1.1 • shellExcess v x := by
  have h : 0 ≤ v.2.1.1*v.1^4 := mul_nonneg ht (by positivity)
  rw [shellExcess, smul_smul, shellMetric, relativePolar, ← polar_flat]
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, excessMatrix]
  let u := coord.symm (ax i)
  let w := coord.symm (ax j)
  simp only [polar]
  linear_combination (excess_eq h v.2.1.2 hw (u+w)) / 2 -
    (excess_eq h v.2.1.2 hw u) / 2 - (excess_eq h v.2.1.2 hw w) / 2

end Ricci5.Kummer.RealGeometry
