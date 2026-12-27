import Ricci5.EguchiHansonCutoffDCT

/-! The local Green formula with two unrelated fields in the same
left quaternion summand. Only H is differentiated twice. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm

variable {a : ℝ} {P H : Field}

def mixed (a : ℝ) (P H : Field) := flux P (delta a H)

def mixedCut (a : ℝ) (P H : Field) (n : ℕ) :=
  flux (fun z => cut2 n (z 0) • P z) (delta a H)

theorem mixed_value (a : ℝ) (P H : Field) (n : ℕ) (z : Space4) :
    mixedCut a P H n z=cut2 n (z 0) • mixed a P H z := by
  simp only [mixedCut,mixed,flux,Matrix.transpose_smul,Matrix.smul_mulVec]

theorem cut_differentiable (n : ℕ) (y : EulerShell) :
    DifferentiableAt ℝ (fun x : Space4 => cut2 n (x 0)) (coords y) :=
  DifferentiableAt.comp (g:=cut2 n) (f:=fun x : Space4 => x 0) (coords y)
    (show DifferentiableAt ℝ (cut2 n) (coords y 0) from (cut2_derivative n y).differentiableAt)
    (differentiableAt_apply (𝕜:=ℝ) (0 : Fin 4) (coords y))

theorem mixed_diff (ha : 0<a) {y : EulerShell} (m : y∈regularBox a)
    (p : FD P (coords y)) (h : C2 H (coords y)) (n : ℕ) : VD (mixedCut a P H n) (coords y) :=
  flux_diff (FD_scale (cut_differentiable n y) p) (delta_diff ha (coords_chart m) h)

def operatorPair (a : ℝ) (P H : Field) (y : EulerShell) :=
  contract (P (coords y)) (tensorLichnerowicz a H (coords y))
def derivativePair (a : ℝ) (P H : Field) (y : EulerShell) :=
  delta a P (coords y) ⬝ᵥ delta a H (coords y)
def boundaryPair (a : ℝ) (P H : Field) (y : EulerShell) :=
  radialSymbol a P (coords y) ⬝ᵥ delta a H (coords y)

theorem scale_contract (s : ℝ) (A B : Mat4) : contract (s • A) B=s*contract A B := by
  simp only [contract,colDot,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem mixed_identity (ha : 0<a) {y : EulerShell} (m : y∈regularBox a)
    (p : FD P (coords y)) (sp : LeftForm (P (coords y)))
    (h : C2 H (coords y)) (sh : ∀ᶠ z in 𝓝 (coords y), LeftForm (H z)) (n : ℕ) :
    cutoffPair (fun u => operatorPair a P H u+4*derivativePair a P H u)
      (fun u => 4*boundaryPair a P H u) n y=4*divergence a (mixedCut a P H n) (coords y) := by
  have g := green ha (coords_chart m) (FD_scale (cut_differentiable n y) p)
    (sp.scale (cut2 n (coords y 0))) h sh
  rw [scale_contract,delta_radial ha (coords_chart m) (g:=cut2 n) (cut2_derivative n y) p,
    add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at g
  rw [←show exhaust n y ^ 2=cut2 n (coords y 0) from rfl] at g
  unfold mixedCut cutoffPair operatorPair derivativePair boundaryPair
  rw [←g]
  ring

end Ricci5.EguchiHanson.AngularForms.FrameJet
