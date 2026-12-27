import Ricci5.KummerMongeVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The geometric linearization of the global determinant is one quarter
of the real Hessian trace in every active holomorphic chart of the K3. -/
noncomputable section
open Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric RealGeometry RadialHodge MetricRigidity

private def mate : Fin 4 → Fin 4 := ![1,0,3,2]
private def axisSign : Fin 4 → ℝ := ![1,-1,1,-1]

private theorem axis_complex (j : Fin 4) :
    Complex.I • oriented j=axisSign j • oriented (mate j) := by
  fin_cases j <;> simp [oriented,axisSign,mate,Prod.smul_mk]

theorem baseForm_matrix (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (v w : C2) :
    baseForm P F ![v,w]=(matrixPair (P.chartMatrix F.index F.parameter) v w).im := by
  rw [baseForm,fundamental_in_chart]
  generalize (F.parameter.val : C2)=p
  cases F.index with
  | window t => simp [BackgroundScale.chartMatrix,chartFrame,euclideanFrame,matrixPair,HermitianCoframe.pair]
  | cap b s => rw [BackgroundScale.chartMatrix,background_matrix_pair]; rfl

def realChartTrace (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (f : Resolved → ℝ) : ℝ :=
  let D := fderiv ℝ (fderiv ℝ (inCoordinates F f)) F.parameter.val
  ∑ k, ∑ l, (realGram (P.chartMatrix F.index F.parameter.val))⁻¹ k l * D (oriented k) (oriented l)

private theorem pf_trace_numerator (G : Form) (A H : Two) (U : Fin 4 → Fin 4 → ℝ)
    (hA : ∀ k l, A ![oriented k,oriented l]=(matrixPair G (oriented k) (oriented l)).im)
    (hH : ∀ k l, H ![oriented k,oriented l]=(axisSign k*U l (mate k)-axisSign l*U k (mate l))/4)
    (sym : ∀ k l, U k l=U l k) :
    4*formPfCross A H=∑ k, ∑ l, realGram (adjForm G) k l*U k l := by
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,hA,hH,Fin.sum_univ_four]
  simp [matrixPair,oriented,mate,axisSign,realGram,adjForm]
  rw [sym 2 0,sym 3 0,sym 2 1,sym 3 1]
  ring

theorem mongeLinear_trace (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved} (F : SurfaceFrame y)
    (ha : y∈F.index.active P.S) : 4*mongeLinear P f y=realChartTrace P F f := by
  let G := P.chartMatrix F.index F.parameter.val
  let D := fderiv ℝ (fderiv ℝ (inCoordinates F f)) F.parameter.val
  let U := fun k l => D (oriented k) (oriented l)
  have smooth := smooth_inCoordinates hf F
  have sym (k l : Fin 4) : U k l=U l k :=
    (smooth.isSymmSndFDerivAt (by simp <;> exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).eq _ _
  have hH (k l : Fin 4) : exactKahlerChart F f ![oriented k,oriented l]=
      (axisSign k*U l (mate k)-axisSign l*U k (mate l))/4 := by
    rw [exactKahlerChart,ddc_at smooth,axis_complex k,axis_complex l]
    simp only [map_smul,smul_eq_mul,U,D]
  have e := pf_trace_numerator G (baseForm P F) (exactKahlerChart F f) U
    (fun k l => baseForm_matrix P F _ _) hH sym
  have nz : G.determinant≠0 := (Wirtinger.chart_hessian_det_pos P F.index F.parameter).ne'
  rw [←realGram_inverse G nz] at e
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum] at e
  rw [mongeLinear_in_frame P hf F ha,baseForm_pf]
  change 4*(formPfCross (baseForm P F) (exactKahlerChart F f)/G.determinant)=
    ∑ k, ∑ l, (realGram G)⁻¹ k l*U k l
  field_simp [nz]; linarith

end Ricci5.Kummer.Forms
