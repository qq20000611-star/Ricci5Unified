import Ricci5.KummerRealMetric
import Ricci5.KummerScalarChartInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In the real coordinate order (x₁,y₁,x₂,y₂) the scalar density of
the real Kummer metric is det G. Its density-weighted inverse is the
real matrix of the Hermitian cofactor, also on the exceptional curve. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm MetricRigidity CapMetric Wirtinger

def realAxes : Fin 4 → C2 := ![axis 0,Complex.I • axis 0,axis 1,Complex.I • axis 1]

def realGram (G : Form) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![G.a,0,G.off.re,-G.off.im;
     0,G.a,G.off.im,G.off.re;
     G.off.re,G.off.im,G.b,0;
     -G.off.im,G.off.re,0,G.b]

def adjForm (G : Form) : Form := ⟨G.b,G.a,-G.off⟩

theorem realGram_entry (G : Form) (k l : Fin 4) :
    realGram G k l=(matrixPair G (realAxes k) (realAxes l)).re := by
  fin_cases k <;> fin_cases l <;> simp [realGram,realAxes,axis,matrixPair]

theorem bilinear_chart (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (ha : y ∈ F.index.active P.S)
    (v w : TangentSpace realModel y) :
    bilinear P y v w = (matrixPair (P.chartMatrix F.index F.parameter) (realFrame F v) (realFrame F w)).re := by
  rcases F with ⟨i,p,rfl⟩
  let F := i.atParam p
  have e (t : TangentSpace realModel (i.param p)) :
      F.components.symm (realFrame F t)=complexTangent _ t :=
    F.components.symm_apply_eq.mpr (complexTangent_in_chart F t).symm
  change (P.metric _ _ _).re=(matrixPair _ (realFrame F v) (realFrame F w)).re
  rw [P.matrix_represents_metric i p ha,e v,e w]

theorem realGram_chart (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (ha : y ∈ F.index.active P.S)
    (k l : Fin 4) : bilinear P y ((realFrame F).symm (realAxes k)) ((realFrame F).symm (realAxes l)) =
      realGram (P.chartMatrix F.index F.parameter) k l := by
  rw [bilinear_chart P F ha,realGram_entry]
  simp

theorem realGram_det (G : Form) : (realGram G).det=G.determinant^2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [realGram,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,Form.determinant,Complex.normSq_apply]
  ring

theorem realGram_volume (P : BackgroundScale) (i : ChartIndex) (p : C2) :
    Real.sqrt (realGram (P.chartMatrix i p)).det=(P.chartMatrix i p).determinant := by
  rw [realGram_det,Real.sqrt_sq (chart_hessian_det_pos P i p).le]

theorem adjForm_mul (G : Form) :
    realGram (adjForm G)*realGram G=G.determinant • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,realGram,adjForm,Form.determinant,Complex.normSq_apply]
    <;> ring

theorem realGram_inverse (G : Form) (hd : G.determinant ≠ 0) :
    G.determinant • (realGram G)⁻¹ = realGram (adjForm G) := by
  have h := congrArg (fun m : Matrix (Fin 4) (Fin 4) ℝ => m*(realGram G)⁻¹) (adjForm_mul G)
  have hu : IsUnit (realGram G).det := isUnit_iff_ne_zero.mpr (by rw [realGram_det]; exact pow_ne_zero _ hd)
  change (realGram (adjForm G)*realGram G)*(realGram G)⁻¹ = (G.determinant • (1 : Matrix (Fin 4) (Fin 4) ℝ))*(realGram G)⁻¹ at h
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at h
  exact h.symm

end Ricci5.Kummer.RealGeometry
