import Ricci5.KummerScalarGradientRows
import Ricci5.KummerHolomorphicHodgeTransport

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The half inverse on the punctured cone pushes forward to the actual
inverse of the Kummer Kähler chart, including in the cutoff annulus. -/
noncomputable section
open Function
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric MetricRigidity HodgeAffine ChartCompactness Wirtinger FibreWeight

private def coneFrame (Q D : ℝ) (z : C2) : HermitianCoframe :=
  ⟨z.1 • LinearMap.snd ℂ ℂ ℂ-z.2 • LinearMap.fst ℂ ℂ ℂ,
   star z.1 • LinearMap.fst ℂ ℂ ℂ+star z.2 • LinearMap.snd ℂ ℂ ℂ,
   Q/(flatNorm z)^2,D/Q⟩

private theorem cone_frame_pair (Q D : ℝ) (z u v : C2) :
    (coneFrame Q D z).pair u v=pairing Q D z u v := rfl

private theorem cone_frame_square (Q D : ℝ) (z u : C2) :
    (coneFrame Q D z).square u=flatEnergy Q D z u := rfl

theorem encode_pair (P : BackgroundScale) (b : Tip) (s : Bool) {z : C2} (hz : lead s z≠0) (u v : C2) :
    let J := fderiv ℂ (encodeFlat s) z
    matrixPair (P.chartMatrix (.cap b s) (encodeFlat s z)) (J u) (J v)=
      pairing (Radial.momentum P.a P.S (flatNorm z)) (Radial.density P.a P.S (flatNorm z)) z u v := by
  let J := fderiv ℂ (encodeFlat s) z
  let H := metricFrame P.a P.S (encodeFlat s z)
  let K := coneFrame (Radial.momentum P.a P.S (flatNorm z)) (Radial.density P.a P.S (flatNorm z)) z
  have diag (v : C2) : H.square (J v)=K.square v := Forms.encode_energy P s hz v
  have h := H.polarization (J u) (J v)
  rw [←J.map_add,←J.map_sub,←J.map_smul,←J.map_sub,←J.map_add,diag,diag,diag,diag,
    ←K.polarization] at h
  dsimp only
  rw [show P.chartMatrix (.cap b s) (encodeFlat s z)=backgroundMatrix P.a P.S _ from rfl,background_matrix_pair]
  exact mul_left_cancel₀ (by norm_num : (4:ℂ)≠0) h

private theorem dual_basis_sum {Q D : ℝ} (hQ : Q≠0) (hD : D≠0) {z : C2} (hb : flatNorm z≠0) (u : C2) :
    (∑ l : Fin 2, ((weights Q D (flatNorm z) l:ℂ)*pairing Q D z (basis z l) u) • basis z l)=(1/2:ℂ) • u := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := perp_values z
  have hq := Complex.ofReal_ne_zero.mpr hQ
  have hd := Complex.ofReal_ne_zero.mpr hD
  have hbn := Complex.ofReal_ne_zero.mpr hb
  have v₀ : (weights Q D (flatNorm z) 0:ℂ)*pairing Q D z (basis z 0) u=
      (2*(flatNorm z:ℂ))⁻¹*area z u := by
    change ((1/(2*Q):ℝ):ℂ)*pairing Q D z (transverse z) u=_
    simp only [pairing,h₁,h₂,star_zero,Complex.star_def,Complex.conj_ofReal,mul_zero,zero_mul,add_zero]
    push_cast
    field_simp [hq,hd,hbn]
  have v₁ : (weights Q D (flatNorm z) 1:ℂ)*pairing Q D z (basis z 1) u=
      (2*(flatNorm z:ℂ))⁻¹*radialLinear z u := by
    change ((Q/(2*D*(flatNorm z)^2):ℝ):ℂ)*pairing Q D z z u=_
    simp [pairing,h₃,h₄,Complex.star_def]
    push_cast
    field_simp [hq,hd,hbn]
  rw [Fin.sum_univ_two,v₀,v₁,mul_smul,mul_smul,←smul_add]
  change _ • (area z u • transverse z+radialLinear z u • z)=_
  rw [split_tangent,smul_smul]
  congr 1
  field_simp [hbn]

private theorem gram_product (μ : Fin 2 → ℝ) (v : Fin 2 → C2) (G : Form) (i j : Fin 2) :
    ((Matrix.of (gram μ v))*G.matrix) i j=
      component (∑ l : Fin 2,((μ l:ℂ)*matrixPair G (v l) (axis j)) • v l) i := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,gram,Form.matrix,component,axis,Fin.sum_univ_two,matrixPair,
      smul_eq_mul] <;> ring

theorem push_cone_inverse (P : BackgroundScale) (b : Tip) (s : Bool) {z : C2} (hz : lead s z≠0) :
    let J := fderiv ℂ (encodeFlat s) z
    let μ := weights (Radial.momentum P.a P.S (flatNorm z)) (Radial.density P.a P.S (flatNorm z)) (flatNorm z)
    gram μ (fun l => J (basis z l))=fun i j => (chartInverse P (.cap b s) i j).val (encodeFlat s z) := by
  let J := fderiv ℂ (encodeFlat s) z
  let p := encodeFlat s z
  let G := P.chartMatrix (.cap b s) p
  let Q := Radial.momentum P.a P.S (flatNorm z)
  let D := Radial.density P.a P.S (flatNorm z)
  let μ := weights Q D (flatNorm z)
  let v := fun l => J (basis z l)
  have hn : z≠0 := by intro h; subst z; cases s <;> exact hz rfl
  have hb := flatNorm_positive hn
  have hq := Radial.momentum_pos P.a P.S hb
  have hd := Radial.density_positive P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small hb
  have recon (u : C2) : (∑ l : Fin 2, ((μ l:ℂ)*matrixPair G (v l) (J u)) • v l)=(1/2:ℂ) • J u := by
    have e := congrArg J (dual_basis_sum hq.ne' hd.ne' hb.ne' u)
    simp only [map_sum,map_smul] at e
    have pr (l : Fin 2) : matrixPair G (v l) (J u)=pairing Q D z (basis z l) u := encode_pair P b s hz _ _
    simpa only [pr] using e
  have eqn : (Matrix.of (gram μ v))*G.matrix=(1/2:ℂ) • (1:M2) := by
    funext i j
    rw [gram_product]
    obtain ⟨u,hu⟩ := encode_surjective s hz (axis j)
    change J u=axis j at hu
    rw [←hu,recon,hu]
    fin_cases i <;> fin_cases j <;> norm_num [axis,component,Matrix.one_apply]
  have ch : (Matrix.of fun j l => (chartInverse P (.cap b s) j l).val p)*G.matrix=(1/2:ℂ) • (1:M2) :=
    chartInverse_metric P (.cap b s) p
  have unit : IsUnit G.matrix.det := by
    rw [MetricRigidity.determinant_matrix,isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (chart_hessian_det_pos P (.cap b s) p).ne'
  have both := congrArg (fun N : M2 => N*G.matrix⁻¹) (eqn.trans ch.symm)
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ unit,Matrix.mul_one] at both
  exact both

end Ricci5.Kummer.Annular
