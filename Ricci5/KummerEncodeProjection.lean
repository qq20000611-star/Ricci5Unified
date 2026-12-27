import Ricci5.KummerEncodeScale
import Ricci5.KummerCapRoughLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Each real row of the covector pullback is a continuous linear
functional. Its coefficients vary smoothly off the vanishing locus
of the leading complex coordinate. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder Concentration

private def readPair (k l : I) : E →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj k).prod (-(ContinuousLinearMap.proj l)))

private def pairRow (a : C2) : E →L[ℝ] ℂ :=
  a.1 • readPair 0 1 + a.2 • readPair 2 3

private theorem pairRow_apply (a : C2) (v : E) :
    pairRow a v = covMap (Concentration.readReal v) a := by
  change a.1 * (Concentration.readReal v).1 + a.2 * (Concentration.readReal v).2 =
    covPair (Concentration.readReal v) a
  unfold covPair
  rw [mul_comm a.1,mul_comm a.2]

def encodeRow (i : Bool) (j : I) (p : C2) : E →L[ℝ] ℝ :=
  let d := fderiv ℂ (encodeFlat i) p
  let a := pairRow (d (1,0))
  let b := pairRow (d (0,1))
  ![Complex.reCLM.comp a, -(Complex.imCLM.comp a),
    Complex.reCLM.comp b, -(Complex.imCLM.comp b)] j

theorem encodeRow_apply (i : Bool) (j : I) (p : C2) (v : E) :
    encodeRow i j p v = coneComponent (encodeCov i p (Concentration.readReal v)) j := by
  fin_cases j <;>
    simp [encodeRow,encodeCov,coneComponent,FibreWeight.coefficients,pairRow_apply,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

theorem encodeRow_smooth (i : Bool) (j : I) {p : C2} (hl : lead i p ≠ 0) :
    ContDiffAt ℝ 1 (encodeRow i j) p := by
  have row (a : C2) : ContDiffAt ℝ 1
      (fun q => pairRow (fderiv ℂ (encodeFlat i) q a)) p := by
    have d : ContDiffAt ℝ 1 (fun q => fderiv ℂ (encodeFlat i) q a) p :=
      ((((encode_analytic i hl).fderiv_right (m:=⊤) (by simp)).clm_apply
        (contDiffAt_const (c:=a))).restrict_scalars ℝ).of_le (by simp)
    exact (d.fst.smul (contDiffAt_const (c:=readPair 0 1))).add
      (d.snd.smul (contDiffAt_const (c:=readPair 2 3)))
  fin_cases j
  · exact (contDiffAt_const (c:=Complex.reCLM)).clm_comp (row (1,0))
  · exact ((contDiffAt_const (c:=Complex.imCLM)).clm_comp (row (1,0))).neg
  · exact (contDiffAt_const (c:=Complex.reCLM)).clm_comp (row (0,1))
  · exact ((contDiffAt_const (c:=Complex.imCLM)).clm_comp (row (0,1))).neg

end Ricci5.Kummer.RealGeometry
