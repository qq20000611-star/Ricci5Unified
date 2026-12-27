import Ricci5.FibreDiagonalLength
import Ricci5.KummerCapRoughMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! From a single section in the original resolution chart to the real
chart on the rescaled cap. The base coordinate stays fixed and the
fibre coordinate is multiplied by a². -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
open DiagonalChart
namespace CapBlowup

def stretch (a : ℝ) : R := ![1,1,a^2,a^2]

theorem stretch_ne {a : ℝ} (ha : 0<a) (i : Fin 4) : stretch a i ≠ 0 := by
  fin_cases i <;> simp [stretch,ha.ne']

theorem coord_dilate (a : ℝ) (p : C2) :
    coord (CapHodgeScale.linear a p) = point (stretch a) (coord p) := by
  have e (v : C2) : coord v = ![v.1.re,v.1.im,v.2.re,v.2.im] := rfl
  rw [e,e]
  funext j
  fin_cases j <;> simp [point,stretch,CapHodgeScale.linear_apply,CapScale.dilate,Complex.real_smul,-Complex.ofReal_pow]

theorem symm_dilate (a : ℝ) (x : R) :
    coord.symm (point (stretch a) x) = CapHodgeScale.linear a (coord.symm x) := by
  apply coord.injective
  rw [coord_dilate,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem coeff_dilate (a c : ℝ) (v : C2) (j : Fin 4) :
    coeff (c • CapHodgeScale.linear a v) j = c * stretch a j * coeff v j := by
  fin_cases j <;> simp [coeff,stretch,CapHodgeScale.linear_apply,CapScale.dilate,Complex.real_smul,-Complex.ofReal_pow] <;> ring

def original (u : OneForm) (b : Tip) (i : Bool) := asReal (representative u (.cap b i))
def rescale (P : BackgroundScale) (m : R → Mat) := metric (stretch P.a) P.a m

theorem normalized (P : BackgroundScale) (ν : ℝ) (u : OneForm) (b : Tip) (i : Bool) :
    realCap P (-ν) u b i = form (stretch P.a) (P.a^(ν-1)) (original u b i) := by
  funext x j
  have h := multiplier_eq P.ha (-ν)
  rw [show -(1 + -ν)=ν-1 by ring] at h
  simp only [realCap,asReal,capNormal,CapHodgeScale.pull,form,original,h,symm_dilate,coeff_dilate]

theorem lengths (P : BackgroundScale) (ν : ℝ) (u : OneForm) (b : Tip) (i : Bool)
    (m : R → Mat) (x : R) :
    let y := point (stretch P.a) x
    let B := realCap P (-ν) u b i
    let G := rescale P m
    Dilation.dualLength (G x) (B x) = P.a^ν * Dilation.dualLength (m y) (original u b i y) ∧
    Dilation.dualLength (G x) (roughOne G B x) =
      P.a^(ν+2) * Dilation.dualLength (m y) (roughOne m (original u b i) y) := by
  rw [normalized]
  exact DiagonalChart.normalized (stretch_ne P.ha) P.ha m (original u b i) ν x

end CapBlowup

end Ricci5.Kummer.Concentration
