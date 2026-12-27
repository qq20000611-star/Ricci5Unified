import Ricci5.KummerCompactModelEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Real matrices of a Hermitian quadratic energy pulled back by
a linear change of coordinates. This works in either resolution
chart and on the oriented double cover. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
variable {P : BackgroundScale} {b : Tip} {i : Bool}

def polar (q : C2 → ℝ) : Mat := fun k l =>
  (q (coord.symm (ax k) + coord.symm (ax l)) -
    q (coord.symm (ax k)) - q (coord.symm (ax l))) / 2

variable {q : C2 → ℝ} {H : HermitianCoframe} {B : C2 →L[ℂ] C2}

theorem polar_entry (h : ∀ v, q v = H.square (B v)) (k l : I) :
    polar q k l = realPair H (B (coord.symm (ax k))) (B (coord.symm (ax l))) := by
  have sq (w : C2) : H.square w = realPair H w w := by
    rw [realPair,HermitianCoframe.diagonal,Complex.ofReal_re]
  rw [polar,h,h,h,map_add,sq,sq,sq,real_add,real_symm H (_+_),real_symm H (_+_),real_add,real_add]
  rw [real_symm H (B (coord.symm (ax l))) (B (coord.symm (ax k)))]
  ring

theorem expand_pull (H : HermitianCoframe) (B : C2 →L[ℂ] C2) (w : C2) (v : R) :
    ∑ j, v j * realPair H w (B (coord.symm (ax j))) = realPair H w (B (coord.symm v)) := by
  let L : R →ₗ[ℝ] ℝ :=
    ((funPair H w).comp coord.toLinearEquiv.toLinearMap).comp
      ((B.restrictScalars ℝ).toLinearMap.comp coord.symm.toLinearEquiv.toLinearMap)
  have e := congrArg L (EHMaximum.RealChart.decomp v)
  rw [map_sum] at e
  simp only [map_smul,smul_eq_mul] at e
  simpa only [L,LinearMap.comp_apply,funPair,LinearMap.coe_mk,AddHom.coe_mk,
    ContinuousLinearEquiv.coe_toLinearEquiv,LinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using! e

theorem polar_value (h : ∀ v, q v = H.square (B v)) (v : R) :
    v ⬝ᵥ (polar q *ᵥ v) = q (coord.symm v) := by
  rw [h,show H.square (B (coord.symm v)) = realPair H (B (coord.symm v)) (B (coord.symm v))
      by rw [realPair,HermitianCoframe.diagonal,Complex.ofReal_re],
    ← expand_pull H B _ v,dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_symm,← expand_pull H B _ v,Matrix.mulVec,dotProduct]
  apply congrArg (v k * ·)
  exact Finset.sum_congr rfl fun j _ => by rw [polar_entry h,mul_comm]

theorem polar_pos (h : ∀ v, q v = H.square (B v)) (pos : ∀ v, v≠0 → 0<q v) :
    (polar q).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext k l
    rw [Matrix.conjTranspose_apply,star_trivial,polar_entry h,polar_entry h,real_symm]
  · intro v hv
    rw [show star v=v by simp,polar_value h]
    exact pos _ (by simpa using! hv)

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
