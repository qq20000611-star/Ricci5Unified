import Ricci5.KummerBundledMetric
import Ricci5.KummerBackgroundUnique
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The intrinsic real covector and the complex-linear representation
used by the Kummer estimates. No change of norm is built into this map. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2

namespace Ricci5.Kummer.RealGeometry
open FibreWeight
variable {g : SmoothRiemannianMetric realModel Resolved}

def scalarOne (x : Resolved) : Tensor0SSpace 0 realModel x :=
  ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => TangentSpace realModel x) (1:ℝ)

theorem scalar_expand (x : Resolved) (a : Tensor0SSpace 0 realModel x) :
    a = a 0 • scalarOne x := by
  apply tensor0SSpace_ext 0 x
  intro v
  change a v = a 0 * 1
  rw [Subsingleton.elim v 0, mul_one]

def readReal (T : SmoothCcTensor g 0 1) (x : Resolved) :
    TangentSpace realModel x →L[ℝ] ℝ :=
  cotangentToCLM (I:=realModel) ((T.toSection x).toCLM (scalarOne x))

def readForm (T : SmoothCcTensor g 0 1) : OneForm :=
  ofRealForm (fun x => (readReal T x).comp (complexTangent x).symm.toContinuousLinearMap)

theorem read_eval (T : SmoothCcTensor g 0 1) (x : Resolved) (v : TangentSpace realModel x) :
    (readForm T x (complexTangent x v)).re = readReal T x v := by
  rw [readForm,real_part,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem read_zero : readForm (0 : SmoothCcTensor g 0 1) = 0 := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rw [readForm,ofRealForm,StrongDual.extendRCLike_apply]
  change ((0 : ℝ) : ℂ) - (RCLike.I : ℂ) * ((0 : ℝ) : ℂ) = 0
  simp

theorem read_injective : Function.Injective (readForm (g:=g)) := by
  intro S T h
  apply SmoothCcTensor.toSection_injective
  apply ContMDiffSection.ext
  intro x
  have e (v : TangentSpace realModel x) : readReal S x v = readReal T x v := by
    rw [← read_eval,h,read_eval]
  apply tensorRSSpace_ext 0 1 x
  intro a
  rw [scalar_expand x a,map_smul,map_smul]
  congr 1
  apply tensor0SSpace_ext 1 x
  intro v
  have eq : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [eq]
  exact e (v 0)

end Ricci5.Kummer.RealGeometry
