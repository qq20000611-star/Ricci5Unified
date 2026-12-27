import Ricci5.KummerRoughTraceDef

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Bilinearity of the intrinsic covector gradient in a finite moving frame. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace Ricci5.Kummer.RealGeometry
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩

def firstSlot (P : BackgroundScale) (T : Covector P) (x : Resolved) :
    TangentSpace realModel x →L[ℝ] Tensor0SSpace 1 realModel x :=
  tensor0SCurry (I:=realModel) 1 x
    (((covGrad (I:=realModel) (smoothMetric P) 0 1 T).toSection x).toCLM (scalarOne x))

theorem readFirst_sum_left (P : BackgroundScale) (T : Covector P) (x : Resolved)
    (a : Fin 4 → ℝ) (b : Fin 4 → TangentSpace realModel x) (v : TangentSpace realModel x) :
    readFirst P T x (∑ i, a i • b i) v = ∑ i, a i * readFirst P T x (b i) v := by
  change Tensor0SSpace.eval (firstSlot P T x (∑ i, a i • b i)) (fun _ => v) = _
  rw [map_sum,Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Tensor0SSpace.eval_smul]
  rfl

theorem readFirst_sum_right (P : BackgroundScale) (T : Covector P) (x : Resolved)
    (a : Fin 4 → ℝ) (b : Fin 4 → TangentSpace realModel x) (v : TangentSpace realModel x) :
    readFirst P T x v (∑ i, a i • b i) = ∑ i, a i * readFirst P T x v (b i) := by
  change cotangentToCLM (I:=realModel) (firstSlot P T x v) (∑ i, a i • b i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

end Ricci5.Kummer.RealGeometry
