import Ricci5.KummerFrameKoszulBasis
import Ricci5.KummerRoughTraceDef
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The Gram matrix of a moving frame computes the same double trace as
the orthonormal frame used to define the intrinsic rough Laplacian. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace Ricci5.Kummer.RealGeometry
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩

open DifferentialGeometry.Geometry.Operator

theorem basis_of_metric_entries (P : BackgroundScale) (x : Resolved)
    (b : Fin 4 → TangentSpace realModel x) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A.PosDef) (hb : ∀ i k, (smoothMetric P).inner x (b i) (b k) = A i k) :
    ∃ B : Module.Basis (Fin 4) ℝ (TangentSpace realModel x),
      (∀ i, B i = b i) ∧ MetricInverseInBasis (I:=realModel) (smoothMetric P) x B (A⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) := by
  have det : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hli := frame_independent (P:=P) (b:=b) hA (fun i j => (hb i j).symm)
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace realModel x) := by
    change Fintype.card (Fin 4) = Module.finrank ℝ R4
    simp [R4]
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hli hcard
  have be (i : Fin 4) : B i = b i := by
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank']
  refine ⟨B,be,?_⟩
  intro i j
  simp only [be,hb]
  constructor
  · simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) (A.nonsing_inv_mul det)
  · simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) (A.mul_nonsing_inv det)

theorem trace_in_moving_frame (P : BackgroundScale) (x : Resolved)
    (b : Fin 4 → TangentSpace realModel x) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A.PosDef) (hb : ∀ i k, (smoothMetric P).inner x (b i) (b k) = A i k)
    (H : Tensor0SSpace 3 realModel x) (v : TangentSpace realModel x) :
    (∑ i : Fin (Module.finrank ℝ R4),
      H (Fin.cons (smoothOrthoFrame (I:=realModel) (smoothMetric P) x i x)
        (Fin.cons (smoothOrthoFrame (I:=realModel) (smoothMetric P) x i x)
          (fun _ : Fin 1 => v)))) =
      ∑ i, ∑ k, A⁻¹ i k * H (Fin.cons (b i) (Fin.cons (b k) (fun _ : Fin 1 => v))) := by
  obtain ⟨B,be,inv⟩ := basis_of_metric_entries P x b A hA hb
  let E := smoothOrthoFrameBasis (I:=realModel) (smoothMetric P) x
  have orth : MetricInverseInBasis (I:=realModel) (smoothMetric P) x E
      (fun i k => if i=k then 1 else 0) := by
    intro i j
    simp [E,smoothOrthoFrame_orthonormal_at_center]
  have tr := metricTrace0S2InBasis_eq_metricTrace0S2InBasis (I:=realModel)
    (smoothMetric P) E _ orth B _ inv (s:=1) H (fun _ => v)
  have vec (u w : TangentSpace realModel x) :
      metricTraceInput (I:=realModel) u w (fun _ : Fin 1 => v) =
        Fin.cons u (Fin.cons w (fun _ : Fin 1 => v)) := by
    funext i
    fin_cases i <;> rfl
  simpa [metricTrace0S2InBasis,vec,E,be] using tr

end Ricci5.Kummer.RealGeometry
